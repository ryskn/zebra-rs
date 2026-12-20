import ZebraAeneas.Srv6Isis.IsisSrv6
open Aeneas Aeneas.Std Result

/-!
# RFC 9352 (IS-IS SRv6) requirements, proved on the Aeneas translation of zebra-rs 74648fd4

Every theorem below talks about the definitions Aeneas generated in `IsisSrv6.lean`
(Rust copied verbatim by `zextract` from the audited commit). Hand-written parts are the shims
of the harness crate (`Ipv6Addr` as `u128`, `Ipv6Net` reduced to address + length, no-op serde /
nom_derive derives) and the two hypotheses `OptionTryStd` / `OptionCloneStd` below.

`OptionTryStd` and `OptionCloneStd` state how the Rust standard library behaves for the three
functions Aeneas emits as `axiom`s without a body (`Option`'s `Try::branch`,
`FromResidual::from_residual`, `Clone::clone`). They are premises of the theorems that need them,
not axioms; those theorems still mention the Aeneas axioms, which `#print axioms` lists.
-/

namespace isis_srv6

/-! ## Standard-library behaviour assumed for the Aeneas axioms -/

/-- `x?` on an `Option`: `Some v` continues with `v`, `None` returns `None`
(core/src/option.rs, `impl Try for Option` and `impl FromResidual for Option`). -/
def OptionTryStd : Prop :=
  (∀ (T : Type) (x : Option T), core.option.Option.Insts.CoreOpsTry_traitTry.branch x =
      ok (match x with
        | some v => core.ops.control_flow.ControlFlow.Continue v
        | none => core.ops.control_flow.ControlFlow.Break none)) ∧
  (∀ (T : Type) (r : Option Never),
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r = ok none)

/-- `Option::clone` clones the payload (core/src/option.rs, `impl Clone for Option`). -/
def OptionCloneStd : Prop :=
  ∀ (T : Type) (inst : core.clone.Clone T) (x : Option T),
    core.option.Option.Insts.CoreCloneClone.clone inst x =
      (match x with
        | none => ok none
        | some v => do let v' ← inst.clone v; ok (some v'))

/-! ## Vocabulary -/

/-- The netmask of an IPv6 prefix of length `L`, as `ipnet::Ipv6Net::netmask` computes it. -/
def maskBV (L : Nat) : BitVec UScalarTy.U128.numBits :=
  if L = 0 then 0 else BitVec.allOnes _ <<< (128 - L)

/-- The behavior `b` is sent with a codepoint in `S` (`From<Behavior> for u16`). -/
def codepoint (b : extracted.Behavior) (S : List Nat) : Prop :=
  ∃ c, U16.Insts.CoreConvertFromBehavior.from b = ok c ∧ c.val ∈ S

/-- RFC 9352 §10, Table 1, column "End SID" = Y: End (PSP, USP, USD), End.DT6, End.DT4, End.DT46. -/
def endSidAllowed : List Nat := [1, 2, 3, 4, 28, 29, 30, 31, 18, 19, 20]

/-- RFC 9352 §10, Table 1, column "End.X SID" = Y: End.X (PSP, USP, USD), End.DX6, End.DX4. -/
def endXSidAllowed : List Nat := [5, 6, 7, 8, 32, 33, 34, 35, 16, 17]

def cpEnd : List Nat := [1, 2, 3, 4, 28, 29, 30, 31]
def cpEndT : List Nat := [9, 10, 11, 12, 36, 37, 38, 39]
def cpUN : List Nat := [43, 44, 45, 46, 47, 48, 49, 50]
def cpUT : List Nat := [85, 86, 87, 88, 89, 90, 91, 92]
def cpEndRep : List Nat := [101, 102, 103, 104, 128, 129, 130, 131]
def cpEndX : List Nat := [5, 6]
def cpUA : List Nat := [52, 53]
def cpEndXRep : List Nat := [105, 106]

/-- The codepoint family `srv6_end_structure` picks for a locator. -/
def endClass (l : extracted.Locator) : List Nat :=
  match l.behavior with
  | none => if l.table_id = 0#u32 then cpEnd else cpEndT
  | some .Usid => if l.table_id = 0#u32 then cpUN else cpUT
  | some .Replace => cpEndRep

/-- The codepoint family `srv6_endx_structure` picks for a locator. -/
def endXClass (l : extracted.Locator) : List Nat :=
  match l.behavior with
  | none => cpEndX
  | some .Usid => cpUA
  | some .Replace => cpEndXRep

/-- LB + LN + Fun + Arg of an advertised SID Structure sub-sub-TLV. -/
def sidSum (st : extracted.IsisSub2SidStructure) : Nat :=
  st.lb_len.val + st.ln_len.val + st.fun_len.val + st.arg_len.val

/-- What `Locator::sid_structure` sums to for a locator of length `L`. -/
def expectedSum (l : extracted.Locator) (L : Nat) : Nat :=
  match l.behavior with
  | some extracted.LocatorBehavior.Replace => max 128 (L + 16)
  | _ => L + 16

/-! ## Lemmas -/

theorem sid_bits_in_locator (addr : BitVec UScalarTy.U128.numBits) (g : BitVec 16) (L : Nat)
    (hL : L ≤ 112) :
    ((addr &&& maskBV L) ||| (g.setWidth _ <<< (128 - L - 16))) &&& maskBV L
      = addr &&& maskBV L := by
  unfold maskBV
  split
  · ext i hi; simp
  · ext i hi
    simp only [UScalarTy.numBits] at hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_allOnes, BitVec.getElem_setWidth]
    by_cases h1 : i < 128 - L
    · simp [h1]
    · have h3 : 16 ≤ i - (128 - L - 16) := by omega
      simp [h1, BitVec.getLsbD_of_ge g _ h3]

@[step]
theorem network_spec (q : shims.Ipv6Net) (hq : q.len.val ≤ 128) :
    shims.Ipv6Net.network q ⦃ n => UScalar.bv n = UScalar.bv q.addr &&& maskBV q.len.val ⦄ := by
  unfold shims.Ipv6Net.network shims.Ipv6Net.netmask_u128
  split
  · step*
    rename_i h
    simp_all [maskBV]
  · rename_i h
    have hne : q.len.val ≠ 0 := by intro h0; apply h; scalar_tac
    step*
    have hmax : core.num.U128.MAX.bv = BitVec.allOnes 128 := by
      simp only [core.num.U128.MAX]; decide
    have hx : x.val = 128 - q.len.val := by scalar_tac
    rw [i2_post1, i1_post1, hmax, hx]
    simp [maskBV, hne]

theorem u8_saturating_sub_val (x y : Std.U8) :
    (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have hx := x.bv.isLt
  simp only [UScalarTy.numBits] at *
  omega

theorem sid_structure_sum (ht : OptionTryStd) (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.Locator.sid_structure l ⦃ r => ∃ st, r = some st ∧
      st.lb_bits.val + st.ln_bits.val + st.fun_bits.val + st.arg_bits.val =
        (match l.behavior with
         | some extracted.LocatorBehavior.Replace => max 128 (p.len.val + 16)
         | _ => p.len.val + 16) ⦄ := by
  unfold extracted.Locator.sid_structure
  rw [ht.1, hpre]
  simp only [shims.Ipv6Net.prefix_len, bind_ok]
  rcases hb : l.behavior with _ | b
  · simp [lift, u8_saturating_sub_val]
  · cases b
    · simp [lift, u8_saturating_sub_val]
    · simp only [lift, bind_ok]
      step*
      · rw [u8_saturating_sub_val]; omega
      · refine ⟨_, rfl, ?_⟩
        simp only [u8_saturating_sub_val] at *
        simp only [i_post]
        scalar_tac

theorem srv6_sid_structure_spec (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.srv6_sid_structure l ⦃ r => ∃ b v st, r = some (b, v) ∧ b = l.behavior ∧
      v.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = expectedSum l p.len.val ⦄ := by
  unfold extracted.srv6_sid_structure
  have h := sid_structure_sum ht l p hpre hp
  step*
  rw [o_post, ht.1]
  simp only [bind_ok]
  rw [hc]
  rcases hb : l.behavior with _ | b
  · simp only [bind_ok, lift, Std.WP.spec_ok]
    refine ⟨none, _, _, rfl, rfl, rfl, ?_⟩
    simp only [sidSum, expectedSum, hb] at *
    simpa [hb] using o_post1
  · cases b <;>
    · simp only [bind_ok, lift, Std.WP.spec_ok, extracted.LocatorBehavior.Insts.CoreCloneClone.clone]
      refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
      simp only [sidSum, expectedSum, hb] at *
      simpa [hb] using o_post1

theorem flavored_spec (base : extracted.Behavior) (S : List Nat) (m : Std.U8)
    (h : ∀ p u d, ∃ b, extracted.Behavior.with_flavors base p u d = ok b ∧ codepoint b S) :
    ∃ b, extracted.flavored base m = ok b ∧ codepoint b S := by
  unfold extracted.flavored
  simp only [lift, bind_ok]
  exact h _ _ _

theorem psp_only_bits (m : Std.U8) :
    ((m &&& extracted.FLAVOR_PSP) &&& extracted.FLAVOR_USP != 0#u8) = false ∧
    ((m &&& extracted.FLAVOR_PSP) &&& extracted.FLAVOR_USD != 0#u8) = false := by
  simp only [extracted.FLAVOR_PSP, extracted.FLAVOR_USP, extracted.FLAVOR_USD, bne_eq_false_iff_eq]
  have hm : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
  constructor <;> (rw [UScalar.eq_equiv]; simp only [UScalar.val_and]; simp; rcases hm with h | h <;> simp [h])

theorem flavored_psp_spec (base : extracted.Behavior) (S : List Nat) (m : Std.U8)
    (h : ∀ p, ∃ b, extracted.Behavior.with_flavors base p false false = ok b ∧ codepoint b S) :
    ∃ b, extracted.flavored base (m &&& extracted.FLAVOR_PSP) = ok b ∧ codepoint b S := by
  unfold extracted.flavored
  simp only [lift, bind_ok, (psp_only_bits m).1, (psp_only_bits m).2]
  exact h _

theorem wf_End (p u d : Bool) :
    ∃ b, extracted.Behavior.with_flavors .End p u d = ok b ∧ codepoint b cpEnd := by
  cases p <;> cases u <;> cases d <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpEnd, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndT (p u d : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndT p u d = ok b ∧ codepoint b cpEndT := by
  cases p <;> cases u <;> cases d <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpEndT, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndCSID (p u d : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndCSID p u d = ok b ∧ codepoint b cpUN := by
  cases p <;> cases u <;> cases d <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpUN, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndTCSID (p u d : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndTCSID p u d = ok b ∧ codepoint b cpUT := by
  cases p <;> cases u <;> cases d <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpUT, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndRep (p u d : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndRep p u d = ok b ∧ codepoint b cpEndRep := by
  cases p <;> cases u <;> cases d <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpEndRep, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndX (p : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndX p false false = ok b ∧ codepoint b cpEndX := by
  cases p <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpEndX, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndXCSID (p : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndXCSID p false false = ok b ∧ codepoint b cpUA := by
  cases p <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpUA, U16.Insts.CoreConvertFromBehavior.from]
theorem wf_EndXRep (p : Bool) :
    ∃ b, extracted.Behavior.with_flavors .EndXRep p false false = ok b ∧ codepoint b cpEndXRep := by
  cases p <;>
    simp [extracted.Behavior.with_flavors, codepoint, cpEndXRep, U16.Insts.CoreConvertFromBehavior.from]

theorem srv6_end_structure_spec (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.srv6_end_structure l ⦃ r => codepoint r.1 (endClass l) ∧
      ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = expectedSum l p.len.val ⦄ := by
  unfold extracted.srv6_end_structure
  have h := srv6_sid_structure_spec ht hc l p hpre hp
  step*
  have hsub : ∃ st, v.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = expectedSum l p.len.val :=
    ⟨st, o_post1, o_post2⟩
  subst_vars
  unfold endClass
  rcases hb : l.behavior with _ | lb
  · by_cases ht0 : l.table_id = 0#u32
    · obtain ⟨b, hf, hcp⟩ := flavored_spec .End cpEnd l.flavors wf_End
      simp [ht0, hf, Std.WP.spec_ok, hcp, hsub]
    · obtain ⟨b, hf, hcp⟩ := flavored_spec .EndT cpEndT l.flavors wf_EndT
      simp [ht0, hf, Std.WP.spec_ok, hcp, hsub]
  · cases lb
    · by_cases ht0 : l.table_id = 0#u32
      · obtain ⟨b, hf, hcp⟩ := flavored_spec .EndCSID cpUN l.flavors wf_EndCSID
        simp [ht0, hf, Std.WP.spec_ok, hcp, hsub]
      · obtain ⟨b, hf, hcp⟩ := flavored_spec .EndTCSID cpUT l.flavors wf_EndTCSID
        simp [ht0, hf, Std.WP.spec_ok, hcp, hsub]
    · obtain ⟨b, hf, hcp⟩ := flavored_spec .EndRep cpEndRep l.flavors wf_EndRep
      simp [hf, Std.WP.spec_ok, hcp, hsub]

theorem srv6_endx_structure_spec (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.srv6_endx_structure l ⦃ r => codepoint r.1 (endXClass l) ∧
      ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = expectedSum l p.len.val ⦄ := by
  unfold extracted.srv6_endx_structure
  have h := srv6_sid_structure_spec ht hc l p hpre hp
  step*
  have hsub : ∃ st, v.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = expectedSum l p.len.val :=
    ⟨st, o_post1, o_post2⟩
  subst_vars
  unfold endXClass
  rcases hb : l.behavior with _ | lb
  · obtain ⟨b, hf, hcp⟩ := flavored_psp_spec .EndX cpEndX l.flavors wf_EndX
    simp [lift, hf, Std.WP.spec_ok, hcp, hsub]
  · cases lb
    · obtain ⟨b, hf, hcp⟩ := flavored_psp_spec .EndXCSID cpUA l.flavors wf_EndXCSID
      simp [lift, hf, Std.WP.spec_ok, hcp, hsub]
    · obtain ⟨b, hf, hcp⟩ := flavored_psp_spec .EndXRep cpEndXRep l.flavors wf_EndXRep
      simp [lift, hf, Std.WP.spec_ok, hcp, hsub]

/-! ## RFC 9352 §7.2 — End SID (R29) -/

/-- RFC 9352 §7.2: "The SRv6 End SID MUST be allocated from its associated locator."

`Locator::node_sid_addr` (rib/segment_routing/locator.rs:105-107), the address IS-IS registers and
advertises as its End SID (isis/inst.rs:4024-4061, 3879-3911), never fails and lies inside the
locator prefix: it has the locator's bits under the locator's netmask. -/
theorem rfc9352_7_2_end_sid_in_locator (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.Locator.node_sid_addr l ⦃ r => ∃ a, r = some a ∧
      UScalar.bv a &&& maskBV p.len.val = UScalar.bv p.addr &&& maskBV p.len.val ⦄ := by
  unfold extracted.Locator.node_sid_addr
  rw [hpre, core.option.Option.map_some]
  simp only [extracted.Locator.node_sid_addr.closure.Insts.CoreOpsFunctionFnOnceTupleIpv6NetIpv6Addr.call_once]
  step*

/-! ## RFC 9352 §8 — End.X SID inside the locator (R33, address part) -/

/-- RFC 9352 §8: "All SIDs advertised in SRv6 End.X SID and SRv6 LAN End.X SID sub-TLVs MUST be a
subnet of a Locator with matching topology and algorithm that are advertised by the same node in an
SRv6 Locator TLV."

Address part: `function_addr` (isis/srv6.rs:82-90), which builds every advertised End.X SID
(isis/neigh.rs:306, 400), never fails and returns an address inside the locator prefix whenever the
prefix leaves room for the 16-bit function. -/
theorem rfc9352_8_endx_sid_in_locator (p : shims.Ipv6Net) (f : Std.U16) (hp : p.len.val ≤ 112) :
    extracted.function_addr p f ⦃ r => ∃ a, r = some a ∧
      UScalar.bv a &&& maskBV p.len.val = UScalar.bv p.addr &&& maskBV p.len.val ⦄ := by
  unfold extracted.function_addr shims.Ipv6Net.prefix_len
  simp only [U128.Insts.CoreConvertFromIpv6Addr.from, shims.Ipv6Addr.Insts.CoreConvertFromU128.from]
  step*
  refine ⟨i5, rfl, ?_⟩
  have hL : plen.val = p.len.val := by
    rw [plen_post, UScalar.cast_val_eq]; simp; omega
  have hs : shift.val = 128 - p.len.val - 16 := by omega
  rw [i5_post1, i4_post1, ia_post, i3_post, hs]
  simp only [U128.bv, UScalar.cast_bv_eq]
  exact sid_bits_in_locator _ _ _ hp

/-- RFC 9352 §8 (same text as above). For a prefix longer than /112 `function_addr` returns `None`,
so no End.X SID outside the locator is produced (the adjacency gets none, isis/neigh.rs:306-311). -/
theorem rfc9352_8_endx_sid_none_when_no_room (p : shims.Ipv6Net) (f : Std.U16)
    (hp : 112 < p.len.val) :
    extracted.function_addr p f ⦃ r => r = none ⦄ := by
  unfold extracted.function_addr shims.Ipv6Net.prefix_len
  step*

/-! ## RFC 9352 §9 — SID Structure sub-sub-TLV (R39, R41) -/

/-- RFC 9352 §9: "The IS-IS SRv6 SID Structure sub-sub-TLV MUST NOT appear more than once in its
parent sub-TLV."

The sub-sub-TLV list zebra-rs puts under its End SID (`srv6_end_structure`, isis/lsp.rs:903-916)
and under its End.X SIDs (`srv6_endx_structure`, isis/lsp.rs:924-935) holds exactly one entry, a
SID Structure. -/
theorem rfc9352_9_one_sid_structure (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.srv6_end_structure l ⦃ r => ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ⦄ ∧
    extracted.srv6_endx_structure l ⦃ r => ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ⦄ := by
  constructor
  · apply Std.WP.spec_mono (srv6_end_structure_spec ht hc l p hpre hp)
    rintro r ⟨_, st, h1, _⟩; exact ⟨st, h1⟩
  · apply Std.WP.spec_mono (srv6_endx_structure_spec ht hc l p hpre hp)
    rintro r ⟨_, st, h1, _⟩; exact ⟨st, h1⟩

/-- RFC 9352 §9: "The sum of all four sizes advertised in the IS-IS SRv6 SID Structure
sub-sub-TLV MUST be less than or equal to 128 bits."

For every locator, the SID Structure zebra-rs advertises with its End SID
(`Locator::sid_structure`, rib/segment_routing/locator.rs:125-147, via isis/lsp.rs:877-916) meets
the requirement exactly when the locator is no longer than /112. Nothing rejects a longer locator
(locator.rs:299-301), so the requirement is violated for /113 to /128. -/
theorem rfc9352_9_sid_structure_sum_le_128_iff (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128) :
    extracted.srv6_end_structure l ⦃ r => ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ∧
      (sidSum st ≤ 128 ↔ p.len.val ≤ 112) ⦄ := by
  apply Std.WP.spec_mono (srv6_end_structure_spec ht hc l p hpre hp)
  rintro r ⟨_, st, h1, h2⟩
  refine ⟨st, h1, ?_⟩
  rw [h2]; unfold expectedSum
  split <;> omega

/-- RFC 9352 §9 (same text as above). Counterexample: a classic locator `::/120` (no behavior,
no VRF) gets an End SID whose SID Structure sums to 136 bits (LB 40, LN 80, Fun 16, Arg 0). -/
theorem rfc9352_9_violation_slash120 (ht : OptionTryStd) (hc : OptionCloneStd) :
    extracted.srv6_end_structure
      { «prefix» := some { addr := 0#u128, len := 120#u8 }, behavior := none,
        flavors := 0#u8, vrf := none, table_id := 0#u32 }
      ⦃ r => ∃ st, r.2.val = [extracted.IsisSub2Tlv.SidStructure st] ∧ sidSum st = 136 ⦄ := by
  apply Std.WP.spec_mono (srv6_end_structure_spec ht hc _ { addr := 0#u128, len := 120#u8 } rfl (by decide))
  rintro r ⟨_, st, h1, h2⟩
  exact ⟨st, h1, by simpa [expectedSum] using h2⟩

/-! ## RFC 9352 §10 — Endpoint behaviors per sub-TLV (R44) -/

/-- RFC 9352 §10: "If a behavior is advertised, it MUST only be advertised in the TLV(s) marked with
"Y" in the table below and MUST NOT be advertised in the TLV(s) marked with "N" in the table below."

Classic locator without a VRF: the End SID behavior (`srv6_end_structure`, isis/lsp.rs:903-916,
advertised at isis/lsp.rs:1410-1415 and 1443-1448) is End with any flavor, which Table 1 allows in
the End SID sub-TLV; the End.X behavior (`srv6_endx_structure`, isis/lsp.rs:924-935, advertised at
isis/lsp.rs:1036-1056, 1571-1590, 1735-1754) is End.X or End.X with PSP, which Table 1 allows in the
End.X and LAN End.X sub-TLVs. -/
theorem rfc9352_10_classic_behaviors_allowed (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128)
    (hb : l.behavior = none) (ht0 : l.table_id = 0#u32) :
    extracted.srv6_end_structure l ⦃ r => codepoint r.1 endSidAllowed ⦄ ∧
    extracted.srv6_endx_structure l ⦃ r => codepoint r.1 endXSidAllowed ⦄ := by
  constructor
  · apply Std.WP.spec_mono (srv6_end_structure_spec ht hc l p hpre hp)
    rintro r ⟨⟨c, hc1, hc2⟩, _⟩
    refine ⟨c, hc1, ?_⟩
    simp only [endClass, hb, ht0, ite_true, cpEnd] at hc2
    simp only [endSidAllowed]; simp at hc2 ⊢; omega
  · apply Std.WP.spec_mono (srv6_endx_structure_spec ht hc l p hpre hp)
    rintro r ⟨⟨c, hc1, hc2⟩, _⟩
    refine ⟨c, hc1, ?_⟩
    simp only [endXClass, hb, cpEndX] at hc2
    simp only [endXSidAllowed]; simp at hc2 ⊢; omega

/-- RFC 9352 §10 (same text as above); §7.2: "Please note that not all behaviors defined in
[RFC8986] are defined in this document, e.g., End.T is not."

Counterexample: for a classic locator bound to a VRF (`table_id ≠ 0`), the End SID sub-TLV carries
End.T (codepoints 9-12, 36-39), none of which Table 1 allows in the End SID sub-TLV. -/
theorem rfc9352_10_violation_end_t (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128)
    (hb : l.behavior = none) (ht0 : l.table_id ≠ 0#u32) :
    extracted.srv6_end_structure l ⦃ r =>
      codepoint r.1 cpEndT ∧ ¬ codepoint r.1 endSidAllowed ⦄ := by
  apply Std.WP.spec_mono (srv6_end_structure_spec ht hc l p hpre hp)
  rintro r ⟨⟨c, hc1, hc2⟩, _⟩
  simp only [endClass, hb, ht0, ite_false] at hc2
  refine ⟨⟨c, hc1, hc2⟩, ?_⟩
  rintro ⟨c', hc1', hc2'⟩
  rw [hc1] at hc1'
  obtain rfl := Result.ok_injective hc1'
  simp only [cpEndT, endSidAllowed] at hc2 hc2'
  simp at hc2 hc2'; omega

/-- RFC 9352 §10 (same text as above), read with RFC 9800 §8: "The CSID-flavored behaviors
introduced by this document are advertised in the same manner as their base SRv6 endpoint
behaviors".

For a uSID locator bound to a VRF, the End SID sub-TLV carries uT (codepoints 85-92), the CSID
flavor of End.T, whose base behavior Table 1 does not allow in the End SID sub-TLV. -/
theorem rfc9352_10_end_sid_ut (ht : OptionTryStd) (hc : OptionCloneStd)
    (l : extracted.Locator) (p : shims.Ipv6Net)
    (hpre : l.prefix = some p) (hp : p.len.val ≤ 128)
    (hb : l.behavior = some .Usid) (ht0 : l.table_id ≠ 0#u32) :
    extracted.srv6_end_structure l ⦃ r => codepoint r.1 cpUT ⦄ := by
  apply Std.WP.spec_mono (srv6_end_structure_spec ht hc l p hpre hp)
  rintro r ⟨hcp, _⟩
  simpa [endClass, hb, ht0] using hcp

end isis_srv6

#print axioms isis_srv6.rfc9352_7_2_end_sid_in_locator
#print axioms isis_srv6.rfc9352_8_endx_sid_in_locator
#print axioms isis_srv6.rfc9352_8_endx_sid_none_when_no_room
#print axioms isis_srv6.rfc9352_9_one_sid_structure
#print axioms isis_srv6.rfc9352_9_sid_structure_sum_le_128_iff
#print axioms isis_srv6.rfc9352_9_violation_slash120
#print axioms isis_srv6.rfc9352_10_classic_behaviors_allowed
#print axioms isis_srv6.rfc9352_10_violation_end_t
#print axioms isis_srv6.rfc9352_10_end_sid_ut
