# IS-IS SRv6 (RFC 9352): MUST / SHOULD 対応表

**対象コミット: `74648fd47d47a944ad7798ac1240c0c245737942`**(`git fetch upstream` 後の upstream/main、2026-12-18 "Merge pull request #2892 from zebra-rs/srv6-sid-transposition")。
以下の行番号はすべてこのコミットでのものです。作業ブランチ `formal-srv6-isis` は slop-gate(upstream/main を含む)から切っています。

状態: **表のみ(証明前)**。

## 前提

- RFC 本文: `rfc/isis/rfc9352.txt`(`/home/ryskn/Zebra-rs/rfc-extra/rfc9352.txt` をコピー、sha256 `51db3ce6458c521c0859dc2c1e78ec2d3594014d5f326251453b58c7b7aa7b8e`)。
  "IS-IS Extensions to Support Segment Routing over the IPv6 Data Plane"(2023年2月)。コード中の引用 31 か所と `book/src/appendix-b-supported-rfcs.md` の記載から、IS-IS SRv6 の対応 RFC は 9352 で正しいことを確認しました。
- 要求文の抜き出し: 本文から BCP 14 のキーワード(MUST / MUST NOT / SHOULD / SHOULD NOT / SHALL / REQUIRED / RECOMMENDED)を含む文を、節番号付きで機械的に抜き出しました(§1.1 の定型文を除く 44 文)。§3、§4、§11 には該当する文がありません。
- 以前の資産との差分: `git diff 74648fd4 <対象>` は空です。以前の指摘 `findings/srv6-igp.md`(0a4a81a3 が対象)は、`findings/s3/r-igp-spf.md` の記録どおり IS-IS 関連のコードが同一なので参照しました。ただし行番号はこのコミットで読み直しています。
- 抽出の試行(分類 A の裏付け): ハーネス `/home/ryskn/Zebra-rs/formal-aeneas/rust/srv6_isis/isis_srv6`(`EXTRACT` の repo 行は作業クローンを指す)。Charon 0.2 秒、Aeneas 1.8 秒、`zlake build Srv6Isis` は成功(2.6 秒)。
  切り出した範囲は、Behavior とその変換(`sub/srv6.rs:10-338`)、LocatorBehavior / FLAVOR_* / Locator / `sid_structure`(`rib/segment_routing/locator.rs:19-148`)、SidStructure(`sid.rs:209-215`)、`function_addr` / `lib_addr`(`isis/srv6.rs:82-112`)、`IsisSub2Tlv` 一式と `psize`(`sub/prefix.rs`)、`srv6_sid_structure` 〜 `srv6_endx_structure`(`isis/lsp.rs:877-935`)です。
  手書きの shim: `Ipv6Addr`(u128)、`Ipv6Net`(addr と len。`network()` は ipnet と同じマスク計算)、serde / nom_derive の derive(何も生成しない proc-macro)。
- **外部関数の axiom**: `Locator::sid_structure` と `srv6_sid_structure` は `?` と `clone()` を使うため、Aeneas の生成した axiom `core.option.Option.Insts.CoreOpsTry_traitTry.branch`、`...FromResidualOptionNever.from_residual`、`core.option.Option.Insts.CoreCloneClone.clone` に依存します。これらの上の定理は `#print axioms` にこれらが出るので、「独自の axiom を使わない」に反するものとして表の「axiom」列に明記します。`function_addr`、`flavored`、`Behavior::with_flavors`、`From<Behavior> for u16` の生成定義には axiom が現れません。

分類: **A** 実コードを抽出して証明 / **B** 手書きモデルで証明 / **C** 証明の対象外、テストでしか確認できない / **D** 未実装。
状態の語: 「満たす(読み)」はコードを読んだ結果で未証明、「証明待ち」は A/B で着手前、「違反の疑い」は失敗テストと証明(反例)で確定させる予定のもの。

## 表

| # | 節 | 原文 | Rust(パス:行 @74648fd4) | 分類 | 状態 |
|---|---|---|---|---|---|
| R01 | §2 | (SRv6 Capabilities Flags の予約ビット)They MUST be set to zero on transmission and MUST be ignored on receipt. | 送信 `zebra-rs/src/isis/lsp.rs:1298-1300`(`IsisSubSrv6::default()`)、`crates/isis-packet/src/sub/cap.rs:288-321`。受信 `isis/lsdb.rs:244-246`(格納のみ) | C: `Srv6Flags` は `bitfield_struct` の proc-macro で、オフラインのキャッシュにこのクレートがなく抽出できない | 満たす(読み) |
| R02 | §5 | Locators MUST be advertised in the SRv6 Locator TLV (see Section 7.1). | `isis/lsp.rs:1405-1456` | C: `lsp_generate` 内の処理で、IsisTop 全体の状態(`sr_end_sid` の有無)に依存する | 満たす(読み)。ただし基本ロケータは `sr_end_sid` があるときだけ TLV 27 に入る(1406-1408)。TLV 236 側(1946-1952)にはこの条件がない |
| R03 | §5 | Forwarding entries for the locators advertised in the SRv6 Locator TLV MUST be installed in the forwarding plane of receiving SRv6-capable routers when the associated topology/algorithm is supported by the receiving node. | `isis/lsdb.rs:524-571`(`rebuild_sys_state`)、`isis/rib.rs:2633-2734`(`build_rib6_from_flex_algo`) | B: BTreeMap と IsisTop の状態にまたがる | **違反の疑い**(既存 SRV6-IGP-4)。(a) End SID sub-TLV の無いロケータは捨てる(lsdb.rs:532 `else { continue }`)。(b) 同じ algo の 2 個目のロケータは上書きされる(556-563)。(c) algo 0 の TLV 27 ロケータは経路にならない。失敗テストは `lsdb.rs` の `rebuild_sys_state` 直呼びの既存テスト(1605-)に倣って作る |
| R04 | §5 | Locators associated with algorithms 0 and 1 (for all supported topologies) SHOULD also be advertised in a Prefix Reachability TLV (236 or 237) ... | `isis/lsp.rs:1946-1952`、1966-1977 | C: 同上(`lsp_generate`) | 満たす(読み、algo 0)。algo 1 のロケータは設定する手段がない |
| R05 | §5 | ... the Prefix Reachability advertisement MUST be preferred when installing entries in the forwarding plane. | `isis/rib.rs`(algo 0 の IPv6 経路は TLV 236/237 からのみ作る)、`rib.rs:2633-2734` | C: 単一の関数ではなく、R03(c) で TLV 27 の algo 0 を使わないことの帰結 | 満たす(読み、自明)。Flex-Algo は TLV 236/237 側に同じ algorithm のものが無いので衝突しない |
| R06 | §5 | Locators associated with Flexible Algorithms ... SHOULD NOT be advertised in Prefix Reachability TLVs (236 or 237). | `isis/lsp.rs:1946-1952`(`sr_locator` のみ)、1398-1404 のコメント | C: 同上 | 満たす(読み) |
| R07 | §5 | SRv6 SIDs received from other nodes are not directly routable and MUST NOT be installed in the forwarding plane. | 格納 `isis/lsdb.rs:524-571`。利用 `isis/rib.rs:2744-2790`(colour 用の対応表)、`isis/tilfa.rs:274-340`(segment として) | C: すべての経路生成箇所についての否定命題で、関数単位の性質ではない | 満たす(読み) |
| R08 | §6 | When the prefix/SRv6 Locator is configured as anycast, the A-flag SHOULD be set. | `isis/lsp.rs:1422-1456`、2423-2433(Prefix Attribute Flags を付けない) | D | 未実装(anycast の設定が無く、属性フラグも送らない) |
| R09 | §6 | Otherwise, this flag MUST be clear. | 同上 | C | 満たす(読み、フラグを送らないため自明) |
| R10 | §6 | The A-flag MUST be preserved when the advertisement is leaked between levels. | — | D | 該当機能なし(TLV 27 のレベル間リークをしない) |
| R11 | §6 | The A-flag and the N-flag MUST NOT both be set. | 同 R08 | C | 満たす(読み、送らない) |
| R12 | §6 | If both the N-flag and the A-flag are set ..., the receiving routers MUST ignore the N-flag. | `isis/lsdb.rs:524-571`(TLV 27 の属性フラグを読まない) | C | 満たす(読み、自明) |
| R13 | §6 | If at least one of them sets the A-flag in its advertisement, the prefix/SRv6 Locator SHOULD be considered as anycast. | `isis/rib.rs:2730`(同じロケータは後勝ち。既存 SRV6-IGP-3) | D | 未実装 |
| R14 | §6 | A prefix/SRv6 Locator that is advertised by a single node and without an A-flag MUST be considered node specific. | `isis/rib.rs:2633-2734` | C | 満たす(読み)。すべてノード固有として扱う |
| R15 | §6 | All the nodes advertising the same anycast locator MUST instantiate the exact same set of SIDs under that anycast locator. | — | D | 未実装(anycast ロケータを扱わない) |
| R16 | §6 | ... it SHOULD advertise the Prefix Attribute Flags sub-TLV, if used, in both TLVs and use the same flags. | `isis/lsp.rs:2423-2433`、1422-1449 | D | 未実装(どちらにも付けない) |
| R17 | §6 | When included in the Locator TLV, the state of the X-flag ... MUST match the setting of the embedded "X-bit" ... in TLVs 236 and 237. | 同上 | C | 満たす(読み、TLV 27 に付けないので自明) |
| R18 | §6 | In case of any inconsistency ..., the ones advertised in the Prefix Reachability TLV MUST be preferred. | `isis/lsdb.rs:524-571` | C | 満たす(読み、TLV 27 側のフラグを使わない) |
| R19 | §7.1 | (TLV 27 の R ビット)They MUST be set to zero on transmission and MUST be ignored on receipt. | 送信 `isis/lsp.rs:1452-1455`(`flags: Default::default()`)。型 `sub/prefix.rs:1330-1337`(bitfield)。受信 `isis/lsdb.rs:524`(flags を読まない) | C: bitfield の proc-macro(R01 と同じ) | 満たす(読み) |
| R20 | §7.1 | (Locator entry Flags の予約ビット)They MUST be set to zero on transmission and MUST be ignored on receipt. | 送信 `isis/lsp.rs:1424`、1440(`flags: 0`)。受信 `isis/lsdb.rs:524-571`(読まない) | C: `lsp_generate` 内の定数 | 満たす(読み) |
| R21 | §7.1 | Number of bits in the SRv6 Locator field, which MUST be from the range (1-128). | 送信 `isis/lsp.rs:1422-1427`(設定値そのまま)、設定 `rib/segment_routing/locator.rs:299-301`(長さの検証なし) | C: 設定から LSP までの経路全体 | **違反の疑い**(要確認)。`::/0` のロケータを設定すると Loc-Size 0 を送るとみられる |
| R22 | §7.1 | The entire TLV MUST be ignored if the Loc-Size is outside this range. | `sub/prefix.rs:1185-1212`(`ptakev6`: 0 を `::/0` として受理)、1380-1398、1406-1418(`many0_complete`) | B: nom のコンビネータ(`take` などが返すクロージャ、`IResult`、`many0_complete`)は抽出できない | **違反の疑い**(既存 SRV6-IGP-2)。0 は受理され、129 は途中で切れて前の entry だけ残る |
| R23 | §7.1 | Trailing bits MUST be set to zero and ignored when received. | 送信 `isis/lsp.rs:1422-1427`、`sub/prefix.rs:1363-1371`(`addr()` の octet をそのまま書く)、`locator.rs:299-301`(trunc しない)。受信 `sub/prefix.rs:1203-1206`(保持)、`isis/rib.rs:2730`(経路は `trunc()`) | B: `Srv6Locator::emit` は `BytesMut` と全 sub-TLV 型(bitfield に依存)を引き込む | 送信: **違反の疑い**(ホストビット付きの設定でホストビットを送る)。受信: 満たす(読み、経路計算は trunc する) |
| R24 | §7.1 | Any sub-TLV that is not allowed in the SRv6 Locator TLV MUST be ignored. | `sub/prefix.rs:22-40`、`sub/mod.rs:16-37`、`isis/lsdb.rs:532-552`、`isis/egress_protection.rs:159` | C: nom_derive による分岐 | 満たす(読み) |
| R25 | §7.1 | The Prefix Attribute Flags sub-TLV SHOULD be included in the Locator TLV. | `isis/lsp.rs:1410-1449` | D | 未実装 |
| R26 | §7.1 | The Prefix Attribute Flags sub-TLV MUST be included in the Locator TLV when it is leaked upwards ... or originated as a result of the redistribution ... | — | D | 該当機能なし(リークも再配布もしない) |
| R27 | §7.2 | (End SID Flags)They MUST be set to zero on transmission and MUST be ignored on receipt. | 送信 `isis/lsp.rs:1411`、1444(`flags: 0`)。受信 `isis/lsdb.rs:533-551` | C: `lsp_generate` 内の定数 | 満たす(読み) |
| R28 | §7.2 | Any sub-sub-TLV that is not allowed in the SRv6 End SID sub-TLV MUST be ignored. | `sub/prefix.rs:325-333`、`isis/lsdb.rs:536-542` | C | 満たす(読み) |
| R29 | §7.2 | The SRv6 End SID MUST be allocated from its associated locator. | `rib/segment_routing/locator.rs:105-107`(`node_sid_addr`)、`isis/inst.rs:4024-4061`、3879-3911、`isis/lsp.rs:1406-1449` | A: `Locator::node_sid_addr` のアドレスがロケータに含まれること。`sr_end_sid` が現在のロケータと一致し続けることは状態の不変条件で C | 証明待ち。axiom: `Option::map` の扱い次第(未確認) |
| R30 | §7.2 | SRv6 End SIDs that are not allocated from the associated locator MUST be ignored. | `isis/lsdb.rs:532-551`(検査なし) | B: `rebuild_sys_state` のモデル | **違反の疑い**(既存 SRV6-IGP-5)。失敗テストは R03 と同じ方法で作る |
| R31 | §7.2 | For a given MTID/Locator, the algorithm MUST be the same in all TLVs. | `isis/lsp.rs:1405-1456` | C: 同じプレフィックスを基本と Flex-Algo の両方に結び付ける設定を拒むかに依存する | 要確認 |
| R32 | §7.2 | If this restriction is not met, all TLVs for that MTID/Locator MUST be ignored. | `isis/lsdb.rs:524-571` | D | 未実装(検査なし) |
| R33 | §8 | All SIDs advertised in SRv6 End.X SID and SRv6 LAN End.X SID sub-TLVs MUST be a subnet of a Locator with matching topology and algorithm that are advertised by the same node in an SRv6 Locator TLV. | アドレス `isis/srv6.rs:82-90`(`function_addr`)、`isis/neigh.rs:306`、400。algorithm `isis/lsp.rs:1027-1059`。topology `isis/lsp.rs:1699-1768`(MT-2 では TLV 222)と 1452-1455(TLV 27 は常に MTID 0) | アドレス部: **A**(`function_addr`、axiom なし)。algorithm 部: B。topology 部: C | アドレス部: 証明待ち。topology 部: **違反の疑い**。MT-IPv6 では End.X が MTID 2 なのに、ロケータは MTID 0 でしか広告されない(既存 SRV6-IGP-8 の帰結) |
| R34 | §8 | SIDs that do not meet this requirement MUST be ignored. | `isis/tilfa.rs:274-340`(検査なし) | D | 未実装 |
| R35 | §8.1 | Reserved bits MUST be zero when originated and MUST be ignored when received. | 送信 `isis/lsp.rs:1039`、1048、1736、1746(`flags: 0`)。受信 `isis/tilfa.rs:309-333` | C | 満たす(読み) |
| R36 | §8.1 | Any sub-sub-TLV that is not allowed in SRv6 End.X SID sub-TLV MUST be ignored. | `isis/tilfa.rs:250-260` | C | 満たす(読み) |
| R37 | §8.2 | Reserved bits MUST be zero when originated and MUST be ignored when received. | 同 R35(LAN) | C | 満たす(読み) |
| R38 | §8.2 | Any sub-sub-TLV that is not allowed in SRv6 LAN End.X SID sub-TLV MUST be ignored. | 同 R36 | C | 満たす(読み) |
| R39 | §9 | The IS-IS SRv6 SID Structure sub-sub-TLV MUST NOT appear more than once in its parent sub-TLV. | `isis/lsp.rs:877-886`(`srv6_sid_structure`)、903-935 | **A** | 証明待ち。axiom: Option の `Try::branch` / `from_residual` / `clone` に依存 |
| R40 | §9 | If it appears more than once in its parent sub-TLV, the parent sub-TLV MUST be ignored by the receiver. | `isis/lsdb.rs:536-542`(最初のものを採用)、`isis/tilfa.rs:250-260` | B | **違反の疑い**(未実装。既存 SRV6-IGP-6)。失敗テストは R03 と同じ方法で作る |
| R41 | §9 | The sum of all four sizes advertised in the IS-IS SRv6 SID Structure sub-sub-TLV MUST be less than or equal to 128 bits. | `rib/segment_routing/locator.rs:125-147`(`sid_structure`)、`isis/lsp.rs:877-886`、設定 `locator.rs:299-301` | **A** | **違反の疑い**。通常 / uSID は合計がプレフィックス長+16 になるので、/113 以上で 128 を超える。REPLACE も /113 以上で超える。長さの検証が無い。反例の定理と失敗テストで確定させる。axiom: R39 と同じ |
| R42 | §9 | If the sum ... is larger than 128 bits, the parent sub-TLV MUST be ignored by the receiver. | `sub/prefix.rs:280-306`(sub-sub-TLV だけ Unknown にする)、`sub/mod.rs:16-37`、`isis/lsdb.rs:533-551`(親の End SID は残る) | B: nom | **違反の疑い**(既存 SRV6-IGP-6) |
| R43 | §9 | It MUST NOT be used at a transit node ... for forwarding packets. | `isis/tilfa.rs:656-`(PLR の headend 側の圧縮のみ)、自ノード SID の FIB 登録 | C | 満たす(読み) |
| R44 | §10 | If a behavior is advertised, it MUST only be advertised in the TLV(s) marked with "Y" ... and MUST NOT be advertised in the TLV(s) marked with "N" ... | `isis/lsp.rs:891-935`(`flavored`、`srv6_end_structure`、`srv6_endx_structure`)、`sub/srv6.rs:184-338` | **A** | 証明待ち。通常ロケータ(table_id = 0)は End 1-4, 28-31 と End.X 5-6 になる見込み。**違反の疑い**: VRF に結び付けた通常ロケータは End SID sub-TLV で End.T(9-12, 36-39)を広告する(表に行が無く、§7.2 に "End.T is not" とある)。uSID の uT(85-92)も、RFC 9800 §8 の「ベースの Behavior と同じ方法で広告する」によれば、ベースが End.T なので同じ問題になる。uN / uA / REPLACE は RFC 9352 の表には無いが、RFC 9800 §8 でベースの End / End.X に準じる。axiom: `srv6_end_structure` は R39 と同じ、`flavored` / `with_flavors` / コードポイント変換は無し |
| R45 | §12 | ... the stronger authentication mechanisms defined in the aforementioned documents SHOULD be used. | `isis/auth.rs` | C: 運用の設定 | 設定次第(RFC 5304 / 5310 に対応) |

## 集計

全 45 行。R33 は部分ごとに分類が異なるので別に数えます。

| 分類 | 件数 | 番号 |
|---|---|---|
| A | 4 + R33 の一部 | R29, R39, R41, R44, R33(アドレス部) |
| B | 6 + R33 の一部 | R03, R22, R23, R30, R40, R42, R33(algorithm 部) |
| C | 25 + R33 の一部 | R01, R02, R04, R05, R06, R07, R09, R11, R12, R14, R17, R18, R19, R20, R21, R24, R27, R28, R31, R35, R36, R37, R38, R43, R45, R33(topology 部) |
| D | 9 | R08, R10, R13, R15, R16, R25, R26, R32, R34 |

- 違反の疑い(10 件): R03, R21, R22, R23(送信), R30, R33(topology 部), R40, R41, R42, R44(End.T / uT)。
- D のうち MUST で、該当する機能があるのに実装していないもの(不適合): R32, R34。R10 と R26 は該当機能なし。
- 要確認: R31。

## 表の外の関連事項

- SRV6-IGP-1(既存): TLV 27 を 255 octet で分割しない(`isis/lsp.rs:284-298`、`sub/prefix.rs:1432-1455`)。ISO 10589 の TLV 長の規則への違反で、RFC 9352 の MUST / SHOULD ではないため表には入れていません(§7.2 の分割は MAY)。

## 次の手順(承認後)

1. A: R41 の反例(`/113` 以上)、R44(通常ロケータの範囲と End.T の反例)、R29、R33(アドレス部)、R39 の順に、生成された定義そのものについて証明する。
2. B: R03, R30, R40, R42, R22, R23 の手書きモデル。
3. 違反の疑いの各項目について、失敗テストを書いて表の状態を「違反」に更新する。
4. 証明はこのリポジトリの `formal/` に、formal-aeneas と同じ構成(`rust/<task>/<crate>`、`ZebraAeneas/<Task>/`、`lakefile.lean`)で置く。
