use std::collections::VecDeque;
use std::net::Ipv6Addr;

use super::*;
use crate::config::{Args, ConfigOp};
use crate::isis::Isis;
use crate::isis::inst::commit_and_microloop_gate_tests::fresh_isis;
use crate::isis::link::{IsisLink, LinkConfig, LinkState, LinkTimer, NetworkType};
use crate::isis::neigh::{AlgoEndxSid, Neighbor};

const END_X: &str = "2001:db8:1:e000::";
const ALGO_END_X: &str = "2001:db8:128:e000::";

fn locator(prefix: &str) -> Locator {
    Locator {
        prefix: Some(prefix.parse().unwrap()),
        ..Default::default()
    }
}

fn link_with_endx(isis: &Isis, network_type: NetworkType) -> IsisLink {
    let peer = IsisSysId {
        id: [0, 0, 0, 0, 0, 9],
    };
    let (ptx, prx) = tokio::sync::mpsc::unbounded_channel();
    Box::leak(Box::new(prx));
    let mut link = IsisLink {
        ifindex: 7,
        ptx,
        read_task: tokio::spawn(async {}),
        flags: netlink_packet_route::link::LinkFlags::empty(),
        circuit_id: 0,
        config: LinkConfig::default(),
        state: LinkState::default(),
        timer: LinkTimer::default(),
    };
    link.state.set_level(IsLevel::L1L2);
    link.config.enable.v6 = true;
    *link.state.adj.get_mut(&Level::L2) = Some((IsisNeighborId::from_sys_id(&peer, 0), None));
    let mut nbr = Neighbor::new(isis.tx.clone(), 7, network_type, peer, None);
    nbr.state = NfsmState::Up;
    nbr.endx_sid = Some((0xe000, END_X.parse().unwrap()));
    nbr.algo_endx_sids.insert(
        128,
        AlgoEndxSid {
            addr: ALGO_END_X.parse().unwrap(),
            lib_addr: None,
        },
    );
    link.state.nbrs.get_mut(&Level::L2).insert(peer, nbr);
    link
}

fn advertise_definition(isis: &mut Isis, algo: &str) {
    let args = Args(VecDeque::from([algo.to_string(), "true".to_string()]));
    isis.flex_algo
        .exec(
            "/router/isis/flex-algo/advertise-definition".to_string(),
            args,
            ConfigOp::Set,
        )
        .unwrap();
    isis.flex_algo.commit();
}

fn router(mt_v6: bool, network_type: NetworkType) -> Isis {
    let mut isis = fresh_isis();
    let base = locator("2001:db8:1::/48");
    let algo = locator("2001:db8:128::/48");
    isis.config.sr_srv6_enabled = true;
    isis.sr_end_sid = base.node_sid_addr();
    isis.sr_locator = Some(base);
    isis.sr_flex_algo_end_sid
        .insert(128, algo.node_sid_addr().unwrap());
    isis.sr_flex_algo_locators.insert(128, algo);
    advertise_definition(&mut isis, "128");
    if mt_v6 {
        isis.config.mt_enabled = true;
        isis.config.mt_topologies.insert(MtId::Ipv6Unicast);
    }
    let link = link_with_endx(&isis, network_type);
    isis.links.insert(7, link);
    isis
}

fn originated(isis: &mut Isis) -> Vec<IsisTlv> {
    lsp_generate(&mut isis.top(), Level::L2, None)
        .into_iter()
        .flat_map(|lsp| lsp.tlvs)
        .collect()
}

fn end_xs(tlvs: &[IsisTlv]) -> Vec<(u16, Algo, Ipv6Addr)> {
    let entries = tlvs.iter().flat_map(|tlv| match tlv {
        IsisTlv::ExtIsReach(r) => r.entries.iter().map(|e| (0, e)).collect(),
        IsisTlv::MtIsReach(r) => r.entries.iter().map(|e| (r.mt.id(), e)).collect(),
        _ => Vec::new(),
    });
    entries
        .flat_map(|(mtid, entry)| entry.subs.iter().map(move |sub| (mtid, sub)))
        .filter_map(|(mtid, sub)| match sub {
            neigh::IsisSubTlv::Srv6EndXSid(x) => Some((mtid, x.algo, x.sid)),
            neigh::IsisSubTlv::Srv6LanEndXSid(x) => Some((mtid, x.algo, x.sid)),
            _ => None,
        })
        .collect()
}

fn locators(tlvs: &[IsisTlv]) -> Vec<(u16, Algo, String)> {
    tlvs.iter()
        .filter_map(|tlv| match tlv {
            IsisTlv::Srv6(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| t.locators.iter().map(|l| (t.flags.mtid(), l)))
        .map(|(mtid, l)| (mtid, l.algo, l.locator.to_string()))
        .collect()
}

/// RFC 9352 §8: "All SIDs advertised in SRv6 End.X SID and SRv6 LAN
/// End.X SID sub-TLVs MUST be a subnet of a Locator with matching
/// topology and algorithm that are advertised by the same node in an
/// SRv6 Locator TLV." With MT 2 they are on the TLV 22 and the TLV 222
/// entries, so the locators are advertised for MTID 0 and for MTID 2.
#[tokio::test]
async fn rfc9352_8_every_endx_sid_is_in_a_locator_of_its_topology_and_algorithm() {
    for network_type in [NetworkType::P2p, NetworkType::Lan] {
        let tlvs = originated(&mut router(true, network_type));
        let end_xs = end_xs(&tlvs);
        let algo_0: Ipv6Addr = END_X.parse().unwrap();
        let algo_128: Ipv6Addr = ALGO_END_X.parse().unwrap();
        for want in [
            (0, Algo::Spf, algo_0),
            (0, Algo::FlexAlgo(128), algo_128),
            (2, Algo::Spf, algo_0),
            (2, Algo::FlexAlgo(128), algo_128),
        ] {
            assert!(end_xs.contains(&want), "{want:?} not in {end_xs:?}");
        }
        let locators = locators(&tlvs);
        for (mtid, algo, sid) in end_xs {
            assert!(
                locators.iter().any(|(m, a, l)| *m == mtid
                    && *a == algo
                    && l.parse::<Ipv6Net>().unwrap().contains(&sid)),
                "MT {mtid} {algo:?} {sid} is in none of {locators:?}"
            );
        }
    }
}

/// The locators of MTID 2 carry the End SIDs those of MTID 0 do.
#[tokio::test]
async fn both_topologies_advertise_the_same_locators() {
    let tlvs = originated(&mut router(true, NetworkType::P2p));
    let srv6: Vec<&IsisTlvSrv6> = tlvs
        .iter()
        .filter_map(|tlv| match tlv {
            IsisTlv::Srv6(t) => Some(t),
            _ => None,
        })
        .collect();
    assert_eq!(
        srv6.iter().map(|t| t.flags.mtid()).collect::<Vec<_>>(),
        [0, 2]
    );
    assert_eq!(srv6[0].locators, srv6[1].locators);
    assert!(srv6[1].locators.iter().all(|l| !l.subs.is_empty()));
}

/// Without MT 2 there is one topology and its locators are of MTID 0.
#[tokio::test]
async fn without_mt2_locators_are_of_the_base_topology_only() {
    let tlvs = originated(&mut router(false, NetworkType::P2p));
    assert_eq!(
        locators(&tlvs),
        [
            (0, Algo::Spf, "2001:db8:1::/48".to_string()),
            (0, Algo::FlexAlgo(128), "2001:db8:128::/48".to_string()),
        ]
    );
}
