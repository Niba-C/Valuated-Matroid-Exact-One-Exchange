# An exact-one symmetric exchange theorem for valuated matroids

Research manuscript, 31 December 2026. For any two bases A,B of a finite valuated matroid and subsets T⊆A\B and F⊆B\A with |T|>|F|, there are U⊆T and V⊆B\A of equal cardinality, with exactly one member of V outside F, such that both simultaneous exchanges are valid and their total value does not decrease. The initial pair may be arbitrary, not globally optimal. This generalizes the ordinary ALRV exact-one exchange and removes the optimal-pair restriction from Oki–Schwarcz v1 Proposition 5.10. It does not settle the full arbitrary-valuated bounded forcing in v3 Proposition 6.20, or arbitrary exact-count size/rank bounds.

## Contents and verification

- English eight-page paper and LaTeX source in paper/.
- All 24 original Lean modules (3,109 lines) plus one aggregate root; no compiled caches.
- Lean 4.36.0, pinned Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Full native build completed 2,139 jobs. Final declarations use only propext, Classical.choice and Quot.sound.
- Exact named export: 917,369 records, 48,245,220 bytes, SHA-256 155bc6ce36223e3ccab57e323a336892e176d20b6d296ea361f75787be92bef1. Independent nanoda checked 10,704 declarations with no typechecker errors (one pretty-printer diagnostic); con-ron accepted 9,840 declarations in verified mode. Both exit zero. The raw export is not included; the script regenerates it.
- Independent senior GPT-6.3 Astra ordinary mathematical review ACCEPT, final semantic ABI independently audited. No human peer review or established priority is claimed.

## Reproduce

Install the pinned Lean toolchain with its separately installed independent verifiers on PATH, then from the packet root:

```sh
cd lean
lake exe cache get
lake build +ValuedExchange
sh ../scripts/check-external.sh ValuedExchange ../recheck $(cat ../scripts/valued-declarations.txt)
```

The package SHA256SUMS covers all payload files except itself; SOURCE-CLOSURE.json tracks original module hashes. No private chat logs, internal reviews or raw Codex session traces are included. This public repository preserves the frozen proof and verifiable evidence, with editorially updated manuscript metadata, not a peer-reviewed publication or a claim of priority.

## Attribution

Research initiated and coordinated by Shaohang Ni, with AI-assisted mathematical research, formalization and independent review by OpenAI’s ChatGPT Dot (nicknamed Seed), GPT-6.3 Astra and GPT-6.2 Astra, as disclosed in the manuscript.

## Author and editorial revision

Shaohang Ni, Beijing Institute of Technology, Beijing, China. Email: [1120241342@bit.edu.cn](mailto:1120241342@bit.edu.cn). The 1 January 2027 editorial revision aligns author information, AI contribution and responsibility declarations, and stable source citations. The [pinned proof-source revision](https://github.com/Niba-C/Valuated-Matroid-Exact-One-Exchange/tree/5e22081a326bb743ef056ee2d6ecc96b21b19ded) is the already published historical snapshot, not the commit of this revised PDF. Mathematical sources and historical verification evidence are unchanged. See the paper for the exact scope and AI contribution statement.
