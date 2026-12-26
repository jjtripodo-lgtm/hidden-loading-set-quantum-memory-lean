# Exact quantum memory with a hidden loading set: the maximum-matching law

John Tripodo, independent researcher. AI-assisted mathematical research and formalization.

Consider d sites and a nonempty, covering family of allowed loading sets. A memory is loaded with independently uniform bits at a permitted subset. An independent command can flip any subset of sites. A subsequent single-site measurement returns the flipped bit exactly if loaded and is fair otherwise. Averaging over the loaded bits gives the same pre-command memory state for every permitted loading set. No free persistent side memory is available.

Let G join sites that are never simultaneously loaded, and let nu(G) denote its maximum matching size. The optimum classical output dimension is 2^d and the optimum quantum output dimension is 2^(d-nu(G)). Both optima are attained with input and output dimensions equal to these values. The converse covers arbitrary finite input/output carriers, stochastic maps or Kraus channels, and bounded signed readings in the stated model.

This repository contains a standalone Lean 4 formalization of the exact operational result. The classical endpoints are Matching.C1 and Matching.C2; Matching.MAIN states the quantum lower bound and attainment. The underlying definitions in Matching/Defs.lean specify the precise model. It does not formalize the independent graph-algebra statement as a standalone theorem, approximate hiding/recovery, thermodynamic accounting, or a general capacity statement.

## Reproduce

Lean v4.36.0, Mathlib pinned in lake-manifest.json.

    lake exe cache get
    lake build Matching Solution
    lake env lean --trust=0 Audit.lean
    lake build Challenge
    lake comparator --config comparator.json

The full standalone solution build completed locally with 18,279 Lake jobs using pinned cached Mathlib dependencies. All twelve target axiom reports list only propext, Classical.choice, Quot.sound. The Challenge contains twelve intentional proof placeholders, and is built separately; none occur in the Solution. The protected Comparator has not yet passed: the local host refused Bubblewrap isolation. The package is intended for Palomar’s official protected verification, and no protected or registry result is claimed unless confirmed.

## Context

The classical converse is a form of the classical information-theoretic single-server privacy argument (Chor–Goldreich–Kushilevitz–Sudan, FOCS 1995); the matching theorem and Pauli construction use established mathematical tools. Related work includes quantum private information retrieval (arXiv:1902.09768), random access codes (quant-ph/9904093) and Pauli operator representations (arXiv:2206.13040). The candidate contribution is the exact quantum converse allowing arbitrary machines. Priority has not been established; automated proof verification is not human peer review.

The paper is being prepared separately. The Lean code is licensed Apache-2.0. The author-approved manuscript license is CC BY 4.0 when the paper is deposited.
