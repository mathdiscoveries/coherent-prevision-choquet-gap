# Exact finite-space bounds and pure-event 1/e law for coherent lower previsions and Choquet integration (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of exact finite-space bounds, total-variation Hausdorff duality, simultaneous event-core attainment, core transfer, exact pure-event gap `1/4` at `n = 4`, rational-gamble cyclic replication, and the pure-event `1/e` supremum and nonattainment law for coherent lower previsions and Choquet integration.

Companion write-up and archive: <https://mathdiscoveries.org/results/coherent-prevision-choquet-gap>.

## Verification Surface

- `Challenge.lean`: Frozen specification containing the 9 specification definitions and 15 compared theorem statements.
  The companion paper counts 9 main results and 6 supporting statements among these 15. The `is_main` flags in `fidelity.json` give 13 main results and 2 supporting statements. The four additional main results in that file are the two inequalities behind the comparison (`choquet_le_naturalExtension` and `naturalExtension_le_lowerPrevision`), the exact finite-space bound (`credal_choquet_gap_le_exact`) and the scalar limit (`pure_event_supremum_tendsto_inv_e`).
- `Solution.lean`: Re-exports `CoherentPrevisionChoquetGap` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 15 compared theorems under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `CoherentPrevisionChoquetGap/Sanity.lean`: Affirmative and negative definition checks across the 9 specification definitions plus 12 hypothesis-satisfiability witnesses covering all 12 binder-bearing compared theorems.
- `CoherentPrevisionChoquetGap/Verify.lean` and `CoherentPrevisionChoquetGap/axioms.out`: `#print axioms` reports for the 114 explicitly listed public theorems and lemmas in the main `CoherentPrevisionChoquetGap` library (15 compared + 99 supporting; library definitions are not queried by `#print axioms`, and `CoherentPrevisionChoquetGap/Sanity.lean` is audited separately).
- `CoherentPrevisionChoquetGap/receipt.json` and `CoherentPrevisionChoquetGap/fidelity.json`: Kernel verification receipt and automated statement-fidelity assessment (`15 of 15` claims exact, `0` blocking reds). In `fidelity.json`, `domain_model_checks` assesses the 9 definitions from `Challenge.lean` separately. The `scope.supporting` count covers the 99 declarations queried by `Verify.lean` outside the list in `comparator.json`.

## Build and Comparator Replay

```sh
lake build CoherentPrevisionChoquetGap Challenge Solution CoherentPrevisionChoquetGap.Sanity
lake env lean CoherentPrevisionChoquetGap/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key attributed antecedents and related literature cited in the companion preprint or logged in the literature search:

- T. P. Hill and R. P. Kertz, *Stop rule inequalities for uniformly bounded sequences of random variables*, Trans. Amer. Math. Soc. 278 (1983), 197-207, `doi:10.1090/s0002-9947-1983-0697070-7` (scalar curve `((k-2)/(k-1))^(k-1)`).
- D. Skulj and R. Hable, *Coefficients of ergodicity for imprecise Markov chains*, ISIPTA '09, Durham (2009), `http://www.sipta.org/isipta09/proceedings/papers/s039.pdf` (total-variation Hausdorff duality, Theorem 1).
- D. Skulj and R. Hable, *Coefficients of ergodicity for Markov chains with uncertain parameters*, Metrika 76 (2013), 107-133, `doi:10.1007/s00184-011-0378-0`.
- R. Hable, *Data-based decisions under complex uncertainty*, PhD thesis, LMU Munich (2009), Lemma 6.7 (secondary attribution via Skulj and Hable 2009; full text unread) ([doi:10.5282/edoc.9874](https://doi.org/10.5282/edoc.9874)).
- G. de Cooman, M. C. M. Troffaes, and E. Miranda, *n-Monotone exact functionals*, J. Math. Anal. Appl. 347(1) (2008), 143-156, `doi:10.1016/j.jmaa.2008.05.071`, `arXiv:0801.1962` (Counterexample 1 and Theorem 11 imply the known `n <= 3` vanishing `pure_event_gap_le_three_eq_zero`, citing P. Walley, Warwick Statistics Research Report 22, 1981, as secondary attribution; included in Lean 4 as a self-contained baseline alongside the `n = 4` optimization and pure-event `1/e` law).
- G. Choquet, *Theory of capacities*, Ann. Inst. Fourier 5 (1954), 131-295, `doi:10.5802/aif.53`.
- S. Doria, R. Mesiar, and A. Seliga, *Integral representation of coherent lower previsions by super-additive integrals*, Axioms (2020), `doi:10.3390/axioms9020043`.
- Y. Even and E. Lehrer, *Decomposition-integral: unifying Choquet and the concave integrals*, Economic Theory (2014), `doi:10.1007/s00199-013-0780-0`.
- M. Caprio, M. Chen, S. L. Chau, and K. Muandet, *Fixed points and envelope dynamics on credal hyperspaces* (2025), `arXiv:2510.04769`.
- X. Gonzalez-Garcia, S. L. Chau, J. Rodemann, M. Caprio, K. Muandet, H. Bustince, S. Destercke, E. Hüllermeier, and Y. Sale, *Quantification of credal uncertainty: a distance-based approach* (2026), `arXiv:2603.27270`.
- V. Kratschmer, *Coherent lower previsions and Choquet integrals*, Fuzzy Sets and Systems (2003), `doi:10.1016/s0165-0114(02)00545-6`.
- E. Lehrer, *A new integral for capacities*, Economic Theory 39 (2009), 157-176, `doi:10.1007/s00199-007-0302-z`.
- G. Li, *Concave integral with respect to imprecise probabilities*, Int. J. General Systems (2012), `doi:10.1080/03081079.2012.697733`.
- I. Montes, E. Miranda, and P. Vicig, *2-monotone outer approximations of coherent lower probabilities*, IJAR 101 (2018), 181-205, `doi:10.1016/j.ijar.2018.07.004`.
- D. Nieto-Barba, E. Miranda, and I. Montes, *The total variation distance for comparing non-additive measures*, IJUFKS (2025), `doi:10.1142/s0218488525400112`.
- L. S. Shapley, *Cores of convex games*, Int. J. Game Theory 1 (1971), 11-26, `doi:10.1007/bf01753431`.
- D. Skulj, *Perturbation bounds and degree of imprecision for uniquely convergent imprecise Markov chains* (2016), `arXiv:1602.08901`.
- D. Skulj, *Error bounds for finite approximations of coherent lower previsions on finite probability spaces* (2019), `arXiv:1609.05661`.
- D. Skulj, *Normal cones corresponding to credal sets of lower probabilities* (2022), `arXiv:2201.10161`.
- M. C. M. Troffaes and G. de Cooman, *Lower Previsions*, Wiley (2014), `doi:10.1002/9781118762622`.
- Z. Wang and G. J. Klir, *Choquet integrals and natural extensions of lower probabilities*, IJAR 16 (1997), 137-147, `doi:10.1016/s0888-613x(96)00078-3`.
- Renato Pelessoni, Paolo Vicig, "Weakly Consistent Extensions of Lower Previsions" ([arXiv:1803.09940](https://arxiv.org/abs/1803.09940)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
