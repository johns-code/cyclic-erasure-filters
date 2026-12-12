# When are two erased columns simultaneously cheapest to repair?

[Read the preprint (PDF)](sparse-repair.pdf) · [Editable manuscript](sparse-repair.tex) · [Computed census](census.json)

The seven-cell Frobenius shtuka led us to a question about cyclic erasure codes. When three columns are missing, which two should a decoder recover first? We count the shifted inputs in each column's direct inverse filter. At seven lanes every triple has two targets with two-tap inverses. For an odd ring of at least eleven lanes, two targets can both reach the theoretical minimum exactly when the three erased sites form an arithmetic progression whose step is coprime to the ring length.

For a prime length `p ≥ 11`, exactly `3/(p−2)` of unordered erasure triples have two minimum-weight targets. Across primes of at least five, every triple has at least one such target exactly at lengths 5, 7, 11, 17 and 23. The minima concern direct filters. Optimized hardware or software can share operations or use tables.

## Reproduce the results

Run these commands from this directory with Python 3.10 or later. Both programs use only the standard library.

```sh
python census.py --check census.json
python referee_checks.py
```

The first command inverts polynomials by extended Euclid and compares every reported field with the frozen census. It covers all normalized ratios at odd lengths 5 through 255, including noninvertible cases. The prime counts represent 2,069,627 unordered triples through 127 using affine symmetry. The second command searches physical shift masks independently, compares both representatives on an even-column basis, and tests the indicated multi-erasure family at Mersenne lengths.

## Recheck the Lean sources

Use Lean 4.19.0 and its bundled standard library. The included toolchain pin is recognized by elan. Each file is independent.

```sh
lean -DwarningAsError=true SparseBound.lean
lean -DwarningAsError=true Incidence.lean
lean -DwarningAsError=true PrimeChecks.lean
```

| Source | Checked claim | Compiler transcript |
| --- | --- | --- |
| [SparseBound.lean](SparseBound.lean) | A direct inverse of a product of `s` differences must have at least `(n−1)/2^s` taps. The theorem uses cyclic lists of arbitrary length and the responses to even two-pulse inputs. | [Output](sparse-bound-lean.txt) |
| [Incidence.lean](Incidence.lean) | For arbitrary `k ≥ 3`, the signed divisor congruence in the two-target proof forces the same signed value at both sites. | [Output](incidence-lean.txt) |
| [PrimeChecks.lean](PrimeChecks.lean) | Direct finite checks of the inverse masks, divisor test and unordered triple counts at every prime from 5 through 37. | [Output](prime-checks-lean.txt) |

The interval-matching classification and the general counting argument are proved in the manuscript. Rebuild the PDF with `tectonic sparse-repair.tex`.

The public release also includes the seven-cell experiment that motivated this work under `seven-cell/`. From that directory, `python verify.py` checks the 31 earlier Lean declarations with the same toolchain. With Node.js installed, `python reproduce.py` repeats the comparison with conventional decoders. The seven-cell method ties conventional cyclic inversion at 56 word XORs from the syndromes. A lookup decoder won on the measured packed CPU workload.

## Attribution and review

An anonymous human contributor posed the question and requested practical comparisons and formalization. Codex and additional AI agents developed the proofs and manuscript, checked the literature, implemented the polynomial oracle and independently tested the physical masks. Internal reviewers found that previously published work covers the underlying cyclic factorizations and Mersenne periodicity. They requested explicit attribution and separate claims for the coding application, the finite tests and the Lean results. The preprint makes that distinction. This is an AI-assisted research preprint.
