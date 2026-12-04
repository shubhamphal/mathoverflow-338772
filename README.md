# Mathoverflow338772

Lean 4 resolution of [MathOverflow Question 338772](https://mathoverflow.net/questions/338772), *"When is being flat a derived invariant?"* (posed by Mare on August 20, 2019, with comment 847636 by Jeremy Rickard on August 21, 2019), accompanied by an AMS LaTeX paper in [`paper/mathoverflow_338772.pdf`](paper/mathoverflow_338772.pdf).

## Main Results

Let $k$ be a commutative ring with identity. Flatness over $k$ is a *$k$-linear derived invariant* (`IsFlatDerivedInvariant k`) if whenever $A$ and $B$ are associative unital $k$-algebras with a $k$-linear triangulated equivalence $\mathsf{D}(A) \simeq \mathsf{D}(B)$ and $A$ is flat over $k$, the algebra $B$ is also flat over $k$. All definitions and universe-polymorphic theorems live in `Mathoverflow338772.lean` (`namespace Mathoverflow338772`):

- **Unconditional classification and quantitative flat descent** (`tiltingComplex_hasFlatDimLE`, `derivedEquivalent_exists_tiltingComplex`, `derivedEquivalent_hasFiniteFlatDim`, `exists_derivedEquivalent_not_flat_of_hasFlatDimOne`, `flat_derived_invariant_tfae`, `mathoverflow_338772`): `IsFlatDerivedInvariant k` holds if and only if the big finitistic flat dimension vanishes ($\mathrm{FFD}(k) = 0$, `HasFinitisticFlatDimZero k`), equivalently $k$ has no (not necessarily finitely generated) module of flat dimension $1$, and coincides with invariance under bounded derived equivalences, tilting complexes, and $1$-tilting modules.
- **Noetherian and module-finite regimes** (`noetherian_flat_derived_invariant_iff`, `isFlatDerivedInvariant_of_isArtinianRing`, `zmod_flat_derived_invariant_iff`, `noetherian_moduleFinite_flat_derived_invariant_iff`): for Noetherian $k$, `IsFlatDerivedInvariant k` holds iff $\mathrm{Spec}(k) = \mathrm{Ass}(k)$ (in particular for every Artinian $k$, and for $\mathbb{Z}/n\mathbb{Z}$ iff $n \ne 0$), whereas derived invariance among module-finite $k$-algebras holds iff $\mathrm{MaxSpec}(k) \subseteq \mathrm{Ass}(k)$, iff $\mathrm{fFD}(k) = 0$, iff $k$ has no finitely generated module of flat dimension $1$.
- **Regular elements, domains, and reduced rings** (`isUnit_of_mem_nonZeroDivisors_of_isFlatDerivedInvariant`, `domain_flat_derived_invariant_iff_isField`, `isVonNeumannRegularRing_iff_forall_flat`, `reduced_fgAnnihilators_flat_derived_invariant_iff`, `noetherian_reduced_flat_derived_invariant_iff`): every non-zero-divisor of a flat-derived-invariant ring is a unit; an integral domain is flat-derived-invariant iff it is a field; a reduced commutative ring with finitely generated principal annihilators is flat-derived-invariant iff it is von Neumann regular (and iff Artinian when Noetherian).
- **Sharp separating rings and necessity of $k$-linearity** (`exists_noetherian_dimOne_flat_derived_invariant`, `exists_noetherian_no_finite_flatDimOne_not_flat_derived_invariant`, `not_flat_derived_invariant_iff_no_finite_flatDimOne`, `exists_reduced_dimOne_flat_derived_invariant`, `exists_artinian_not_ringFlatDerivedInvariant`, `zmod_ringFlatDerivedInvariant_iff`): over any field $K$, $k_1 = K[y]_{(y)} \ltimes K$ ($\dim = 1$, Noetherian, non-Artinian, flat-derived-invariant), $k_3 = K[y, z]_{(y, z)} \ltimes K$ ($\dim = 2$, Noetherian, $\mathrm{fFD}(k_3) = 0$, no finitely generated module of flat dimension $1$, yet not flat-derived-invariant, refuting sufficiency of the finitely generated $\mathrm{fd} = 1$ condition), $k_2$ ($\dim = 1$, reduced, non-Noetherian, non-von-Neumann-regular, flat-derived-invariant), and $k_4 = K[t]/(t^2)$ (Artinian, flat-derived-invariant, yet failing bare ring-theoretic derived invariance, contrasted with automatic linearity over $\mathbb{Z}/n\mathbb{Z}$ for $n \ne 0$).

## Repository Layout

- `Mathoverflow338772.lean` -- complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement-only challenge module, solution entry point, and `comparator` configuration for all twenty-one exported theorems.
- `formalization.yaml` -- project metadata and alignment between `paper/mathoverflow_338772.tex` and `Mathoverflow338772.lean`.
- `paper/mathoverflow_338772.tex`, `paper/mathoverflow_338772.pdf` -- companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
