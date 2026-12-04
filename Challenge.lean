module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Challenge: When Is Being Flat a Derived Invariant? (MathOverflow 338772)

Statement-only challenge module mirroring every public definition and exported theorem in
`Mathoverflow338772.lean`.
-/

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow338772

open CategoryTheory Limits Pretriangulated
open scoped ModuleCat.Algebra

universe u

/-! ### Public definitions -/

/-- Two `k`-algebras `A` and `B` are derived equivalent over `k` if their unbounded derived
categories of modules possess a `k`-linear triangulated equivalence. -/
def DerivedEquivalent (k : Type u) [CommRing k]
    (A : Type u) [Ring A] [Algebra k A]
    (B : Type u) [Ring B] [Algebra k B] : Prop :=
  ∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)],
    ∃ (E : DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B))
      (_ : E.functor.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.functor.Linear k

/-- Flatness over `k` is a derived invariant if for every pair of `k`-algebras `A` and `B`
derived equivalent over `k`, flatness of `A` over `k` implies flatness of `B` over `k`. -/
def IsFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A → DerivedEquivalent k A B → Module.Flat k B

/-- The full object property of bounded-cohomology complexes in `DerivedCategory (ModuleCat A)`. -/
def IsBoundedCohomology {A : Type u} [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  fun X ↦ ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)

/-- Two `k`-algebras `A` and `B` are bounded-derived equivalent over `k` if their bounded
derived categories `D^b(Mod-A)` and `D^b(Mod-B)` possess a `k`-linear triangulated equivalence. -/
def BoundedDerivedEquivalent (k : Type u) [CommRing k]
    (A : Type u) [Ring A] [Algebra k A]
    (B : Type u) [Ring B] [Algebra k B] : Prop :=
  ∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)]
    [(@IsBoundedCohomology A _ _).IsTriangulated]
    [(@IsBoundedCohomology B _ _).IsTriangulated],
    ∃ (E : (@IsBoundedCohomology A _ _).FullSubcategory ≌
          (@IsBoundedCohomology B _ _).FullSubcategory)
      (_ : E.functor.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.functor.Linear k

/-- Flatness over `k` is a bounded-derived invariant if `BoundedDerivedEquivalent k A B`
preserves `Module.Flat k` for all `k`-algebras `A` and `B`. -/
def IsBoundedFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A → BoundedDerivedEquivalent k A B → Module.Flat k B

/-- A cochain complex `T` of `A`-modules is a Rickard tilting complex supported in `[a, b]` if
`T` vanishes outside `[a, b]`, each `T.X n` is a finitely generated projective `A`-module, `T`
is self-orthogonal in all nonzero shifts in `D(Mod-A)`, and every thick triangulated subcategory
containing `T` also contains `A[0]`. -/
def IsTiltingComplex (A : Type u) [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) : Prop :=
  a ≤ b ∧
    (∀ n : ℤ, n < a ∨ b < n → IsZero (T.X n)) ∧
    (∀ n : ℤ, Module.Finite A (T.X n) ∧ Module.Projective A (T.X n)) ∧
    (∀ n : ℤ, n ≠ 0 →
      ∀ f : DerivedCategory.Q.obj T ⟶ (DerivedCategory.Q.obj T)⟦n⟧, f = 0) ∧
    (∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} A))),
      P.IsTriangulated →
      (∀ X Y : DerivedCategory (ModuleCat.{u} A),
        ∀ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → P Y → P X) →
      P (DerivedCategory.Q.obj T) →
      P ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)))

/-- Flatness over `k` is invariant under Rickard tilting complexes if for every `k`-flat
algebra `A`, every tilting complex `T` over `A`, and every `k`-algebra `B` whose opposite ring
is `k`-algebra isomorphic to `End_{D(Mod-A)}(T)`, `B` is `k`-flat. -/
def IsTiltingComplexDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ),
    Module.Flat k A → IsTiltingComplex A T a b →
    Nonempty (B ≃ₗ[k] End (DerivedCategory.Q.obj T)) → Module.Flat k B

/-- A left `A`-module `T` is a classical `1`-tilting module if `T` has a `2`-term finitely
generated projective resolution `0 -> P_1 -> P_0 -> T -> 0`, satisfies `Ext_A^n(T, T) = 0` for
all `n ≠ 0` in `D(Mod-A)`, and `A` has a `2`-term coresolution `0 -> A -> T_0 -> T_1 -> 0`
with `T_0, T_1` direct summands of finite direct sums of copies of `T`. -/
def IsOneTiltingModule (A : Type u) [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : Type u) [AddCommGroup T] [Module A T] : Prop :=
  (∃ (P₁ : Type u) (_ : AddCommGroup P₁) (_ : Module A P₁)
      (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀)
      (ι : P₁ →ₗ[A] P₀) (π : P₀ →ₗ[A] T),
      Module.Finite A P₁ ∧ Module.Projective A P₁ ∧
      Module.Finite A P₀ ∧ Module.Projective A P₀ ∧
      Function.Injective ι ∧ Function.Surjective π ∧
      LinearMap.range ι = LinearMap.ker π) ∧
  (∀ n : ℤ, n ≠ 0 →
    ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A T) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A T))⟦n⟧,
      f = 0) ∧
  (∃ (m₀ m₁ : ℕ) (T₀ : Type u) (_ : AddCommGroup T₀) (_ : Module A T₀)
      (T₁ : Type u) (_ : AddCommGroup T₁) (_ : Module A T₁)
      (i₀ : T₀ →ₗ[A] (Fin m₀ → T)) (r₀ : (Fin m₀ → T) →ₗ[A] T₀)
      (i₁ : T₁ →ₗ[A] (Fin m₁ → T)) (r₁ : (Fin m₁ → T) →ₗ[A] T₁)
      (α : A →ₗ[A] T₀) (β : T₀ →ₗ[A] T₁),
      r₀.comp i₀ = LinearMap.id ∧ r₁.comp i₁ = LinearMap.id ∧
      Function.Injective α ∧ Function.Surjective β ∧
      LinearMap.range α = LinearMap.ker β)

/-- Flatness over `k` is invariant under classical `1`-tilting modules if whenever `A` is a
`k`-flat algebra, `T` is a `1`-tilting `A`-module, and `B` is a `k`-algebra whose underlying
`k`-module is isomorphic to `End_A(T)`, `B` is `k`-flat. -/
def IsOneTiltingDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : Type u) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T],
    Module.Flat k A → IsOneTiltingModule A T →
    Nonempty (B ≃ₗ[k] (T →ₗ[A] T)) → Module.Flat k B

/-- Flatness over `k` is a derived invariant among module-finite `k`-algebras if
`DerivedEquivalent k A B` preserves `Module.Flat k` for all `A, B` finite as `k`-modules. -/
def IsModuleFiniteFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]
    (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B],
    Module.Flat k A → DerivedEquivalent k A B → Module.Flat k B

/-- Flatness over `k` is a bare (not necessarily `k`-linear) ring derived invariant if every
triangulated equivalence `D(Mod-A) ≌ D(Mod-B)` preserves `Module.Flat k`. -/
def IsRingFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A →
    (∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
      [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)],
      ∃ (E : DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B))
        (_ : E.functor.CommShift ℤ),
        E.functor.IsTriangulated) →
    Module.Flat k B

/-- A `k`-module `M` has flat dimension at most `d` (defined inductively by short exact
sequences with flat middle term). -/
def HasFlatDimLE (k : Type u) [CommRing k] :
    ℕ → ∀ (M : Type u) [AddCommGroup M] [Module k M], Prop
  | 0, M, _, _ => Module.Flat k M
  | d + 1, M, _, _ =>
      ∃ (F₁ : Type u) (_ : AddCommGroup F₁) (_ : Module k F₁)
        (F₀ : Type u) (_ : AddCommGroup F₀) (_ : Module k F₀)
        (ι : F₁ →ₗ[k] F₀) (π : F₀ →ₗ[k] M),
        HasFlatDimLE k d F₁ ∧ Module.Flat k F₀ ∧
          Function.Injective ι ∧ Function.Surjective π ∧
            LinearMap.range ι = LinearMap.ker π

/-- A `k`-module `M` has finite flat dimension if `HasFlatDimLE k d M` holds for some `d : ℕ`. -/
def HasFiniteFlatDim (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] :
    Prop :=
  ∃ d : ℕ, HasFlatDimLE k d M

/-- A `k`-module `M` has flat dimension equal to `1` if `M` is not `k`-flat and fits into a
short exact sequence `0 -> F_1 -> F_0 -> M -> 0` with `F_1` and `F_0` flat over `k`. -/
def HasFlatDimOne (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] : Prop :=
  ¬ Module.Flat k M ∧
    ∃ (F₁ : Type u) (_ : AddCommGroup F₁) (_ : Module k F₁)
      (F₀ : Type u) (_ : AddCommGroup F₀) (_ : Module k F₀)
      (ι : F₁ →ₗ[k] F₀) (π : F₀ →ₗ[k] M),
      Module.Flat k F₁ ∧ Module.Flat k F₀ ∧
        Function.Injective ι ∧ Function.Surjective π ∧
          LinearMap.range ι = LinearMap.ker π

/-- A commutative ring `k` has big finitistic flat dimension zero (`FFD(k) = 0`) if every
`k`-module of finite flat dimension is flat. -/
def HasFinitisticFlatDimZero (k : Type u) [CommRing k] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M], HasFiniteFlatDim k M → Module.Flat k M

/-- A commutative ring `k` has little finitistic flat dimension zero (`fFD(k) = 0`) if every
finitely generated `k`-module of finite flat dimension is flat. -/
def HasLittleFinitisticFlatDimZero (k : Type u) [CommRing k] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M],
    HasFiniteFlatDim k M → Module.Flat k M

/-- A `k`-module `M` has projective dimension equal to `1` if `M` is not projective and fits
into a short exact sequence `0 -> P_1 -> P_0 -> M -> 0` with `P_1` and `P_0` projective. -/
def HasProjDimOne (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] : Prop :=
  ¬ Module.Projective k M ∧
    ∃ (P₁ : Type u) (_ : AddCommGroup P₁) (_ : Module k P₁)
      (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module k P₀)
      (ι : P₁ →ₗ[k] P₀) (π : P₀ →ₗ[k] M),
      Module.Projective k P₁ ∧ Module.Projective k P₀ ∧
        Function.Injective ι ∧ Function.Surjective π ∧
          LinearMap.range ι = LinearMap.ker π

/-- A commutative ring `k` is von Neumann regular if every `r : k` satisfies `r = s * r ^ 2`
for some `s : k`. -/
def IsVonNeumannRegularRing (k : Type u) [CommRing k] : Prop :=
  ∀ r : k, ∃ s : k, r = s * r ^ 2

/-- A commutative ring `k` has finitely generated principal annihilators if `Ann_k(r)` is
finitely generated for every `r : k` (in particular, this holds for every coherent or
Noetherian commutative ring). -/
def HasFGPrincipalAnnihilators (k : Type u) [CommRing k] : Prop :=
  ∀ r : k, (Ideal.span ({r} : Set k)).annihilator.FG

open DerivedCategory (Q)
open Function (Injective)

theorem tiltingComplex_hasFlatDimLE {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    (hA : Module.Flat k A) (hT : IsTiltingComplex A T a b)
    (hB : Nonempty (B ≃ₗ[k] End (Q.obj T))) :
    HasFlatDimLE k (b - a).toNat B := by
  sorry

theorem derivedEquivalent_exists_tiltingComplex {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)]
    (hAB : DerivedEquivalent k A B) :
    ∃ (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ),
      IsTiltingComplex A T a b ∧ Nonempty (B ≃ₗ[k] End (Q.obj T)) := by
  sorry

theorem derivedEquivalent_hasFiniteFlatDim {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    (hA : Module.Flat k A) (hAB : DerivedEquivalent k A B) :
    HasFiniteFlatDim k B := by
  sorry

theorem exists_derivedEquivalent_not_flat_of_hasFlatDimOne {k : Type u} [CommRing k]
    {M : Type u} [AddCommGroup M] [Module k M] (hM : HasFlatDimOne k M) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A)
      (B : Type u) (_ : Ring B) (_ : Algebra k B),
      Module.Flat k A ∧ ¬ Module.Flat k B ∧
      DerivedEquivalent k A B ∧ BoundedDerivedEquivalent k A B := by
  sorry

theorem flat_derived_invariant_tfae (k : Type u) [CommRing k] :
    List.TFAE
      [IsFlatDerivedInvariant k,
       IsBoundedFlatDerivedInvariant k,
       IsTiltingComplexDerivedInvariant k,
       IsOneTiltingDerivedInvariant k,
       HasFinitisticFlatDimZero k,
       ∀ (M : Type u) [AddCommGroup M] [Module k M], ¬ HasFlatDimOne k M,
       ∀ (F₁ : Type u) [AddCommGroup F₁] [Module k F₁]
         (F₀ : Type u) [AddCommGroup F₀] [Module k F₀]
         [Module.Flat k F₁] [Module.Flat k F₀] (ι : F₁ →ₗ[k] F₀),
         Injective ι → Module.Flat k (F₀ ⧸ LinearMap.range ι)] := by
  sorry

theorem mathoverflow_338772 (k : Type u) [CommRing k] :
    IsFlatDerivedInvariant k ↔ HasFinitisticFlatDimZero k := by
  sorry

theorem noetherian_flat_derived_invariant_iff (k : Type u) [CommRing k] [IsNoetherianRing k] :
    IsFlatDerivedInvariant k ↔ ∀ p : Ideal k, p.IsPrime → p ∈ associatedPrimes k k := by
  sorry

theorem isFlatDerivedInvariant_of_isArtinianRing (k : Type u) [CommRing k] [IsArtinianRing k] :
    IsFlatDerivedInvariant k := by
  sorry

theorem zmod_flat_derived_invariant_iff (n : ℕ) : IsFlatDerivedInvariant (ZMod n) ↔ n ≠ 0 := by
  sorry

theorem noetherian_moduleFinite_flat_derived_invariant_iff (k : Type u) [CommRing k]
    [IsNoetherianRing k] :
    List.TFAE
      [IsModuleFiniteFlatDerivedInvariant k,
       ∀ m : Ideal k, m.IsMaximal → m ∈ associatedPrimes k k,
       HasLittleFinitisticFlatDimZero k,
       ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M], ¬ HasFlatDimOne k M] := by
  sorry

theorem isUnit_of_mem_nonZeroDivisors_of_isFlatDerivedInvariant {k : Type u} [CommRing k]
    (hk : IsFlatDerivedInvariant k) {r : k} (hr : r ∈ nonZeroDivisors k) : IsUnit r := by
  sorry

theorem domain_flat_derived_invariant_iff_isField (k : Type u) [CommRing k] [IsDomain k] :
    IsFlatDerivedInvariant k ↔ IsField k := by
  sorry

theorem isVonNeumannRegularRing_iff_forall_flat (k : Type u) [CommRing k] :
    IsVonNeumannRegularRing k ↔ ∀ (M : Type u) [AddCommGroup M] [Module k M], Module.Flat k M := by
  sorry

theorem reduced_fgAnnihilators_flat_derived_invariant_iff (k : Type u) [CommRing k] [IsReduced k]
    (hfg : HasFGPrincipalAnnihilators k) :
    IsFlatDerivedInvariant k ↔ IsVonNeumannRegularRing k := by
  sorry

theorem noetherian_reduced_flat_derived_invariant_iff (k : Type u) [CommRing k]
    [IsNoetherianRing k] [IsReduced k] :
    IsFlatDerivedInvariant k ↔ IsVonNeumannRegularRing k := by
  sorry

theorem exists_noetherian_dimOne_flat_derived_invariant (K : Type u) [Field K] :
    ∃ (k₁ : Type u) (_ : CommRing k₁),
      IsNoetherianRing k₁ ∧ IsLocalRing k₁ ∧ ringKrullDim k₁ = 1 ∧
      ¬ IsArtinianRing k₁ ∧ ¬ IsReduced k₁ ∧ ¬ IsVonNeumannRegularRing k₁ ∧
      (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k₁ M), HasProjDimOne k₁ M) ∧
      IsFlatDerivedInvariant k₁ := by
  sorry

theorem exists_noetherian_no_finite_flatDimOne_not_flat_derived_invariant (K : Type u) [Field K] :
    ∃ (k₃ : Type u) (_ : CommRing k₃),
      IsNoetherianRing k₃ ∧ IsLocalRing k₃ ∧ ringKrullDim k₃ = 2 ∧
      IsModuleFiniteFlatDerivedInvariant k₃ ∧ HasLittleFinitisticFlatDimZero k₃ ∧
      (∀ (M : Type u) [AddCommGroup M] [Module k₃ M] [Module.Finite k₃ M], ¬ HasFlatDimOne k₃ M) ∧
      ¬ IsFlatDerivedInvariant k₃ := by
  sorry

theorem not_flat_derived_invariant_iff_no_finite_flatDimOne :
    ¬ (∀ (k : Type u) [CommRing k], IsFlatDerivedInvariant k ↔
        ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M], ¬ HasFlatDimOne k M) := by
  sorry

theorem exists_reduced_dimOne_flat_derived_invariant (K : Type u) [Field K] :
    ∃ (k₂ : Type u) (_ : CommRing k₂),
      IsReduced k₂ ∧ IsLocalRing k₂ ∧ ringKrullDim k₂ = 1 ∧
      ¬ IsNoetherianRing k₂ ∧ ¬ IsVonNeumannRegularRing k₂ ∧
      (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k₂ M), HasProjDimOne k₂ M) ∧
      IsFlatDerivedInvariant k₂ := by
  sorry

theorem exists_artinian_not_ringFlatDerivedInvariant (K : Type u) [Field K] :
    ∃ (k₄ : Type u) (_ : CommRing k₄),
      IsArtinianRing k₄ ∧ IsFlatDerivedInvariant k₄ ∧ ¬ IsRingFlatDerivedInvariant k₄ := by
  sorry

theorem zmod_ringFlatDerivedInvariant_iff (n : ℕ) :
    IsRingFlatDerivedInvariant (ZMod n) ↔ n ≠ 0 := by
  sorry

end Mathoverflow338772

end
