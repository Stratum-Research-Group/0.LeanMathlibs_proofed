import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeBoundaryRadical
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem mem_normalization {A : Subalgebra k K'} {x : K'} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

noncomputable def laurentEval {μ : K'} (hμ : μ ≠ 0) : K[T;T⁻¹] →+* K' :=
  LaurentPolynomial.eval₂ (algebraMap K K') (Units.mk0 μ hμ)

noncomputable def laurentEvalOne : K[T;T⁻¹] →+* K := LaurentPolynomial.eval₂ (RingHom.id K) 1

theorem laurentEval_injective {μ : K'} (hμ : μ ≠ 0) (htr : Transcendental K μ) : Function.Injective (laurentEval (K := K) hμ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : laurentEval (K := K) hμ (Polynomial.toLaurent f') = 0 := by rw [hf', map_mul, hf, zero_mul]
  rw [laurentEval, LaurentPolynomial.eval₂_toLaurent] at h1
  have h2 : f' = 0 := by
    by_contra hne
    exact htr ⟨f', hne, by rw [Polynomial.aeval_def]; exact h1⟩
  rw [h2, map_zero] at hf'
  have hu := LaurentPolynomial.isUnit_T (R := K) (n : ℤ)
  exact (hu.mul_left_eq_zero).1 hf'.symm

theorem laurentEval_C {μ : K'} (hμ : μ ≠ 0) (a : K) : laurentEval (K := K) hμ (LaurentPolynomial.C a) = algebraMap K K' a := by
  rw [laurentEval, LaurentPolynomial.eval₂_C]

theorem laurentEval_T {μ : K'} (hμ : μ ≠ 0) (n : ℤ) : laurentEval (K := K) hμ (T n) = μ ^ n := by
  rw [laurentEval, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem laurentEvalOne_C (a : K) : laurentEvalOne (LaurentPolynomial.C a) = a := by
  rw [laurentEvalOne, LaurentPolynomial.eval₂_C, RingHom.id_apply]

theorem laurentEvalOne_T (n : ℤ) : laurentEvalOne (K := K) (T n) = 1 := by
  rw [laurentEvalOne, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

end
section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

noncomputable def laurentLiftSubalgebra (A : Subalgebra k K) {μ : K'} (hμ : μ ≠ 0) : Subalgebra k K' where
  carrier := {x | ∃ y, laurentEval (K := K) hμ y = x ∧ laurentEvalOne y ∈ A}
  mul_mem' := by
    rintro _ _ ⟨y₁, rfl, h₁⟩ ⟨y₂, rfl, h₂⟩
    exact ⟨y₁ * y₂, map_mul _ _ _, by rw [map_mul]; exact A.mul_mem h₁ h₂⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl, h₁⟩ ⟨y₂, rfl, h₂⟩
    exact ⟨y₁ + y₂, map_add _ _ _, by rw [map_add]; exact A.add_mem h₁ h₂⟩
  algebraMap_mem' r := ⟨LaurentPolynomial.C (algebraMap k K r), by
    rw [laurentEval_C, ← IsScalarTower.algebraMap_apply], by rw [laurentEvalOne_C]; exact A.algebraMap_mem r⟩

theorem adjoin_le_laurentLiftSubalgebra (A : Subalgebra k K) {S : Set K} (hS : S ⊆ A) {μ : K'} (hμ : μ ≠ 0) :
    Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
      {x | ∃ s : Fin 1 → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}) ≤ laurentLiftSubalgebra A hμ := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · have : adjoinElement A μ ≤ laurentLiftSubalgebra A hμ := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · rintro x hx
        obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
        exact ⟨LaurentPolynomial.C a, by rw [laurentEval_C, IsScalarTower.coe_toAlgHom'], by rw [laurentEvalOne_C]; exact ha⟩
      · rintro x rfl
        exact ⟨T 1, by rw [laurentEval_T, zpow_one], by rw [laurentEvalOne_T]; exact A.one_mem⟩
    exact this
  · rintro x ⟨s, hs, rfl⟩
    refine ⟨LaurentPolynomial.C (∏ i, s i) * T (-1), ?_, ?_⟩
    · rw [map_mul, laurentEval_C, laurentEval_T, zpow_neg_one, div_eq_mul_inv]
    · rw [map_mul, laurentEvalOne_C, laurentEvalOne_T, mul_one]
      exact Subalgebra.prod_mem _ fun i _ => hS (hs i)

theorem mem_of_mul_zpow_mem_toricExtensionChart {A : Subalgebra k K} {S : Set K} {μ : K'} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hS : S ⊆ A)
    (htr : Transcendental K μ) {c : K} {z : ℤ} (h : algebraMap K K' c * μ ^ z ∈ toricExtensionChart A S 1 μ) : c ∈ A := by
  have hμ : μ ≠ 0 := fun h0 => htr (h0 ▸ isAlgebraic_zero)
  set ι := laurentEval (K := K) hμ with hι
  have hinj := laurentEval_injective hμ htr
  set D := Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
      {x | ∃ s : Fin 1 → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}) with hDdef
  have hD := adjoin_le_laurentLiftSubalgebra A hS hμ
  have hint : IsIntegral D (algebraMap K K' c * μ ^ z) := mem_normalization.1 h
  obtain ⟨P, hPm, hP⟩ := hint
  let e : K[T;T⁻¹] ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b hab => hinj (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  have he : ∀ y, ((e y : ι.range) : K') = ι y := fun y => rfl
  let ψ : ι.range →+* K := laurentEvalOne.comp e.symm.toRingHom
  have hψ : ∀ y, ψ (e y) = laurentEvalOne y := fun y => by simp [ψ]
  have hDr : ∀ d : D, (d : K') ∈ ι.range := fun d => by
    obtain ⟨y, hy, -⟩ := hD d.2; exact ⟨y, hy⟩
  let incl : D →+* ι.range := (D.val.toRingHom).codRestrict ι.range hDr
  have hχ : ∀ d : D, ψ (incl d) ∈ A := fun d => by
    obtain ⟨y, hy, hyA⟩ := hD d.2
    have : incl d = e y := Subtype.ext (by rw [he]; exact hy.symm)
    rw [this, hψ]; exact hyA
  let χ : D →+* A := (ψ.comp incl).codRestrict A hχ
  set y₀ : K[T;T⁻¹] := LaurentPolynomial.C c * T z with hy₀
  have hf : ι y₀ = algebraMap K K' c * μ ^ z := by rw [hy₀, map_mul, hι, laurentEval_C, laurentEval_T]
  have hc : laurentEvalOne y₀ = c := by rw [hy₀, map_mul, laurentEvalOne_C, laurentEvalOne_T, mul_one]
  have hzero : P.eval₂ incl (e y₀) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    have := Polynomial.hom_eval₂ P incl (ι.range.subtype) (e y₀)
    simp only [Subring.coe_subtype] at this
    rw [this, he, hf]
    have hcomp2 : ι.range.subtype.comp incl = algebraMap D K' := by ext d; rfl
    rw [hcomp2]; exact hP
  refine hA.2.2 c ⟨P.map χ, hPm.map χ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap A K).comp χ = ψ.comp incl := by ext d; rfl
  rw [hcomp, ← hc, ← hψ, ← Polynomial.hom_eval₂, hzero, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
