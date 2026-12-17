import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.CoefficientDescent
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

variable {w : Valuation Ω ℝ≥0}

theorem aeval_mem_adjoin (l : IntermediateField k Ω) (R : Subalgebra (valuationRing k w) Ω) (T : Ω) (Q : l[X])
    (hQ : ∀ n, ((Q.coeff n : l) : Ω) ∈ R) : aeval T Q ∈ R ⊔ Algebra.adjoin (valuationRing k w) {T} := by
  have hT : T ∈ R ⊔ Algebra.adjoin (valuationRing k w) {T} :=
    Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton T))
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subalgebra.mul_mem _ (Algebra.mem_sup_left (hQ i)) (Subalgebra.pow_mem _ hT i)

theorem normal_adjoin (l : IntermediateField k Ω) (R : Subalgebra (valuationRing k w) Ω) (hRl : ∀ f ∈ R, f ∈ l)
    (hN : ∀ f ∈ l, IsIntegral R f → f ∈ R) (T : Ω) (hT : Transcendental l T)
    (g : Ω) (hg : g ∈ l ⊔ k⟮T⟯) (hi : IsIntegral (R ⊔ Algebra.adjoin (valuationRing k w) {T} : Subalgebra (valuationRing k w) Ω) g) :
    g ∈ R ⊔ Algebra.adjoin (valuationRing k w) {T} := by
  classical
  set A := R ⊔ Algebra.adjoin (valuationRing k w) {T} with hA
  letI iRl : Algebra R l := (RingHom.mk' ⟨⟨fun x : R => (⟨x, hRl x x.2⟩ : l), rfl⟩, fun _ _ => rfl⟩
    (fun _ _ => rfl)).toAlgebra
  haveI tRl : IsScalarTower R l Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hinjT : Function.Injective (Polynomial.aeval T : l[X] →ₐ[l] Ω) :=
    transcendental_iff_injective.mp hT
  let ι : RatFunc l →ₐ[l] Ω := RatFunc.liftAlgHom (aeval T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinjT)
  have hι : Function.Injective ι := RatFunc.liftAlgHom_injective _ hinjT
  have hιP : ∀ Q : l[X], ι (algebraMap l[X] (RatFunc l) Q) = aeval T Q := by
    intro Q
    have := RatFunc.liftAlgHom_apply_div (φ := (aeval T : l[X] →ₐ[l] Ω))
      (hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinjT) Q 1
    simpa only [map_one, div_one] using this
  obtain ⟨r, rfl⟩ : ∃ r, ι r = g := by
    have : l ⊔ k⟮T⟯ ≤ (ι.fieldRange).restrictScalars k := by
      refine sup_le ?_ ?_
      · intro x hx
        exact ⟨algebraMap l (RatFunc l) ⟨x, hx⟩, ι.commutes _⟩
      · rw [adjoin_simple_le_iff]
        refine ⟨algebraMap l[X] (RatFunc l) X, ?_⟩
        show ι (algebraMap l[X] (RatFunc l) X) = T
        rw [hιP]; simp
    exact this hg
  have hmem : ∀ P : R[X], aeval T P ∈ A := by
    intro P
    rw [aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    refine Subalgebra.mul_mem _ (Algebra.mem_sup_left (P.coeff i).2) (Subalgebra.pow_mem _ ?_ _)
    exact Algebra.mem_sup_right (Algebra.subset_adjoin rfl)
  letI : Algebra R[X] l[X] := Polynomial.algebra R l
  haveI tRlX : IsScalarTower R[X] l[X] (RatFunc l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra R[X] Ω := (aeval T : R[X] →ₐ[R] Ω).toRingHom.toAlgebra
  letI : Algebra (RatFunc l) Ω := ι.toRingHom.toAlgebra
  letI : Algebra R[X] A := ((aeval T : R[X] →ₐ[R] Ω).toRingHom.codRestrict A hmem).toAlgebra
  haveI : IsScalarTower R[X] A Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower R[X] (RatFunc l) Ω := by
    refine IsScalarTower.of_algebraMap_eq (fun P => ?_)
    change aeval T P = ι (algebraMap R[X] (RatFunc l) P)
    rw [IsScalarTower.algebraMap_apply R[X] l[X] (RatFunc l), hιP]
    change _ = aeval T (P.map (algebraMap R l))
    rw [aeval_map_algebraMap]
  have hsurj : Function.Surjective (algebraMap R[X] A) := by
    rintro ⟨a, ha⟩
    have hle : A ≤ ((aeval T : R[X] →ₐ[R] Ω).range).restrictScalars (valuationRing k w) := by
      refine sup_le ?_ ?_
      · intro x hx
        exact ⟨C ⟨x, hx⟩, by simp⟩
      · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨X, by simp⟩
    obtain ⟨P, hP⟩ := hle ha
    exact ⟨P, Subtype.ext hP⟩
  haveI : Algebra.IsIntegral R[X] A := Algebra.isIntegral_of_surjective hsurj
  have h1 : IsIntegral R[X] (ι r) := isIntegral_trans _ hi
  have h2 : IsIntegral R[X] r := IsIntegral.tower_bot hι h1
  have h3 : IsIntegral l[X] r := h2.tower_top
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  have h4 : IsIntegral R[X] P :=
    IsIntegral.tower_bot (IsFractionRing.injective l[X] (RatFunc l)) h2
  have hc : ∀ n, ((P.coeff n : l) : Ω) ∈ R := by
    intro n
    refine hN _ (P.coeff n).2 ?_
    have h5 := (h4.coeff n).algebraMap (B := Ω)
    rwa [IntermediateField.algebraMap_apply] at h5
  rw [hιP]
  exact aeval_mem_adjoin l R T P hc

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.CoefficientDescent
