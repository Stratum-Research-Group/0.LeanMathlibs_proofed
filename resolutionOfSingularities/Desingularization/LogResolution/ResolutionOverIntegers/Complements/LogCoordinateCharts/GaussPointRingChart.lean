import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
variable {w : LocalSeminorm k K} {T : K'} [IsLocalRing w.R] {ρ : ℝ} {hT : Transcendental K T} {hρ : 0 < ρ}

theorem evalAtT_monomial (n : ℕ) (a : w.R) : evalAtT w T (Polynomial.monomial n a) = algebraMap K K' (a : K) * T ^ n := by
  simp [evalAtT, valuationRingToField]

theorem radiusTorsorChart_le_gaussPointRing [IsIntegrallyClosed w.R] [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤)
    {A : Subalgebra k K} (hA : A ≤ w.R) {m₁ m₂ : K} (h12 : m₁ / m₂ ∈ w.R) (h21 : m₂ / m₁ ∈ w.R) (r : ℕ) :
    radiusTorsorChart A m₁ m₂ r T ≤ gaussPointRing w T hT hρ := by
  apply normalization_le_of_le _ (mem_gaussPointRing_of_isIntegral hTK)
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := hx
    exact (algebraMap_mem_gaussPointRing_iff a).2 (hA ha)
  · rcases hx with rfl | hx
    · exact mul_mem ((algebraMap_mem_gaussPointRing_iff _).2 h21) (pow_mem T_mem_gaussPointRing r)
    · rw [Set.mem_singleton_iff.1 hx, mul_inv, ← map_inv₀, inv_div, ← inv_pow]
      exact mul_mem ((algebraMap_mem_gaussPointRing_iff _).2 h12) (pow_mem T_inv_mem_gaussPointRing r)

theorem exists_isUnitIn_mul_evalAtT_mem {A : Subalgebra k K} {A' : Subalgebra k K'} (hAO : ∀ x ∈ w.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn w.R b ∧ x = a / b)
    (hAA' : ∀ a ∈ A, algebraMap K K' a ∈ A') (hTA' : T ∈ A') (P : (w.R)[X]) :
    ∃ s ∈ A, IsUnitIn w.R s ∧ algebraMap K K' s * evalAtT w T P ∈ A' := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s₁, hs₁, hu₁, h₁⟩ := hp
    obtain ⟨s₂, hs₂, hu₂, h₂⟩ := hq
    refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, isUnitIn_mul hu₁ hu₂, ?_⟩
    have : algebraMap K K' (s₁ * s₂) * evalAtT w T (p + q) =
        algebraMap K K' s₂ * (algebraMap K K' s₁ * evalAtT w T p) + algebraMap K K' s₁ * (algebraMap K K' s₂ * evalAtT w T q) := by
      rw [map_add, map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (hAA' _ hs₂) h₁) (mul_mem (hAA' _ hs₁) h₂)
  | monomial n a =>
    obtain ⟨x, hx, s, hs, hu, he⟩ := hAO (a : K) a.2
    refine ⟨s, hs, hu, ?_⟩
    rw [evalAtT_monomial, he, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hu.2.1]
    exact mul_mem (hAA' _ hx) (pow_mem hTA' n)

theorem exists_eq_div_of_mem_gaussPointRing {A : Subalgebra k K} {A' : Subalgebra k K'} (hAO : ∀ x ∈ w.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn w.R b ∧ x = a / b)
    (hAA' : ∀ a ∈ A, algebraMap K K' a ∈ A') (hTA' : T ∈ A') :
    ∀ x ∈ gaussPointRing w T hT hρ, ∃ a ∈ A', ∃ b ∈ A', IsUnitIn (gaussPointRing w T hT hρ) b ∧ x = a / b := by
  rintro x ⟨P, Q, hQ, rfl⟩
  obtain ⟨sP, hsP, huP, hP⟩ := exists_isUnitIn_mul_evalAtT_mem (w := w) (T := T) hAO hAA' hTA' P
  obtain ⟨sQ, hsQ, huQ, hQ'⟩ := exists_isUnitIn_mul_evalAtT_mem (w := w) (T := T) hAO hAA' hTA' Q
  have hU : ∀ s, IsUnitIn w.R s → IsUnitIn (gaussPointRing w T hT hρ) (algebraMap K K' s) := fun s hs =>
    ⟨(algebraMap_mem_gaussPointRing_iff s).2 hs.1, (_root_.map_ne_zero _).2 hs.2.1, by rw [← map_inv₀]; exact (algebraMap_mem_gaussPointRing_iff _).2 hs.2.2⟩
  have hUQ : IsUnitIn (gaussPointRing w T hT hρ) (evalAtT w T Q) :=
    ⟨evalAtT_mem_gaussPointRing Q, eval_ne_zero_of_gaussNorm_ne_zero hT hQ, ⟨1, Q, hQ, by rw [map_one, one_div]⟩⟩
  refine ⟨algebraMap K K' sQ * (algebraMap K K' sP * evalAtT w T P), mul_mem (hAA' _ hsQ) hP,
    algebraMap K K' sP * (algebraMap K K' sQ * evalAtT w T Q), mul_mem (hAA' _ hsP) hQ',
    isUnitIn_mul (hU sP huP) (isUnitIn_mul (hU sQ huQ) hUQ), ?_⟩
  have h1 : algebraMap K K' sP ≠ 0 := (hU sP huP).2.1
  have h2 : algebraMap K K' sQ ≠ 0 := (hU sQ huQ).2.1
  have h3 : evalAtT w T Q ≠ 0 := hUQ.2.1
  field_simp

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
