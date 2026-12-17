import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryCoverOfAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdicCompletionDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem existsAdicCompletionCharP : ExistsAdicCompletionCharP.{u} p := by
  intro Rb _ _ _ _ π hπ0 hπu
  have hmod : ∀ m : ℕ, (∀ b : AdicCompletion (Ideal.span {π}) Rb, ∃ x : Rb, ∃ y : AdicCompletion (Ideal.span {π}) Rb,
      b - algebraMap Rb _ x = algebraMap Rb _ π ^ m * y) ∧
      ∀ x : Rb, (∃ y : AdicCompletion (Ideal.span {π}) Rb, algebraMap Rb _ x = algebraMap Rb _ π ^ m * y) →
        ∃ z : Rb, x = π ^ m * z :=
    fun m => ⟨fun b => exists_sub_algebraMap_eq_pow_mul_adicCompletion π m b, fun x ⟨y, hy⟩ => exists_eq_pow_mul_of_eq_pow_mul_adicCompletion π m x y hy⟩
  have _hnt : Nontrivial (AdicCompletion (Ideal.span {π}) Rb) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    obtain ⟨z, hz⟩ := (hmod 1).2 1 ⟨0, Subsingleton.elim _ _⟩
    exact hπu (IsUnit.of_mul_eq_one (a := π) z (by rw [← pow_one π, ← hz]))
  have hch : CharP (AdicCompletion (Ideal.span {π}) Rb) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap Rb (AdicCompletion (Ideal.span {π}) Rb)),
      CharP.cast_eq_zero, map_zero]
  have hc : IsAdicComplete (Ideal.span {algebraMap Rb (AdicCompletion (Ideal.span {π}) Rb) π})
      (AdicCompletion (Ideal.span {π}) Rb) := by
    have h1 : IsAdicComplete (Ideal.span {π}) (AdicCompletion (Ideal.span {π}) Rb) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton π)
    rw [← Set.image_singleton, ← Ideal.map_span, IsAdicComplete.map_algebraMap_iff]
    exact h1
  exact ⟨AdicCompletion (Ideal.span {π}) Rb, inferInstance, hch, algebraMap Rb _, hc, isSMulRegular_adicCompletion_algebraMap hπ0, hmod⟩

theorem existsBaseDoubleChartFromZariskiChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsBaseDoubleChartFromZariskiChart Λ hB :=
  existsBaseDoubleChartFromZariskiChart_of_existsAdicCompletionCharP Λ hB existsAdicCompletionCharP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
