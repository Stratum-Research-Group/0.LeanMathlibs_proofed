import Desingularization.SemistableReduction.PolydiscInvariance.TransportDerivation
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.Charts.LogJacobian
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {n : ℕ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem isTrivialOnBase_normValuation (hP : IsIsometricEmbedding η P) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := by
  intro c hc
  have hle : ∀ d : k, ‖algebraMap k Ω d‖ ≤ 1 := fun d => by
    rw [← P.commutes d, hP.2]
    exact η.triv d
  have hprod : ‖algebraMap k Ω c‖ * ‖algebraMap k Ω c⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, norm_one]
  have h1 := hle c
  have h2 := hle c⁻¹
  have hone : ‖algebraMap k Ω c‖ = 1 := by
    nlinarith [norm_nonneg (algebraMap k Ω c), norm_nonneg (algebraMap k Ω c⁻¹)]
  apply NNReal.eq
  rw [NNReal.coe_one]
  exact hone

theorem norm_transportDerivation_mul_le (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q) {r : ℝ} (hF : IsInvariantUnderPolydisc η (fun _ => r) q) (a : Fin n) (z : L) :
    ‖transportDerivation (equivImage P L hL) (coeffDerivation q hq a) z‖ * r ≤ ‖(z : Ω)‖ := by
  have hd := coeffDerivation_mul_le_of_isInvariantUnderPolydisc η hP.1 q hq hF a ((equivImage P L hL).symm z)
  have hz : (z : Ω) = P ((equivImage P L hL).symm z) := by
    rw [← coe_equivImage_apply P L hL, AlgEquiv.apply_symm_apply]
  rw [transportDerivation_apply, coe_equivImage_apply, hP.2, hz, hP.2]
  exact hd

theorem transportDerivation_equivImage_of_translatesCoords (hL : IsImageField P L)
    {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q) {x : Fin n → K} {ε : Fin n → Bool} (hT : TranslatesCoords q x ε X 1)
    (a b : Fin n) : transportDerivation (equivImage P L hL) (coeffDerivation q hq a) (equivImage P L hL (x b)) =
      if a = b then (if ε b then P (x b) else 1) else 0 := by
  rw [transportDerivation_apply, AlgEquiv.symm_apply_apply, coeffDerivation_of_translatesCoords q hq x ε hT, coe_equivImage_apply]
  split_ifs <;> simp

theorem norm_transportDerivation_div_logNormalizer_le (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q) {r : ℝ}
    (hr : 0 < r) (hF : IsInvariantUnderPolydisc η (fun _ => r) q) (C' : MonomialChart (normValuation Ω) L) (a : Fin n) (j : C'.CoordinateIndex) :
    ‖transportDerivation (equivImage P L hL) (coeffDerivation q hq a) (coordInField C' j) / C'.logNormalizer j‖ ≤ 1 / r := by
  have hb := norm_transportDerivation_mul_le hP hL hq hF a (coordInField C' j)
  have hnu : C'.logNormalizer j ≠ 0 := logNormalizer_ne_zero C' j
  have ht : ‖C'.coordinates j‖ ≤ ‖C'.logNormalizer j‖ := by
    rcases j with j | j
    · exact le_rfl
    · have h1 := C'.valuation_le_one (C'.coordinates_mem (Sum.inr j))
      have h2 : (‖C'.coordinates (Sum.inr j)‖₊ : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa [MonomialChart.logNormalizer] using h2
  have he : ((coordInField C' j : L) : Ω) = C'.coordinates j := rfl
  rw [he] at hb
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 hnu) hr]
  linarith

end Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
