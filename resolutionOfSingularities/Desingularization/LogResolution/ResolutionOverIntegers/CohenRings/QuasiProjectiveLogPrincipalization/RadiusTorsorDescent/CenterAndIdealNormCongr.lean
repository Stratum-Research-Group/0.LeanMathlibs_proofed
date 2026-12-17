import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenterAndIdealNormOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.CubeTowerMonomiality.UntiltTubeRestriction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem idealNorm_congr {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : ∀ R ∈ W, J R = J' R) (P : UntiltPoint V Λ K t) :
    untiltIdealNorm W J P = untiltIdealNorm W J' P := by
  unfold untiltIdealNorm
  congr 1
  ext r
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

theorem center_congr {P P' : UntiltPoint V Λ K t} (hR : P.R = P'.R) (hv : ∀ f, P.seminorm f = P'.seminorm f) {R : Subalgebra Λ K}
    (hc : IsCenter P R) : IsCenter P' R := by
  refine ⟨hR ▸ hc.1, fun f hf => ?_⟩
  rw [← hv f]
  exact hc.2 f hf

theorem idealNorm_congr_point {P P' : UntiltPoint V Λ K t} (hR : P.R = P'.R) (hv : ∀ f, P.seminorm f = P'.seminorm f) (W : PointSpace Λ K)
    (J : IdealSheaf Λ K) : untiltIdealNorm W J P = untiltIdealNorm W J P' := by
  unfold untiltIdealNorm
  congr 1
  ext r
  constructor
  · rintro ⟨R, hR', hc, f, hf, rfl⟩
    exact ⟨R, hR', center_congr hR hv hc, f, hf, hv f⟩
  · rintro ⟨R, hR', hc, f, hf, rfl⟩
    exact ⟨R, hR', center_congr hR.symm (fun g => (hv g).symm) hc, f, hf, (hv f).symm⟩

theorem center_iff_of_over {P : UntiltPoint V Λ K t} {w : LocalSeminorm Λ K} (ho : P.LiesOver w) {R : Subalgebra Λ K} :
    IsCenter P R ↔ w.IsCentredAt R := by
  unfold IsCenter LocalSeminorm.IsCentredAt
  rw [ho.1]
  simp only [ho.2]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.CubeTowerMonomiality.UntiltTubeRestriction
