import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem untiltFieldNorm_cast {ξ ξ' : WittVector p O} (h : ξ = ξ') (z : UntiltField Vp ξ') :
    untiltFieldNorm Vp ξ (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp ξ' z := by
  subst h
  rfl

theorem seminorm_eq_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P) (f : K) :
    P.seminorm f = P'.seminorm (ι f) := by
  obtain ⟨hξ, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have hf' : ι f ∈ P'.R := by
      rw [hR] at hf
      exact hf
    rw [dif_pos hf, dif_pos hf', hη f hf hf', untiltFieldNorm_cast hξ]
  · have hf' : ι f ∉ P'.R := fun h' => hf (by rw [hR]; exact h')
    rw [dif_neg hf, dif_neg hf']

theorem isCenter_of_dominates {P : UntiltPoint Vp Λ K t} {R₀ R₁ : Subalgebra Λ K} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀) (hd : Dominates R₀ R₁) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ := by
  refine ⟨hd.1.trans h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, fun hlt hu => ?_, fun hnu => ?_⟩⟩
  · exact (h.2 f (hd.1 hf)).2.1 hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · exact (h.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem isCenter_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P)
    {R' : Subalgebra Λ K'} {R₀ : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R') (h1 : ∀ x ∈ R₀, ι x ∈ R')
    (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  have hR := h.2.1
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hR]
    exact hc.1 (h1 f hf)
  · rw [seminorm_eq_of_isRestriction h]
    refine ⟨(hc.2 _ (h1 f hf)).1, fun hlt hu => ?_, fun hnu => ?_⟩
    · refine (hc.2 _ (h1 f hf)).2.1 hlt ⟨h1 f hf, ?_, ?_⟩
      · exact (map_ne_zero ι).2 hu.2.1
      · rw [← map_inv₀]
        exact h1 _ hu.2.2
    · exact (hc.2 _ (h1 f hf)).2.2 (h2 f ⟨hf, hnu⟩).2
end

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
