import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PowMemSpanOfNormPowLe
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SupNextLevelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

namespace BoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryGenerator.generator_mem_boundaryMonoid_of_pull_eq_spanIn (hCy : UntiltFieldIsValued Vp) {V : PointSpace Λ K} (hVX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X) (hopen : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ V)
    {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal V J) (hcos : IsCosupportedIn V J (frameBoundaryIdeal F))
    {x R0 : Subalgebra Λ K} (hR0 : R0 ∈ V) (hd : Dominates x R0) {P : UntiltPoint Vp Λ K tb} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x) {h : K}
    (hh : pullback V J x = spanIn x {h}) : h ∈ boundaryMonoid (frameBoundaryIdeal F) x := by
  have hsub : ∀ R ∈ V, J R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover V J hJ hopen
  have hg' : spanIn x {f | ∃ R'' ∈ V, Dominates x R'' ∧ f ∈ J R''} = spanIn x {h} := hh
  have hgR : h ∈ x := SeparatedCenters.mem_of_pullback_eq_spanIn_singleton hsub hh
  have hg0 : h ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hR0A, hAV⟩ := hopen R0 hR0
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAV
    have hfJ : f ∈ J R0 := by rw [hJS R0 hR0A]; exact Submodule.subset_span hfS
    have h1 : f ∈ spanIn x {(0 : K)} := by rw [← hg']; exact Submodule.subset_span ⟨R0, hR0, hd, hfJ⟩
    obtain ⟨r, hr⟩ := SeparatedCenters.mem_spanIn_singleton.1 h1
    rw [mul_zero] at hr
    exact hf0 hr.symm
  refine ⟨hgR, hg0, ?_⟩
  show spanIn x {f | ∃ Rx ∈ F.X, Dominates x Rx ∧ f ∈ F.π Rx} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn x {h}
  apply SeparatedCenters.spanIn_subset_radicalIn hgR
  rintro f ⟨Rx, hRx, hdx, hf⟩
  obtain ⟨Rx0, hRx0, hd0⟩ := hVX R0 hR0
  have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P Rx := UntiltFieldNorm.isCenter_of_dominates hc hdx
  have c2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P Rx0 := UntiltFieldNorm.isCenter_of_dominates (UntiltFieldNorm.isCenter_of_dominates hc hd) hd0
  obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) P hRx hRx0 c1 c2
  have hfpull : f ∈ pullback F.X F.π R0 := Submodule.subset_span ⟨Rx, hRx, hd0, hf⟩
  obtain ⟨hfR0, n, hn⟩ := hcos R0 hR0 hfpull
  refine ⟨hd.1 hfR0, n, ?_⟩
  exact SeparatedCenters.spanIn_subset_spanIn_of_le hd.1 (fun y hy => by rw [← hg']; exact Submodule.subset_span ⟨R0, hR0, hd, hy⟩) hn

end
end BoundaryGenerator

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
