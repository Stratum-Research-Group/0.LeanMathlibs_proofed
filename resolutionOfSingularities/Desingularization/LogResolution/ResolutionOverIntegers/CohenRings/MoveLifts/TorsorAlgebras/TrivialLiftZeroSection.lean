import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryWithoutBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartMixedData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameWithMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
namespace TiltDictionary
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
theorem pullback_pullback_of_mem {V W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ V) :
    pullback V (pullback W J) R = pullback W J R := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ Submodule.span R _ at hx
    have key : Submodule.span R {f | ∃ R₁ ∈ V, Dominates R R₁ ∧ f ∈ pullback W J R₁} ≤
        Submodule.span R {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ J R₂} := by
      rw [Submodule.span_le]
      rintro f ⟨R₁, -, hd, hf⟩
      change f ∈ Submodule.span R₁ _ at hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨R₂, h2, hd2, hg⟩ := hg
        exact Submodule.subset_span ⟨R₂, h2, ⟨hd2.1.trans hd.1, hd2.2.trans hd.2⟩, hg⟩
      | zero => exact zero_mem _
      | add _ _ _ _ a b => exact add_mem a b
      | smul c y _ hy => exact Submodule.smul_mem _ (⟨c, hd.1 c.2⟩ : R) hy
    exact key hx
  · intro x hx
    exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hx⟩
end
section
variable {E : Type u} [CommRing E]

noncomputable def trivialZeroSectionNbhdMap (E : Type u) [CommRing E] : ZeroSectionNbhdMap E 0 where
  h := 1
  h0 := by simp
  tau := (algebraMap (MvPolynomial (Fin 0) E) (Localization.Away (1 : MvPolynomial (Fin 0) E))).comp MvPolynomial.C

theorem trivialLift_tau_eq : (trivialZeroSectionNbhdMap E).tau = (trivialZeroSectionNbhdMap E).baseMap := rfl

theorem mapsZero_trivialLift : IsIdentityOnZeroSection (trivialZeroSectionNbhdMap E) := fun ev h _ => by rw [trivialLift_tau_eq]; exact h

theorem addOn_trivialLift : IsAdditiveInFiberCoords (trivialZeroSectionNbhdMap E) := by
  intro Dr _ e₁ e₂ e₃ h12 h31 _
  rw [trivialLift_tau_eq] at h31 ⊢
  rw [h31, h12]

noncomputable def evalAwayOne {B : Type u} [CommRing B] (s : E →+* B) : Localization.Away (1 : MvPolynomial (Fin 0) E) →+* B :=
  IsLocalization.Away.lift (1 : MvPolynomial (Fin 0) E) (g := MvPolynomial.eval₂Hom s Fin.elim0) (by simp)

theorem trivialEval_comp_trivialLift {B : Type u} [CommRing B] (s : E →+* B) : (evalAwayOne s).comp (trivialZeroSectionNbhdMap E).baseMap = s := by
  ext e
  show evalAwayOne s (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin 0) E)) = s e
  rw [evalAwayOne, IsLocalization.Away.lift_eq]
  simp
end

end TiltDictionary
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
