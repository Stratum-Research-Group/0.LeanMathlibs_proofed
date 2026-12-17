import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictToLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesSpecializationCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesSpecializationCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties   
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.le_iff_forall_seminorm_lt_of_mem_normalizedBlowup (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hRees : ReesSpecializationCriterion k)
    {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (A : Subalgebra k K) (πA : K) (T : Finset K)
    (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hsub : spec A ⊆ F.X) (hπ : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {πA})
    (hπA : πA ∈ A) (hT : ∀ f ∈ T, f ∈ A) (hne : ∃ f ∈ T, f ≠ 0)
    (hm : ∃ m : ℕ, ∃ c : T → K, πA ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ A)
    (w w' : LocalSeminorm k K) (R R' : Subalgebra k K)
    (hRn : R ∈ normalizedBlowup (spec A) (fun R => spanIn R (T : Set K))) (cR : w.IsCentredAt R)
    (hR'n : R' ∈ normalizedBlowup (spec A) (fun R => spanIn R (T : Set K))) (cR' : w'.IsCentredAt R')
    (hp : w.v πA ≠ 0) (hp' : w'.v πA ≠ 0) :
    (R' ≤ R ↔ ∀ (d : ℕ) (h : K), h ∈ A →
      h ∈ idealIntegralClosure A ((Submodule.span A (T : Set K) ^ d : Submodule A K) : Set K) →
      w.v h < (⨆ f ∈ T, w.v f) ^ d → w'.v h < (⨆ f ∈ T, w'.v f) ^ d) := by
  obtain ⟨wr, hwr, cRr, hvr, hir⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.exists_mem_tube_agree_idealNorm_eq_iSup hB hG hV hN hP F A πA T hch hsub hπ hπA hT hm w R hRn cR hp
  obtain ⟨wr', hwr', cRr', hvr', hir'⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.exists_mem_tube_agree_idealNorm_eq_iSup hB hG hV hN hP F A πA T hch hsub hπ hπA hT hm w' R' hR'n cR' hp'
  rw [hRees K jj F A T (fun R => spanIn R (T : Set K)) wr wr' R R' hch hsub hT hne (fun _ _ => rfl)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.isCosupportedIn_spanIn A πA T F hπ hπA hm) hwr hwr' hRn cRr hR'n cRr', hir, hir']
  refine forall_congr' fun d => forall_congr' fun h => imp_congr_right fun hA => imp_congr_right fun _ => ?_
  rw [hvr h hA, hvr' h hA]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
