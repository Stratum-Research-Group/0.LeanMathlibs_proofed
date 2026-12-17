import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictToLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNorm
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNormSupplement
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.le_iff_forall_lt_biSup_pow_of_mem_normalizedBlowup (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hRees : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion k)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K jj) (A : Subalgebra k K) (πA : K) (T : Finset K)
    (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ F.X) (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {πA})
    (hπA : πA ∈ A) (hT : ∀ f ∈ T, f ∈ A) (hne : ∃ f ∈ T, f ≠ 0)
    (hm : ∃ m : ℕ, ∃ c : T → K, πA ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ A)
    (w w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (R R' : Subalgebra k K)
    (hRn : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) (cR : w.IsCentredAt R)
    (hR'n : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) (cR' : w'.IsCentredAt R')
    (hp : w.v πA ≠ 0) (hp' : w'.v πA ≠ 0) :
    (R' ≤ R ↔ ∀ (d : ℕ) (h : K), h ∈ A →
      h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure A ((Submodule.span A (T : Set K) ^ d : Submodule A K) : Set K) →
      w.v h < (⨆ f ∈ T, w.v f) ^ d → w'.v h < (⨆ f ∈ T, w'.v f) ^ d) := by
  obtain ⟨wr, hwr, cRr, hvr, hir⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.exists_mem_tube_agree_idealNorm_eq_iSup hB hG hV hN hP F A πA T hch hsub hπ hπA hT hm w R hRn cR hp
  obtain ⟨wr', hwr', cRr', hvr', hir'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.exists_mem_tube_agree_idealNorm_eq_iSup hB hG hV hN hP F A πA T hch hsub hπ hπA hT hm w' R' hR'n cR' hp'
  rw [hRees K jj F A T (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K)) wr wr' R R' hch hsub hT hne (fun _ _ => rfl)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.isCosupportedIn_spanIn A πA T F hπ hπA hm) hwr hwr' hRn cRr hR'n cRr', hir, hir']
  refine forall_congr' fun d => forall_congr' fun h => imp_congr_right fun hA => imp_congr_right fun _ => ?_
  rw [hvr h hA, hvr' h hA]

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNormSupplement
