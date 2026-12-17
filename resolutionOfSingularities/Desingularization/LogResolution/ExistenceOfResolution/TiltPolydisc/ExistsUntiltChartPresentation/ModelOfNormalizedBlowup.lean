import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ModelOfNormalizedBlowup
section
section
open IsLocalRing
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.dominates_refl (R : Subalgebra Λ K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.pullback_pullback_eq_spanIn (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {A : Subalgebra Λ K}
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (hg : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} (R' : Subalgebra Λ K)
    (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∨ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π) R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := by
  rcases hR' with hR' | hR'
  · rw [hI.pull_at (hV.spec_var hA) hR' (hB.spec_iff.1 hR').1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.dominates_refl R'), hg R' hR',
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn le_rfl]
  · obtain ⟨R0, hR0, -, -, -, B, -, hRB, hdom⟩ := hR'
    rw [hI.pull_at (hV.spec_var hA) hR0 (hB.spec_iff.1 hRB).1 hdom, hg R0 hR0,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hdom.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isOpenSubspace_spec {A : Subalgebra Λ K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) X := ⟨hAX, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_frame_isModel_normalizedBlowup (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ) (hFO : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfOpenTrivialGrading Λ) {jj : ℕ}
    (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) {A : Subalgebra Λ K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ F.X) {g : K}
    (hg : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (T : Finset K) (hTA : ∀ f ∈ T, f ∈ A)
    (hT0 : ∃ f ∈ T, f ≠ 0) (m : ℕ) (hm : g ^ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A (T : Set K)) (hgA : g ∈ A) :
    ∃ F' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K 0, F'.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ F'.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π ∧ F'.p = F.p ∧
      F'.IsBlowupModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) := by
  classical
  have hne : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A).Nonempty := ⟨⊤, hB.top hA.2.1⟩
  obtain ⟨F', hX, hπ, hp, hpc⟩ :=
    hFO K jj F F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hM.self F).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isOpenSubspace_spec hA hAX) hne
  refine ⟨F', hX, hπ, hp, ?_⟩
  have hself := (hM.self F').1
  rw [hX] at hself
  refine hM.isModel_blowup hself ?_
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.span_is_ideal_sheaf hB hTA hT0
  refine ⟨hJ, ?_, ?_⟩
  · intro A' hA' _ hsub
    obtain ⟨S, -, hSA, -, hgen⟩ := hJ A' hA' hsub
    exact ⟨S, hSA, fun f _ => ⟨0, by rw [hpc]; trivial⟩, hgen⟩
  · intro R hR
    rw [hX, hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.pullback_pullback_eq_spanIn hB hV hI hA hg (J := fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K)) R (Or.inl hR)]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hAR : A ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR
    refine ⟨by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 (hAR hgA), m, ?_⟩
    show (a • g) ^ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn le_rfl, smul_pow]
    exact Submodule.smul_mem _ (a ^ m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_le hAR _ hm)
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ModelOfNormalizedBlowup
