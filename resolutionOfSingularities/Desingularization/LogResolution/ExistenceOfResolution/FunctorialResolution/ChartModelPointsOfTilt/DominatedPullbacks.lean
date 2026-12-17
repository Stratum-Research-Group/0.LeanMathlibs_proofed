import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.DominatedPullbacks
universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_span_of_le {R0 R' : Subalgebra k K} (h : R0 ≤ R') (S : Set K) :
    Submodule.span R' (Submodule.span R0 S : Set K) = Submodule.span R' S := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      have e : a • x = (⟨(a : K), h a.2⟩ : R') • x := rfl
      rw [SetLike.mem_coe] at hx ⊢
      rw [e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.spanIn_eq_of_le {R0 R' : Subalgebra k K} (h : R0 ≤ R') {S T : Set K} (hST : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 S = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 T) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' S = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' T := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hST ⊢
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_span_of_le h S, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_span_of_le h T, hST]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.pullback_eq_of_dominates {A R0 R' : Subalgebra k K} (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (g : K) (hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R') (hR0 : R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) π R0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 {g}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := by
  have hAR0 : A ≤ R0 := by
    obtain ⟨q, hq, rfl⟩ := hR0
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAR' : A ≤ R' := hAR0.trans hd.1
  have huniq : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R → R = R0 := fun R hR hdR =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hR' hAR').unique ⟨hR, hdR⟩ ⟨hR0, hd⟩
  have hset1 : {f | ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R ∧ f ∈ π R} = π R0 := by
    ext f
    constructor
    · rintro ⟨R, hR, hdR, hf⟩
      rwa [huniq R hR hdR] at hf
    · intro hf
      exact ⟨R0, hR0, hd, hf⟩
  have hset0 : {f | ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R ∧ f ∈ π R} = π R0 := by
    ext f
    constructor
    · rintro ⟨R, hR, hdR, hf⟩
      have hdR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R := ⟨hdR.1.trans hd.1, hdR.2.trans hd.2⟩
      rwa [huniq R hR hdR'] at hf
    · intro hf
      exact ⟨R0, hR0, ⟨le_rfl, subset_rfl⟩, hf⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback at hg ⊢
  rw [hset1]
  rw [hset0] at hg
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.spanIn_eq_of_le hd.1 hg

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.DominatedPullbacks
