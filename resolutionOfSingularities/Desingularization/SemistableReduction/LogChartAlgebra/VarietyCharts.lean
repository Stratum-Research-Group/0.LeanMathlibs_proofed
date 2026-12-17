import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_chart_of_mem_variety {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA⟩

theorem isLocalSubalgebra_of_mem_variety (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_chart_of_mem_variety hW hR
  exact (hb.pt ⟨A, hA, hRA⟩).1

theorem eq_of_dominates_of_mem_variety (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R R' S : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (hS : IsLocalSubalgebra S) (h1 : Desingularization.LogRegularModels.Dominates S R) (h2 : Desingularization.LogRegularModels.Dominates S R') : R = R' := by
  obtain ⟨O, hO, hOS⟩ := hb.val_ex hS
  exact hW.2 R hR R' hR' O hO (dominates_trans hOS h1) (dominates_trans hOS h2)

theorem mem_spec_of_le_of_mem_variety (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {A R : Subalgebra k K}
    (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hR : R ∈ W) (hAR : A ≤ R) : R ∈ Desingularization.LogRegularModels.spec A := by
  have hL := isLocalSubalgebra_of_mem_variety hb hW hR
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hL hAR
  have := eq_of_dominates_of_mem_variety hb hW (hA h1) hR hL h2 (dominates_refl R)
  rw [← this]; exact h1

theorem mem_spec_iff_mem_variety_and_le (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R R' : Subalgebra k K} (hR : R ∈ W) :
    R' ∈ Desingularization.LogRegularModels.spec R ↔ R' ∈ W ∧ R ≤ R' := by
  obtain ⟨A, -, hRA, hAW⟩ := exists_chart_of_mem_variety hW hR
  constructor
  · intro h
    exact ⟨hAW (hb.trans hRA h), le_of_mem_spec h⟩
  · rintro ⟨h1, h2⟩
    have : R' ∈ Desingularization.LogRegularModels.spec A := mem_spec_of_le_of_mem_variety hb hW hAW h1 ((le_of_mem_spec hRA).trans h2)
    exact hb.mid this (le_of_mem_spec hRA) h2

theorem top_mem_of_isNormalVariety (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : (⊤ : Subalgebra k K) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, rfl⟩, -⟩ := hW
  exact Set.mem_biUnion hA (hb.top (hs A hA).2.1)

theorem isNormalVariety_spec_of_isAffineChart (hb : SubalgebraSpectrumProperties k) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO h1 h2
  have hL := (hb.val (O := O) hO).1
  exact (hb.centre hL ((le_of_mem_spec hR).trans h1.1)).unique ⟨hR, h1⟩ ⟨hR', h2⟩

theorem exists_spec_away_subset_of_isOpenIn (hb : SubalgebraSpectrumProperties k) {V W : Desingularization.LogRegularModels.Model k K} {A R : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) (hR : R ∈ V)
    (hA : Desingularization.LogRegularModels.IsAffineChart A) (hRA : R ∈ Desingularization.LogRegularModels.spec A) : ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.spec (away A f) ⊆ V := by
  obtain ⟨B, hBc, hRB, hBV⟩ := hV.2 R hR
  obtain ⟨f, hf, g, hg, hfR, hgR, heq⟩ := hb.refine hA hBc hRA hRB
  refine ⟨f, hf, hfR, ?_⟩
  rw [heq, (hb.away_chart hBc hg hgR.2.1).2]
  exact fun x hx => hBV hx.1

theorem inv_away_of_isHomogeneous (hg : GradingProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {f : K} (hA : G.IsInvariant A)
    (hf : IsHomogeneous G f) : G.IsInvariant (away A f) := by
  apply hg.adjoin hA
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨l, hl⟩ := hf
  exact ⟨-l, G.inv l f hl⟩

theorem exists_homogeneous_spec_away_subset (hb : SubalgebraSpectrumProperties k) (hg : GradingProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {V : Desingularization.LogRegularModels.Model k K}
    {A R : Subalgebra k K} (hV : G.IsCoveredByInvariantCharts V) (hR : R ∈ V) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hGA : G.IsInvariant A)
    (hRA : R ∈ Desingularization.LogRegularModels.spec A) : ∃ f ∈ A, IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.spec (away A f) ⊆ V ∧ G.IsInvariant (away A f) := by
  obtain ⟨B, hBc, hGB, hRB, hBV⟩ := hV R hR
  obtain ⟨f, hf, g, hg', hfh, -, hfR, hgR, heq, hinv⟩ := hg.refine hA hBc hGA hGB hRA hRB
  refine ⟨f, hf, hfh, hfR, ?_, hinv⟩
  rw [heq, (hb.away_chart hBc hg' hgR.2.1).2]
  exact fun x hx => hBV hx.1

theorem isOpenIn_inter_of_isOpenIn (hb : SubalgebraSpectrumProperties k) {V V' W W' : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) (hV' : Desingularization.LogRegularModels.IsOpenSubspace V' W') :
    Desingularization.LogRegularModels.IsOpenSubspace (V ∩ V') W := by
  refine ⟨Set.inter_subset_left.trans hV.1, ?_⟩
  rintro R ⟨h1, h2⟩
  obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R h1
  obtain ⟨B, hBc, hRB, hBV⟩ := hV'.2 R h2
  obtain ⟨f, hf, g, hg, hfR, hgR, heq⟩ := hb.refine hA hBc hRA hRB
  have hc := hb.away_chart hA hf hfR.2.1
  have hc' := hb.away_chart hBc hg hgR.2.1
  refine ⟨away A f, hc.1, by rw [hc.2]; exact ⟨hRA, hfR⟩, ?_⟩
  intro x hx
  have hx1 := hx
  rw [hc.2] at hx1
  rw [heq, hc'.2] at hx
  exact ⟨hAV hx1.1, hBV hx.1⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
