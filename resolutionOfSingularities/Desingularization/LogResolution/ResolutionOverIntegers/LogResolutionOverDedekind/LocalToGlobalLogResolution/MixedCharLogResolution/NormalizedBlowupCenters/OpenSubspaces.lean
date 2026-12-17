import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_isNormalAffineChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => spec A) hA⟩

theorem isLocalSubalgebra_of_mem (hb : SpecAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact (hb.pt ⟨A, hA, hRA⟩).1

theorem eq_of_dominates_of_mem_of_isLocalSubalgebra (hb : SpecAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {R R' S : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (hS : IsLocalSubalgebra S) (h1 : Dominates S R) (h2 : Dominates S R') : R = R' := by
  obtain ⟨O, hO, hOS⟩ := hb.val_ex hS
  exact hW.2 R hR R' hR' O hO (dominates_trans hOS h1) (dominates_trans hOS h2)

theorem mem_spec_of_spec_subset_of_le (hb : SpecAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {A R : Subalgebra k K}
    (hA : spec A ⊆ W) (hR : R ∈ W) (hAR : A ≤ R) : R ∈ spec A := by
  have hL := isLocalSubalgebra_of_mem hb hW hR
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hL hAR
  have := eq_of_dominates_of_mem_of_isLocalSubalgebra hb hW (hA h1) hR hL h2 (dominates_refl R)
  rw [← this]; exact h1

theorem mem_spec_iff (hb : SpecAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {R R' : Subalgebra k K} (hR : R ∈ W) :
    R' ∈ spec R ↔ R' ∈ W ∧ R ≤ R' := by
  obtain ⟨A, -, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec hW hR
  constructor
  · intro h
    exact ⟨hAW (hb.trans hRA h), le_of_mem_spec h⟩
  · rintro ⟨h1, h2⟩
    have : R' ∈ spec A := mem_spec_of_spec_subset_of_le hb hW hAW h1 ((le_of_mem_spec hRA).trans h2)
    exact hb.mid this (le_of_mem_spec hRA) h2

theorem top_mem_of_isNormalVariety (hb : SpecAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) : (⊤ : Subalgebra k K) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, rfl⟩, -⟩ := hW
  exact Set.mem_biUnion hA (hb.top (hs A hA).2.1)

theorem isNormalVariety_spec_of_isNormalAffineChart (hb : SpecAxioms k) {A : Subalgebra k K} (hA : IsNormalAffineChart A) : IsNormalVariety (spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO h1 h2
  have hL := (hb.val (O := O) hO).1
  exact (hb.centre hL ((le_of_mem_spec hR).trans h1.1)).unique ⟨hR, h1⟩ ⟨hR', h2⟩

theorem exists_away_subset_of_isOpenSubspace (hb : SpecAxioms k) {V W : PointSpace k K} {A R : Subalgebra k K} (hV : IsOpenSubspace V W) (hR : R ∈ V)
    (hA : IsNormalAffineChart A) (hRA : R ∈ spec A) : ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ V := by
  obtain ⟨B, hBc, hRB, hBV⟩ := hV.2 R hR
  obtain ⟨f, hf, g, hg, hfR, hgR, heq⟩ := hb.refine hA hBc hRA hRB
  refine ⟨f, hf, hfR, ?_⟩
  rw [heq, (hb.away_chart hBc hg hgR.2.1).2]
  exact fun x hx => hBV hx.1

theorem isHomogeneous_away (hg : TorusGradingAxioms k) {j : ℕ} {G : TorusGrading k K j} {A : Subalgebra k K} {f : K} (hA : G.IsHomogeneous A)
    (hf : IsHomogeneous G f) : G.IsHomogeneous (away A f) := by
  apply hg.adjoin hA
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨l, hl⟩ := hf
  exact ⟨-l, G.inv l f hl⟩

theorem exists_homogeneous_away_subset (hb : SpecAxioms k) (hg : TorusGradingAxioms k) {j : ℕ} {G : TorusGrading k K j} {V : PointSpace k K}
    {A R : Subalgebra k K} (hV : G.IsCoveredByHomogeneousCharts V) (hR : R ∈ V) (hA : IsNormalAffineChart A) (hGA : G.IsHomogeneous A)
    (hRA : R ∈ spec A) : ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ spec (away A f) ⊆ V ∧ G.IsHomogeneous (away A f) := by
  obtain ⟨B, hBc, hGB, hRB, hBV⟩ := hV R hR
  obtain ⟨f, hf, g, hg', hfh, -, hfR, hgR, heq, hinv⟩ := hg.refine hA hBc hGA hGB hRA hRB
  refine ⟨f, hf, hfh, hfR, ?_, hinv⟩
  rw [heq, (hb.away_chart hBc hg' hgR.2.1).2]
  exact fun x hx => hBV hx.1

theorem isOpenSubspace_inter_of_isOpenSubspace (hb : SpecAxioms k) {V V' W W' : PointSpace k K} (hV : IsOpenSubspace V W) (hV' : IsOpenSubspace V' W') :
    IsOpenSubspace (V ∩ V') W := by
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

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms
