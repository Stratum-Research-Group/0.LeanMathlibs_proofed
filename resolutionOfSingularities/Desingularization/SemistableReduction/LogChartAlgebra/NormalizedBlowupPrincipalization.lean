import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupMembership
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem adjoin_div_fg {A : Subalgebra k K} {S : Set K} (s : K) (hA : A.FG) (hS : S.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)).FG := by
  obtain ⟨t, ht⟩ := hA
  refine Subalgebra.fg_def.2 ⟨(t : Set K) ∪ (fun f => f / s) '' S, t.finite_toSet.union (hS.image _), ?_⟩
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by rw [← ht]; exact Algebra.subset_adjoin))
  · refine Algebra.adjoin_le (Set.union_subset ?_ (Set.subset_union_right.trans Algebra.subset_adjoin))
    rw [← ht]; exact fun x hx => Algebra.adjoin_mono Set.subset_union_left hx

theorem spansFractionField_mono {A B : Subalgebra k K} (h : A ≤ B) (hA : SpansFractionField A) : SpansFractionField B := fun x => by
  obtain ⟨a, ha, b, hb, hb0, e⟩ := hA x; exact ⟨a, h ha, b, h hb, hb0, e⟩

theorem isHomogeneous_div {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {f s : K} (hf : IsHomogeneous G f) (hs : IsHomogeneous G s) : IsHomogeneous G (f / s) := by
  obtain ⟨l, hl⟩ := hf; obtain ⟨l', hl'⟩ := hs
  exact ⟨l + -l', by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

theorem isAffineChart_normalizedBlowupChart_and_isInvariant (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradingProperties k) {A : Subalgebra k K} {S : Set K} {s : K}
    (hA : Desingularization.LogRegularModels.IsAffineChart A) (hS : S.Finite) : Desingularization.LogRegularModels.IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsInvariant A →
      (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsInvariant (normalizedBlowupChart A S s) := by
  have hfg := adjoin_div_fg s hA.1 hS
  have hfr : SpansFractionField (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)) :=
    spansFractionField_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hA.2.1
  refine ⟨(hnf hfg hfr).1, fun G hGA hGS hGs => hni (hg.adjoin hGA ?_) hfg hfr⟩
  rintro _ ⟨f, hf, rfl⟩; exact isHomogeneous_div (hGS f hf) hGs

theorem spanIn_spanIn {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_span_of_le h]

theorem isOpenIn_self (hv : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem mem_normalizedBlowup_and_le_iff_of_isGeneratedOn (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A R' : Subalgebra k K} {S : Set K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hS : IsGeneratedOn A J S) :
    (R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s) :=
  ⟨fun h => exists_mem_spec_normalizedBlowupChart hb hv hW hA hS.2 h.1 h.2, fun ⟨_, hs, hs0, h⟩ => mem_normalizedBlowup_of_mem_spec_chart hb hA hS.2 hs hs0 h⟩

theorem mem_normalizedBlowup_and_le_iff_of_spanIn_eq (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K}
    {S : Set K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hR : R ∈ W) (hS : J R = Desingularization.LogRegularModels.spanIn R S) :
    (R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R S s) := by
  have hsub : Desingularization.LogRegularModels.spec R ⊆ W := fun R1 h1 => ((hv.gen hW hR).1 h1).1
  have hJ' : ∀ R1 ∈ Desingularization.LogRegularModels.spec R, J R1 = Desingularization.LogRegularModels.spanIn R1 S := fun R1 h1 => by
    have := (hv.gen hW hR).1 h1
    rw [hi.gen hW hJ hR this.1 this.2, hS, spanIn_spanIn this.2]
  constructor
  · rintro ⟨h, h'⟩; exact exists_mem_spec_normalizedBlowupChart hb hv hW hsub hJ' h h'
  · rintro ⟨s, hs, hs0, h⟩; exact mem_normalizedBlowup_of_mem_spec_chart hb hsub hJ' hs hs0 h

theorem mem_normalizedBlowup_iff_isPrincipalAt (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hR : R ∈ W) : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J ↔ IsPrincipalAt J R := by
  obtain ⟨-, hspan, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
  obtain ⟨A, hA, hRA, -⟩ := hv.pt hW hR
  obtain ⟨hloc, hnR, -⟩ := hb.pt ⟨A, hA, hRA⟩
  constructor
  · rintro ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩
    have e : R = R₀ := hv.dom_eq hW hR hR₀ hloc (dominates_refl R) hd₀
    subst e
    refine ⟨j, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hx' : x / j ∈ R := le_of_mem_spec hN (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨x / j, hx'⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [← hspan]; unfold Desingularization.LogRegularModels.spanIn
      exact fun x hx => Submodule.span_mono (Set.singleton_subset_iff.2 hj) hx
  · rintro ⟨g, hg⟩
    have hfJ : f ∈ J R := by rw [hT]; exact subset_spanIn R T hfT
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at hfJ
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfJ
      exact hf0 (by rw [← ha, smul_zero])
    refine ⟨R, hR, g, ?_, hg0, _, rfl, hb.mid (hb.self hloc)
      (fun x hx => le_normalize _ (Algebra.subset_adjoin (Or.inl hx))) (normalize_le hb (adjoin_union_le le_rfl ?_) hnR),
      dominates_refl R⟩
    · rw [hg]; exact subset_spanIn R {g} (Set.mem_singleton g)
    · rintro _ ⟨x, hx, rfl⟩
      show x / g ∈ R
      exact div_mem_of_spanIn_eq_singleton hg0 (hspan.trans hg) hx

theorem normalizedBlowup_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : Desingularization.LogRegularModels.normalizedBlowup W I = Desingularization.LogRegularModels.normalizedBlowup W J := by
  ext R'; constructor
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [h R hR] at hj hN; exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [← h R hR] at hj hN; exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩

theorem exists_mem_normalizedBlowup_dominated (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hR : R ∈ W) (hS : IsLocalSubalgebra S) (hnS : IsNormal S) (hd : Desingularization.LogRegularModels.Dominates S R)
    (hp : ∃ g, Desingularization.LogRegularModels.spanIn S (J R) = Desingularization.LogRegularModels.spanIn S {g}) : ∃ R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J, Desingularization.LogRegularModels.Dominates S R' := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
  rw [hT, spanIn_spanIn hd.1] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f ∈ Desingularization.LogRegularModels.spanIn S {(0 : K)} := by rw [← hg]; exact subset_spanIn S T hfT
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact hf0 (by rw [← ha, smul_zero])
  obtain ⟨t, ht, ht0, htS⟩ := hb.gen_of_princ hS hg0 hg
  have hle : normalizedBlowupChart R T t ≤ S := normalizedBlowupChart_le hb hd.1 hnS fun x hx => div_mem_of_spanIn_eq_singleton ht0 htS hx
  obtain ⟨R', ⟨h1, h2⟩, -⟩ := hb.centre hS hle
  exact ⟨R', ((mem_normalizedBlowup_and_le_iff_of_spanIn_eq hb hv hi hW hJ hR hT).2 ⟨t, ht, ht0, h1⟩).1, h2⟩

theorem normalizedBlowup_of_isOpenIn (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradingProperties k)
    {W V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) :
    Desingularization.LogRegularModels.normalizedBlowup V J = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.normalizedBlowup W J) := by
  have e : Desingularization.LogRegularModels.normalizedBlowup V J = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} := by
    ext R'; constructor
    · rintro ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
      exact ⟨⟨R, hV.1 hRV, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, h2⟩
    · rintro ⟨⟨R₀, hR₀, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, hd⟩
      have e : R = R₀ := hv.dom_eq hW (hV.1 hRV) hR₀ (hb.spec_iff.1 h1).1 hd h2
      subst e
      exact ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
  refine ⟨e, ?_, ?_⟩
  · intro R' h; rw [e] at h; exact h.1
  · intro R' h
    have h0 := h
    rw [e] at h0
    obtain ⟨hW', R, hRV, hd⟩ := h0
    obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hRV
    obtain ⟨S, hSf, -, -, hS⟩ := hJ A hA (hAV.trans hV.1)
    obtain ⟨s, hs, hs0, h1⟩ := exists_mem_spec_normalizedBlowupChart hb hv hW (hAV.trans hV.1) hS hW' ((le_of_mem_spec hRA).trans hd.1)
    exact ⟨normalizedBlowupChart A S s, (isAffineChart_normalizedBlowupChart_and_isInvariant hnf hni hg hA hSf).1, h1, fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_chart hb hAV hS hs hs0 h'').1⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
