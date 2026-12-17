import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem adjoin_div_fg {A : Subalgebra vk.integer K} {S : Set K} (s : K) (hA : A.FG) (hS : S.Finite) :
    (Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S)).FG := by
  obtain ⟨t, ht⟩ := hA
  refine Subalgebra.fg_def.2 ⟨(t : Set K) ∪ (fun f => f / s) '' S, t.finite_toSet.union (hS.image _), ?_⟩
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by rw [← ht]; exact Algebra.subset_adjoin))
  · refine Algebra.adjoin_le (Set.union_subset ?_ (Set.subset_union_right.trans Algebra.subset_adjoin))
    rw [← ht]; exact fun x hx => Algebra.adjoin_mono Set.subset_union_left hx

theorem isFractionSubalgebra_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra B := fun x => by
  obtain ⟨a, ha, b, hb, hb0, e⟩ := hA x; exact ⟨a, h ha, b, h hb, hb0, e⟩

theorem isHomogeneous_div {j : ℕ} {G : TorusGrading vk K j} {f s : K} (hf : IsHomogeneous G f) (hs : IsHomogeneous G s) : IsHomogeneous G (f / s) := by
  obtain ⟨l, hl⟩ := hf; obtain ⟨l', hl'⟩ := hs
  exact ⟨l + -l', by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

theorem isAffineChart_and_isHomogeneous_normalizedBlowupChart (hnf : NormalizationFinite vk) (hni : NormalizationGradingInvariant vk) (hg : GradedSubalgebraProperties vk) {A : Subalgebra vk.integer K} {S : Set K} {s : K}
    (hA : IsAffineChart A) (hS : S.Finite) : IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j : ℕ} (G : TorusGrading vk K j), G.IsHomogeneousSubalgebra A →
      (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsHomogeneousSubalgebra (normalizedBlowupChart A S s) := by
  have hfg := adjoin_div_fg s hA.1 hS
  have hfr : IsFractionSubalgebra (Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S)) :=
    isFractionSubalgebra_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hA.2.1
  refine ⟨(hnf hfg hfr).1, fun G hGA hGS hGs => hni (hg.adjoin hGA ?_) hfg hfr⟩
  rintro _ ⟨f, hf, rfl⟩; exact isHomogeneous_div (hGS f hf) hGs

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R' (span R S) = span R' S := by
  unfold span; rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_span_of_le h]

theorem isOpenSubspace_self (hv : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem mem_normalizedBlowup_le_iff_of_isGeneratedOn (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {A R' : Subalgebra vk.integer K} {S : Set K}
    (hW : IsSeparatedVariety W) (hA : spec A ⊆ W) (hS : IsGeneratedOn A J S) :
    (R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s) :=
  ⟨fun h => exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW hA hS.2 h.1 h.2, fun ⟨_, hs, hs0, h⟩ => mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hA hS.2 hs hs0 h⟩

theorem mem_normalizedBlowup_le_iff_of_eq_span (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R R' : Subalgebra vk.integer K}
    {S : Set K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hR : R ∈ W) (hS : J R = span R S) :
    (R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s) := by
  have hsub : spec R ⊆ W := fun R1 h1 => ((hv.gen hW hR).1 h1).1
  have hJ' : ∀ R1 ∈ spec R, J R1 = span R1 S := fun R1 h1 => by
    have := (hv.gen hW hR).1 h1
    rw [hi.gen hW hJ hR this.1 this.2, hS, span_span_of_le this.2]
  constructor
  · rintro ⟨h, h'⟩; exact exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW hsub hJ' h h'
  · rintro ⟨s, hs, hs0, h⟩; exact mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hsub hJ' hs hs0 h

theorem mem_normalizedBlowup_iff_isPrincipalAt (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hR : R ∈ W) : R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R := by
  obtain ⟨-, hspan, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
  obtain ⟨A, hA, hRA, -⟩ := hv.pt hW hR
  obtain ⟨hloc, hnR, -⟩ := hb.pt ⟨A, hA, hRA⟩
  constructor
  · rintro ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩
    have e : R = R₀ := hv.dom_eq hW hR hR₀ hloc (dominates_refl R) hd₀
    subst e
    refine ⟨j, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hx' : x / j ∈ R := le_of_mem_spec hN (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨x / j, hx'⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [← hspan]; unfold span
      exact fun x hx => Submodule.span_mono (Set.singleton_subset_iff.2 hj) hx
  · rintro ⟨g, hg⟩
    have hfJ : f ∈ J R := by rw [hT]; exact subset_span R T hfT
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at hfJ
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfJ
      exact hf0 (by rw [← ha, smul_zero])
    refine ⟨R, hR, g, ?_, hg0, _, rfl, hb.mid (hb.self hloc)
      (fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))) (normalization_le hb (adjoin_union_le le_rfl ?_) hnR),
      dominates_refl R⟩
    · rw [hg]; exact subset_span R {g} (Set.mem_singleton g)
    · rintro _ ⟨x, hx, rfl⟩
      show x / g ∈ R
      exact div_mem_of_span_eq_span_singleton hg0 (hspan.trans hg) hx

theorem normalizedBlowup_eq_of_forall_mem_eq {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) : normalizedBlowup W I = normalizedBlowup W J := by
  ext R'; constructor
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [h R hR] at hj hN; exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [← h R hR] at hj hN; exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩

theorem exists_dominated_mem_normalizedBlowup_of_span_singleton (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R S : Subalgebra vk.integer K}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hR : R ∈ W) (hS : IsLocalSubalgebra S) (hnS : IsNormal S) (hd : Dominates S R)
    (hp : ∃ g, span S (J R) = span S {g}) : ∃ R' ∈ normalizedBlowup W J, Dominates S R' := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
  rw [hT, span_span_of_le hd.1] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f ∈ span S {(0 : K)} := by rw [← hg]; exact subset_span S T hfT
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact hf0 (by rw [← ha, smul_zero])
  obtain ⟨t, ht, ht0, htS⟩ := hb.gen_of_princ hS hg0 hg
  have hle : normalizedBlowupChart R T t ≤ S := normalizedBlowupChart_le hb hd.1 hnS fun x hx => div_mem_of_span_eq_span_singleton ht0 htS hx
  obtain ⟨R', ⟨h1, h2⟩, -⟩ := hb.centre hS hle
  exact ⟨R', ((mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hT).2 ⟨t, ht, ht0, h1⟩).1, h2⟩

theorem normalizedBlowup_of_isOpenSubspace (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hnf : NormalizationFinite vk) (hni : NormalizationGradingInvariant vk) (hg : GradedSubalgebraProperties vk)
    {W V : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hV : IsOpenSubspace V W) :
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W J) := by
  have e : normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} := by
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
    obtain ⟨s, hs, hs0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW (hAV.trans hV.1) hS hW' ((le_of_mem_spec hRA).trans hd.1)
    exact ⟨normalizedBlowupChart A S s, (isAffineChart_and_isHomogeneous_normalizedBlowupChart hnf hni hg hA hSf).1, h1, fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hAV hS hs hs0 h'').1⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
