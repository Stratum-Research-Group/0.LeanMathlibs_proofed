import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PrincipalityFromIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isOpenSubspace_hasLogCoordinates_isPrincipalAt_locus (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ normalizedBlowup F.X s | HasLogCoordinates (pullback F.X F.π) R},
      {R ∈ normalizedBlowup F.X s | IsPrincipalAt (pullback F.X a) R}, {R ∈ normalizedBlowup F.X s | pullback F.X b R ⊆ pullback F.X a R}],
    IsOpenSubspace V (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts V ∧ ⊤ ∈ V := by
  intro K _ _ j F s a b hs ha hb V hV
  have hW := PrincipalLocus.isAdmissibleBlowup_normalizedBlowup L F hs
  have hmv := L.model.var hW
  have hv := hmv.1
  have hqa := PrincipalLocus.isAdmissibleIdeal_pullback L F hs ha
  have hqb := PrincipalLocus.isAdmissibleIdeal_pullback L F hs hb
  rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl
  · obtain ⟨h1, h2, -⟩ := L.standing_hypotheses.go K j F _ hW
    exact ⟨h1, h2, L.var.top hv, PrincipalLocus.hasLogCoordinates_top L F⟩
  · exact PrincipalLocus.isOpenSubspace_principalLocus L F.G hv hmv.2.1 hqa.1 hqa.2.1
  · obtain ⟨h1, h2⟩ := L.idls.le_open (PrincipalLocus.isOpenSubspace_self L hv) hqb.1 hqa.1
    exact ⟨h1, h2 F.G hmv.2.1 hqb.2.1 hqa.2.1, L.var.top hv,
      fun x _ => PrincipalLocus.mem_top_of_isCoherentIdealSheaf L hv hqa.1 (L.var.top hv) x⟩

theorem isOpenSubspace_inter_union_of_isCoveredByHomogeneousCharts (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    IsOpenSubspace V (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V → IsOpenSubspace V' (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V' →
    (IsOpenSubspace (V ∩ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts (V ∩ V')) ∧ IsOpenSubspace (V ∪ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts (V ∪ V') := by
  intro K _ _ j F s V V' _ hV hGV hV' hGV'
  refine ⟨⟨L.var.inter hV hV', L.standing_hypotheses.ii K j F.G V V' hGV hGV'⟩, ⟨Set.union_subset hV.1 hV'.1, ?_⟩, ?_⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hRA, h⟩ := hV.2 R hR; exact ⟨A, hA, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, h⟩ := hV'.2 R hR; exact ⟨A, hA, hRA, h.trans Set.subset_union_right⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV R hR; exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV' R hR; exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_right⟩

theorem isOpenSubspace_setOf_dominates (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' V}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → IsOpenSubspace V (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V →
    IsOpenSubspace {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} (normalizedBlowup F.X s') ∧
      F.G.IsCoveredByHomogeneousCharts {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} := by
  intro K _ _ j F s s' V hs hs' hV hGV
  have hmv' := L.model.var (PrincipalLocus.isAdmissibleBlowup_normalizedBlowup L F hs')
  have hv' := hmv'.1
  have hv := PrincipalLocus.isSeparatedVariety_normalizedBlowup L F hs
  have hq := PrincipalLocus.isAdmissibleIdeal_pullback L F hs' hs
  have hpt : ∀ R ∈ normalizedBlowup F.X s', CommutativeAlgebra.IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := L.var.pt hv' hR; exact ⟨A, hA, hRA⟩
  have hover : ∀ U ⊆ normalizedBlowup F.X s', CommutativeAlgebra.IsOver U F.X := fun U hU R hR => hmv'.2.2.1.1 R (hU hR)
  obtain ⟨hUo, hUG, -⟩ := PrincipalLocus.isOpenSubspace_principalLocus L F.G hv' hmv'.2.1 hq.1 hq.2.1
  have hPU : ∀ R ∈ normalizedBlowup F.X s', (∃ y ∈ V, Dominates R y) → IsPrincipalAt (pullback F.X s) R := by
    rintro R hR ⟨y, hy, hd⟩
    have hsub : ({R} : Set (Subalgebra vk.integer K)) ⊆ normalizedBlowup F.X s' := by
      rintro R' rfl; exact hR
    have := (L.nbl2.over_iff F.var hs.1 (fun R' hR' => hpt R' (hsub hR')) (hover _ hsub)).2
      (by rintro R' rfl; exact ⟨y, hV.1 hy, hd⟩)
    exact this R rfl
  by_cases hne : ({R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} : Set (Subalgebra vk.integer K)).Nonempty
  · have hvU := L.standing_hypotheses.ov K _ _ hv' hUo hne
    have hOU : CommutativeAlgebra.IsOver {R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} (normalizedBlowup F.X s) :=
      (L.nbl2.over_iff F.var hs.1 (by intro R hR; exact hpt R hR.1) (hover _ (by intro R hR; exact hR.1))).1 (fun R hR => hR.2)
    obtain ⟨h1, h2⟩ := L.var.preim hvU hv hOU hV
    have e : {R ∈ {R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} | ∃ y ∈ V, Dominates R y} =
        {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} := by
      ext R; constructor
      · rintro ⟨hR, h⟩; exact ⟨hR.1, h⟩
      · rintro ⟨hR, h⟩; exact ⟨⟨hR, hPU R hR h⟩, h⟩
    rw [← e]
    exact ⟨PrincipalLocus.isOpenSubspace_of_subset h1 (fun R hR => hR.1), h2 F.G hUG hGV⟩
  · have hE : ∀ R ∈ {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y}, False :=
      fun R hR => hne ⟨R, hR.1, hPU R hR.1 hR.2⟩
    exact ⟨⟨fun R hR => hR.1, fun R hR => (hE R hR).elim⟩, fun R hR => (hE R hR).elim⟩

theorem isPrincipalAt_of_idealNorm_pow_mul_eq (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a R} {N : ℕ}
    {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ normalizedBlowup F.X s → 0 < N → m₁ ∈ monomials (pullback F.X F.π) R → m₂ ∈ monomials (pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (pullback F.X a) R :=
  fun hs ha hR hN hm₁ hm₂ hn => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PrincipalLocus.isPrincipalAt_of_idealNorm_pow_mul_eq L hs ha hR hN hm₁ hm₂ hn

theorem pullback_eq_of_idealNorm_le_of_eq (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R w},
    F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, idealNorm F.X a w' ≤ idealNorm F.X b w') → w ∈ F.tube {R} → idealNorm F.X a w = idealNorm F.X b w →
    pullback F.X a R = pullback F.X b R :=
  fun hs ha hb hR hpb hle hw heq => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PrincipalLocus.pullback_eq_of_idealNorm_le_of_eq L hs ha hb hR hpb hle hw heq

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
