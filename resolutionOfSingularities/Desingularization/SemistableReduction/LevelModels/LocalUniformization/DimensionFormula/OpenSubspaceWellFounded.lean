import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteChartCover
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isOpenSubspace_setOf_le_of_fg (hb : SpecLocalizationProperties vk) (hg : GradedSubalgebraProperties vk) {W : ModelSpace vk K} {A : Subalgebra vk.integer K} (hW : IsSeparatedVariety W)
    (hA : A.FG) : IsOpenSubspace {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousSubalgebra A →
      G.IsCoveredByHomogeneousCharts {R ∈ W | A ≤ R} := by
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R ⟨hRW, hAR⟩
    obtain ⟨B, hBc, hRB, hBW⟩ := exists_isAffineChart_mem_spec hW hRW
    obtain ⟨f, hf, hfR, hAf⟩ := exists_le_away_of_fg hb hRB hA hAR
    have hc := hb.away_chart hBc hf hfR.2.1
    refine ⟨away B f, hc.1, by rw [hc.2]; exact ⟨hRB, hfR⟩, fun S hS => ?_⟩
    have hS' := hS
    rw [hc.2] at hS'
    exact ⟨hBW hS'.1, hAf.trans (le_of_mem_spec hS)⟩
  · intro j G hGW hGA R hR
    obtain ⟨hRW, hAR⟩ := hR
    obtain ⟨B, hBc, hBLeG, hRB, hBW⟩ := hGW R hRW
    obtain ⟨f, hf, hfh, hfR, hAf⟩ := hg.spread hBLeG hGA hA hRB hAR
    have hc := hb.away_chart hBc hf hfR.2.1
    refine ⟨away B f, hc.1, isHomogeneousSubalgebra_away hg hBLeG hfh, by rw [hc.2]; exact ⟨hRB, hfR⟩, fun S hS => ?_⟩
    have hS' := hS
    rw [hc.2] at hS'
    exact ⟨hBW hS'.1, hAf.trans (le_of_mem_spec hS)⟩

theorem isOpenSubspace_setOf_exists_dominates (hb : SpecLocalizationProperties vk) (hg : GradedSubalgebraProperties vk) {W' V W : ModelSpace vk K} (hW' : IsSeparatedVariety W')
    (hV : IsOpenSubspace V W) :
    IsOpenSubspace {R' ∈ W' | ∃ R ∈ V, Dominates R' R} W' ∧ ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W' →
      G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts {R' ∈ W' | ∃ R ∈ V, Dominates R' R} := by
  have key : ∀ {B C : Subalgebra vk.integer K}, spec C ⊆ W' → spec B ⊆ V → B ≤ C →
      spec C ⊆ {R' ∈ W' | ∃ R ∈ V, Dominates R' R} := by
    intro B C hCW hBV hBC S hS
    have hSW := hCW hS
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hb.centre (isLocalSubalgebra_of_mem hb hW' hSW) (hBC.trans (le_of_mem_spec hS))
    exact ⟨hSW, R, hBV hR, hdom⟩
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R' ⟨hR'W, R, hRV, hdom⟩
    obtain ⟨B, hBc, hRB, hBV⟩ := hV.2 R hRV
    obtain ⟨A, hAc, hR'A, hAW⟩ := exists_isAffineChart_mem_spec hW' hR'W
    obtain ⟨f, hf, hfR, hBf⟩ := exists_le_away_of_fg hb hR'A hBc.1 ((le_of_mem_spec hRB).trans hdom.1)
    have hc := hb.away_chart hAc hf hfR.2.1
    refine ⟨away A f, hc.1, by rw [hc.2]; exact ⟨hR'A, hfR⟩, key (fun S hS => ?_) hBV hBf⟩
    rw [hc.2] at hS
    exact hAW hS.1
  · intro j G hGW hGV R' hR'
    obtain ⟨hR'W, R, hRV, hdom⟩ := hR'
    obtain ⟨B, hBc, hBLeG, hRB, hBV⟩ := hGV R hRV
    obtain ⟨A, hAc, hAG, hR'A, hAW⟩ := hGW R' hR'W
    obtain ⟨f, hf, hfh, hfR, hBf⟩ := hg.spread hAG hBLeG hBc.1 hR'A ((le_of_mem_spec hRB).trans hdom.1)
    have hc := hb.away_chart hAc hf hfR.2.1
    refine ⟨away A f, hc.1, isHomogeneousSubalgebra_away hg hAG hfh, by rw [hc.2]; exact ⟨hR'A, hfR⟩,
      key (fun S hS => ?_) hBV hBf⟩
    rw [hc.2] at hS
    exact hAW hS.1

theorem wellFounded_ssuperset_isOpenSubspace (hb : SpecLocalizationProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    WellFounded (fun V V' : {V // IsOpenSubspace V W} => V'.1 ⊂ V.1) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  by_contra hcon
  push Not at hcon
  choose! g hgS hg using hcon
  obtain ⟨x0, hx0⟩ := hS
  let f : ℕ → {V // IsOpenSubspace V W} := fun n => g^[n] x0
  have hfS : ∀ n, f n ∈ S := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      simp only [f, Function.iterate_succ_apply']
      exact hgS _ ih
  have hf : ∀ n, (f n).1 ⊂ (f (n + 1)).1 := fun n => by
    simp only [f, Function.iterate_succ_apply']
    exact hg _ (hfS n)
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isSeparatedVariety hb (fun n : ULift.{u} ℕ => (f n.down).1) hW (fun n => (f n.down).2)
  have hmono : Monotone fun n => (f n).1 := monotone_nat_of_le_succ fun n => (hf n).subset
  obtain ⟨N, hN⟩ := (hs.image ULift.down).bddAbove
  apply (hf N).not_superset
  intro x hx
  have hx' : x ∈ ⋃ n : ULift.{u} ℕ, (f n.down).1 := Set.mem_iUnion.mpr ⟨⟨N + 1⟩, hx⟩
  rw [heq] at hx'
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx'
  exact hmono (hN ⟨n, hn, rfl⟩) hxn

theorem eq_of_forall_exists_dominates (hb : SpecLocalizationProperties vk) {W W' : ModelSpace vk K} (hW : IsSeparatedVariety W) (hW' : IsSeparatedVariety W')
    (h1 : ∀ R ∈ W, ∃ R' ∈ W', Dominates R R') (h2 : ∀ R ∈ W', ∃ R' ∈ W, Dominates R R') : W = W' := by
  have aux : ∀ {W W' : ModelSpace vk K}, IsSeparatedVariety W → (∀ R ∈ W, ∃ R' ∈ W', Dominates R R') →
      (∀ R ∈ W', ∃ R' ∈ W, Dominates R R') → W ⊆ W' := by
    intro W W' hW h1 h2 R hR
    obtain ⟨R1, hR1, hd1⟩ := h1 R hR
    obtain ⟨R2, hR2, hd2⟩ := h2 R1 hR1
    have hL := isLocalSubalgebra_of_mem hb hW hR
    have h := eq_of_dominates_of_mem_isSeparatedVariety hb hW hR hR2 hL (dominates_refl R) (dominates_trans hd1 hd2)
    rw [← h] at hd2
    have : R1 = R := le_antisymm hd1.1 hd2.1
    rw [← this]
    exact hR1
  exact Set.Subset.antisymm (aux hW h1 h2) (aux hW' h2 h1)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties
