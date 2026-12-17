import Desingularization.SemistableReduction.LogChartAlgebra.VarietyFiniteCovers
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_setOf_le_of_fg (hb : SubalgebraSpectrumProperties k) (hg : GradingProperties k) {W : Desingularization.LogRegularModels.Model k K} {A : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hA : A.FG) : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariant A →
      G.IsCoveredByInvariantCharts {R ∈ W | A ≤ R} := by
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R ⟨hRW, hAR⟩
    obtain ⟨B, hBc, hRB, hBW⟩ := exists_chart_of_mem_variety hW hRW
    obtain ⟨f, hf, hfR, hAf⟩ := exists_isUnitIn_le_away_of_mem_spec hb hRB hA hAR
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
    refine ⟨away B f, hc.1, inv_away_of_isHomogeneous hg hBLeG hfh, by rw [hc.2]; exact ⟨hRB, hfR⟩, fun S hS => ?_⟩
    have hS' := hS
    rw [hc.2] at hS'
    exact ⟨hBW hS'.1, hAf.trans (le_of_mem_spec hS)⟩

theorem isOpenIn_setOf_dominates_of_isOpenIn (hb : SubalgebraSpectrumProperties k) (hg : GradingProperties k) {W' V W : Desingularization.LogRegularModels.Model k K} (hW' : Desingularization.LogRegularModels.IsNormalVariety W')
    (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) :
    Desingularization.LogRegularModels.IsOpenSubspace {R' ∈ W' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} W' ∧ ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W' →
      G.IsCoveredByInvariantCharts V → G.IsCoveredByInvariantCharts {R' ∈ W' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} := by
  have key : ∀ {B C : Subalgebra k K}, Desingularization.LogRegularModels.spec C ⊆ W' → Desingularization.LogRegularModels.spec B ⊆ V → B ≤ C →
      Desingularization.LogRegularModels.spec C ⊆ {R' ∈ W' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} := by
    intro B C hCW hBV hBC S hS
    have hSW := hCW hS
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hb.centre (isLocalSubalgebra_of_mem_variety hb hW' hSW) (hBC.trans (le_of_mem_spec hS))
    exact ⟨hSW, R, hBV hR, hdom⟩
  refine ⟨⟨Set.sep_subset _ _, ?_⟩, ?_⟩
  · rintro R' ⟨hR'W, R, hRV, hdom⟩
    obtain ⟨B, hBc, hRB, hBV⟩ := hV.2 R hRV
    obtain ⟨A, hAc, hR'A, hAW⟩ := exists_chart_of_mem_variety hW' hR'W
    obtain ⟨f, hf, hfR, hBf⟩ := exists_isUnitIn_le_away_of_mem_spec hb hR'A hBc.1 ((le_of_mem_spec hRB).trans hdom.1)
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
    refine ⟨away A f, hc.1, inv_away_of_isHomogeneous hg hAG hfh, by rw [hc.2]; exact ⟨hR'A, hfR⟩,
      key (fun S hS => ?_) hBV hBf⟩
    rw [hc.2] at hS
    exact hAW hS.1

theorem wellFounded_ssuperset_isOpenIn (hb : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    WellFounded (fun V V' : {V // Desingularization.LogRegularModels.IsOpenSubspace V W} => V'.1 ⊂ V.1) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  by_contra hcon
  push Not at hcon
  choose! g hgS hg using hcon
  obtain ⟨x0, hx0⟩ := hS
  let f : ℕ → {V // Desingularization.LogRegularModels.IsOpenSubspace V W} := fun n => g^[n] x0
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
  obtain ⟨s, hs, heq⟩ := exists_finite_subcover_of_isOpenIn hb (fun n : ULift.{u} ℕ => (f n.down).1) hW (fun n => (f n.down).2)
  have hmono : Monotone fun n => (f n).1 := monotone_nat_of_le_succ fun n => (hf n).subset
  obtain ⟨N, hN⟩ := (hs.image ULift.down).bddAbove
  apply (hf N).not_superset
  intro x hx
  have hx' : x ∈ ⋃ n : ULift.{u} ℕ, (f n.down).1 := Set.mem_iUnion.mpr ⟨⟨N + 1⟩, hx⟩
  rw [heq] at hx'
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx'
  exact hmono (hN ⟨n, hn, rfl⟩) hxn

theorem eq_of_forall_exists_dominates (hb : SubalgebraSpectrumProperties k) {W W' : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hW' : Desingularization.LogRegularModels.IsNormalVariety W')
    (h1 : ∀ R ∈ W, ∃ R' ∈ W', Desingularization.LogRegularModels.Dominates R R') (h2 : ∀ R ∈ W', ∃ R' ∈ W, Desingularization.LogRegularModels.Dominates R R') : W = W' := by
  have aux : ∀ {W W' : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → (∀ R ∈ W, ∃ R' ∈ W', Desingularization.LogRegularModels.Dominates R R') →
      (∀ R ∈ W', ∃ R' ∈ W, Desingularization.LogRegularModels.Dominates R R') → W ⊆ W' := by
    intro W W' hW h1 h2 R hR
    obtain ⟨R1, hR1, hd1⟩ := h1 R hR
    obtain ⟨R2, hR2, hd2⟩ := h2 R1 hR1
    have hL := isLocalSubalgebra_of_mem_variety hb hW hR
    have h := eq_of_dominates_of_mem_variety hb hW hR hR2 hL (dominates_refl R) (dominates_trans hd1 hd2)
    rw [← h] at hd2
    have : R1 = R := le_antisymm hd1.1 hd2.1
    rw [← this]; exact hR1
  exact Set.Subset.antisymm (aux hW h1 h2) (aux hW' h2 h1)

end Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties
