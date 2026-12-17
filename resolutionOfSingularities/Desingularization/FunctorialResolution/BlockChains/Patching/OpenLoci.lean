import Desingularization.SemistableReduction.Patching.OpenLoci
import Desingularization.FunctorialResolution.BlockChains.Patching.PrincipalityFromIdealNorm
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isOpenSubspace_and_top_mem_loci (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R},
      {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R}, {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | pullback F.X b R ⊆ Desingularization.LogRegularModels.pullback F.X a R}],
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts V ∧ ⊤ ∈ V := by
  intro K _ _ j F s a b hs ha hb V hV
  have hW := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs
  have hmv := L.model.var hW
  have hv := hmv.1
  have hqa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs ha
  have hqb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs hb
  rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl
  · obtain ⟨h1, h2, -⟩ := L.resolutionHypotheses_of_logRegularChartProperties.go K j F _ hW
    exact ⟨h1, h2, L.var.top hv, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isLogRegular_boundaryIdeal_top L F⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_setOf_isPrincipalAt L F.G hv hmv.2.1 hqa.1 hqa.2.1
  · obtain ⟨h1, h2⟩ := L.idls.le_open (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hqb.1 hqa.1
    exact ⟨h1, h2 F.G hmv.2.1 hqb.2.1 hqa.2.1, L.var.top hv,
      fun x _ => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_top_of_isCoherentIdeal L hv hqa.1 (L.var.top hv) x⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isOpenSubspace_inter_and_union (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsOpenSubspace V' (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V' →
    (Desingularization.LogRegularModels.IsOpenSubspace (V ∩ V') (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts (V ∩ V')) ∧ Desingularization.LogRegularModels.IsOpenSubspace (V ∪ V') (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts (V ∪ V') := by
  intro K _ _ j F s V V' _ hV hGV hV' hGV'
  refine ⟨⟨L.var.inter hV hV', L.resolutionHypotheses_of_logRegularChartProperties.ii K j F.G V V' hGV hGV'⟩, ⟨Set.union_subset hV.1 hV'.1, ?_⟩, ?_⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hRA, h⟩ := hV.2 R hR
      exact ⟨A, hA, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, h⟩ := hV'.2 R hR
      exact ⟨A, hA, hRA, h.trans Set.subset_union_right⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV R hR
      exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV' R hR
      exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_right⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isOpenSubspace_setOf_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' V}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y} (Desingularization.LogRegularModels.normalizedBlowup F.X s') ∧
      F.G.IsCoveredByInvariantCharts {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y} := by
  intro K _ _ j F s s' V hs hs' hV hGV
  have hmv' := L.model.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs')
  have hv' := hmv'.1
  have hv := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalVariety_normalizedBlowup L F hs
  have hq := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs' hs
  have hpt : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s', BirationalAlgebra.IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := L.var.pt hv' hR
    exact ⟨A, hA, hRA⟩
  have hover : ∀ U ⊆ Desingularization.LogRegularModels.normalizedBlowup F.X s', BirationalAlgebra.LiesOver U F.X := fun U hU R hR => hmv'.2.2.1.1 R (hU hR)
  obtain ⟨hUo, hUG, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_setOf_isPrincipalAt L F.G hv' hmv'.2.1 hq.1 hq.2.1
  have hPU : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s', (∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y) → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R := by
    rintro R hR ⟨y, hy, hd⟩
    have hsub : ({R} : Set (Subalgebra k K)) ⊆ Desingularization.LogRegularModels.normalizedBlowup F.X s' := by
      rintro R' rfl
      exact hR
    have := (L.nbl2.over_iff F.var hs.1 (fun R' hR' => hpt R' (hsub hR')) (hover _ hsub)).2
      (by rintro R' rfl; exact ⟨y, hV.1 hy, hd⟩)
    exact this R rfl
  by_cases hne : ({R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R} : Set (Subalgebra k K)).Nonempty
  · have hvU := L.resolutionHypotheses_of_logRegularChartProperties.ov K _ _ hv' hUo hne
    have hOU : BirationalAlgebra.LiesOver {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R} (Desingularization.LogRegularModels.normalizedBlowup F.X s) :=
      (L.nbl2.over_iff
        (W' := {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' |
          IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R})
        F.var hs.1 (by intro R hR; exact hpt R hR.1)
        (hover _ (by intro R hR; exact hR.1))).1 (by intro R hR; exact hR.2)
    obtain ⟨h1, h2⟩ := L.var.preim hvU hv hOU hV
    have e : {R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R} | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y} =
        {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y} := by
      ext R
      constructor
      · rintro ⟨hR, h⟩
        exact ⟨hR.1, h⟩
      · rintro ⟨hR, h⟩
        exact ⟨⟨hR, hPU R hR h⟩, h⟩
    rw [← e]
    exact ⟨NormalizedBlowup.isOpenSubspace_of_subset h1 (fun R hR => hR.1), h2 F.G hUG hGV⟩
  · have hE : ∀ R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y}, False :=
      fun R hR => hne ⟨R, hR.1, hPU R hR.1 hR.2⟩
    exact ⟨⟨fun R hR => hR.1, fun R hR => (hE R hR).elim⟩, fun R hR => (hE R hR).elim⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isPrincipalAt_of_idealNorm_pow_mul_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a R} {N : ℕ}
    {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → 0 < N → m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R → m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R :=
  fun hs ha hR hN hm₁ hm₂ hn => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isPrincipalAt_of_idealNorm_pow_mul_eq L hs ha hR hN hm₁ hm₂ hn

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.pullback_eq_of_idealNorm_le_of_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R w},
    F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w' ≤ Desingularization.LogRegularModels.idealNorm F.X b w') → w ∈ F.tube {R} → Desingularization.LogRegularModels.idealNorm F.X a w = Desingularization.LogRegularModels.idealNorm F.X b w →
    Desingularization.LogRegularModels.pullback F.X a R = Desingularization.LogRegularModels.pullback F.X b R :=
  fun hs ha hb hR hpb hle hw heq => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.pullback_eq_of_idealNorm_le_of_eq L hs ha hb hR hpb hle hw heq

end Desingularization.SemistableReduction.Cubes
