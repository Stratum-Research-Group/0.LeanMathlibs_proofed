import Desingularization.SemistableReduction.SeriesFamilies.CubeRestrictionDefs
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem sSup_eq_of_upperBounds_eq {S T : Set ℝ} (h : upperBounds S = upperBounds T) : sSup S = sSup T := by
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · by_cases hb : BddAbove S
      · have hb' : BddAbove T := by
          obtain ⟨M, hM⟩ := hb
          exact ⟨M, h ▸ hM⟩
        have hT' : IsLUB S (sSup T) := by
          unfold IsLUB; rw [h]; exact isLUB_csSup hT hb'
        exact (isLUB_csSup hS hb).unique hT'
      · have hb' : ¬ BddAbove T := by
          rintro ⟨M, hM⟩
          exact hb ⟨M, h.symm ▸ hM⟩
        rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb']
    · exfalso
      rw [Set.not_nonempty_iff_eq_empty] at hT
      obtain ⟨t, ht⟩ := hS
      have : t - 1 ∈ upperBounds S := by rw [h, hT]; simp
      linarith [this ht]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    by_cases hT : T.Nonempty
    · exfalso
      obtain ⟨t, ht⟩ := hT
      have : t - 1 ∈ upperBounds T := by rw [← h, hS]; simp
      linarith [this ht]
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      rw [hS, hT]

theorem sSup_eq_of_nonneg_upperBounds_iff {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty) (hS0 : ∀ t ∈ S, 0 ≤ t)
    (hT0 : ∀ t ∈ T, 0 ≤ t) (h : ∀ M, 0 ≤ M → (M ∈ upperBounds S ↔ M ∈ upperBounds T)) : sSup S = sSup T := by
  apply sSup_eq_of_upperBounds_eq
  ext M
  by_cases hM : 0 ≤ M
  · exact h M hM
  · replace hM := not_le.1 hM
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hT
    constructor
    · intro hu; exfalso; linarith [hu hs, hS0 s hs]
    · intro hu; exfalso; linarith [hu ht, hT0 t ht]

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem v_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset (R : Subalgebra k K) {G : Set K} (hG : G ⊆ R) : Desingularization.LogRegularModels.spanIn R G ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hG h
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact Subalgebra.mul_mem _ a.2 hx

theorem mem_spanIn_of_mem (R : Subalgebra k K) {G : Set K} {x : K} (h : x ∈ G) : x ∈ Desingularization.LogRegularModels.spanIn R G :=
  Submodule.subset_span h

theorem v_le_of_mem_spanIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenter R) {G : Set K} (hG : G ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ g ∈ G, w.v g ≤ M) : ∀ x ∈ Desingularization.LogRegularModels.spanIn R G, w.v x ≤ M := by
  intro x hx
  have hxR := spanIn_subset R hG hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hM x h
  | zero => rw [v_zero]; exact hM0
  | add x y hx' hy' hx hy =>
    have hx1 := spanIn_subset R hG hx'
    have hy1 := spanIn_subset R hG hy'
    exact (w.add x (hw.1 hx1) y (hw.1 hy1)).trans (max_le (hx hx1) (hy hy1))
  | smul a x hx' hx =>
    have hx1 := spanIn_subset R hG hx'
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hw.1 a.2) _ (hw.1 hx1)]
    have ha := (hw.2 a a.2).1
    calc w.v a * w.v x ≤ 1 * M := mul_le_mul ha (hx hx1) (w.nonneg _) zero_le_one
      _ = M := one_mul M

theorem v_mul_le_of_mem_spanIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenter R) {G : Set K} (hG : G ⊆ R) {M c : ℝ}
    (hM0 : 0 ≤ M) (hc : 0 ≤ c) (hM : ∀ g ∈ G, w.v g * c ≤ M) : ∀ x ∈ Desingularization.LogRegularModels.spanIn R G, w.v x * c ≤ M := by
  rcases hc.eq_or_lt with h0 | hpos
  · intro x _; rw [← h0, mul_zero]; exact hM0
  · have h := v_le_of_mem_spanIn hw hG (div_nonneg hM0 hc) (fun g hg => (le_div_iff₀ hpos).2 (hM g hg))
    intro x hx
    exact (le_div_iff₀ hpos).1 (h x hx)

theorem pull_subset (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : ∀ R₀ ∈ W, J R₀ ⊆ R₀) (R : Subalgebra k K) : Desingularization.LogRegularModels.pullback W J R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

theorem subset_of_isIdealSheaf (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    ∀ R ∈ W, J R ⊆ R := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  rw [hJS R hRA]
  exact spanIn_subset R hSR

theorem isPoint_of_mem_variety (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem pull_congr (W : Desingularization.LogRegularModels.Model k K) {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : Desingularization.LogRegularModels.pullback W I = Desingularization.LogRegularModels.pullback W J := by
  funext R'
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem eq_of_isRestriction {i : K →ₐ[k] K'} {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : Cubes.IsRestriction i u w)
    (h' : Cubes.IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hR : R = R' := h1.trans h1'.symm
  have hv : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

end
end Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
