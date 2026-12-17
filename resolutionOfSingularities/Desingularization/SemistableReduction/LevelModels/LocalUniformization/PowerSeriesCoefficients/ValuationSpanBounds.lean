import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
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

theorem sSup_eq_of_upperBounds_nonneg_iff {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty) (hS0 : ∀ t ∈ S, 0 ≤ t)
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
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem v_zero (w : SeminormPoint vk K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem span_subset (R : Subalgebra vk.integer K) {G : Set K} (hG : G ⊆ R) : span R G ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hG h
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact Subalgebra.mul_mem _ a.2 hx

theorem mem_span_of_mem (R : Subalgebra vk.integer K) {G : Set K} {x : K} (h : x ∈ G) : x ∈ span R G :=
  Submodule.subset_span h

theorem v_le_of_mem_span {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) {G : Set K} (hG : G ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ g ∈ G, w.v g ≤ M) : ∀ x ∈ span R G, w.v x ≤ M := by
  intro x hx
  have hxR := span_subset R hG hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hM x h
  | zero => rw [v_zero]; exact hM0
  | add x y hx' hy' hx hy =>
    have hx1 := span_subset R hG hx'
    have hy1 := span_subset R hG hy'
    exact (w.add x (hw.1 hx1) y (hw.1 hy1)).trans (max_le (hx hx1) (hy hy1))
  | smul a x hx' hx =>
    have hx1 := span_subset R hG hx'
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hw.1 a.2) _ (hw.1 hx1)]
    have ha := (hw.2 a a.2).1
    calc w.v a * w.v x ≤ 1 * M := mul_le_mul ha (hx hx1) (w.nonneg _) zero_le_one
      _ = M := one_mul M

theorem v_mul_le_of_mem_span {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) {G : Set K} (hG : G ⊆ R) {M c : ℝ}
    (hM0 : 0 ≤ M) (hc : 0 ≤ c) (hM : ∀ g ∈ G, w.v g * c ≤ M) : ∀ x ∈ span R G, w.v x * c ≤ M := by
  rcases hc.eq_or_lt with h0 | hpos
  · intro x _; rw [← h0, mul_zero]; exact hM0
  · have h := v_le_of_mem_span hw hG (div_nonneg hM0 hc) (fun g hg => (le_div_iff₀ hpos).2 (hM g hg))
    intro x hx
    exact (le_div_iff₀ hpos).1 (h x hx)

theorem pull_subset (W : ModelSpace vk K) (J : IdealSheaf vk K) (hJ : ∀ R₀ ∈ W, J R₀ ⊆ R₀) (R : Subalgebra vk.integer K) : pullback W J R ⊆ R := by
  apply span_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

theorem idealSheaf_apply_subset (hV : VarietyProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) :
    ∀ R ∈ W, J R ⊆ R := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  rw [hJS R hRA]
  exact span_subset R hSR

theorem isPoint_of_mem (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem pull_congr (W : ModelSpace vk K) {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) : pullback W I = pullback W J := by
  funext R'
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem eq_of_isRestr {i : K →ₐ[k] K'} {u : SeminormPoint vk K'} {w w' : SeminormPoint vk K} (h : CubeTowers.IsRestriction i u w)
    (h' : CubeTowers.IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hR : R = R' := h1.trans h1'.symm
  have hv : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
