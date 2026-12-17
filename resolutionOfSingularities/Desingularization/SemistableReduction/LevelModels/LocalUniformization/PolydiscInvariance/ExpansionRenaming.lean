import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedValuationExists
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {α β : Type}

noncomputable def renameInl (F : MvPowerSeries α K) : MvPowerSeries (α ⊕ β) K := rename (Function.Embedding.inl : α ↪ α ⊕ β) F

noncomputable def renameInr (F : MvPowerSeries β K) : MvPowerSeries (α ⊕ β) K := rename (Function.Embedding.inr : β ↪ α ⊕ β) F

open Classical in
lemma coeff_renameInl (F : MvPowerSeries α K) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (renameInl (β := β) F) = if b = 0 then coeff a F else 0 := by
  classical
  unfold renameInl
  split_ifs with hb
  · subst hb
    have : Finsupp.sumFinsuppEquivProdFinsupp.symm (a, (0 : β →₀ ℕ)) = Finsupp.embDomain (Function.Embedding.inl : α ↪ α ⊕ β) a := by
      ext (j | j)
      · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl]; exact (Finsupp.embDomain_apply_self (Function.Embedding.inl : α ↪ α ⊕ β) a j).symm
      · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.embDomain_notin_range]
        · rfl
        · rintro ⟨i, hi⟩; cases hi
    rw [this]; exact coeff_embDomain_rename _ F a
  · refine coeff_rename_eq_zero _ F ?_
    rintro ⟨d, hd⟩
    apply hb; ext j
    have := DFunLike.congr_fun hd (Sum.inr j)
    rw [Finsupp.mapDomain_notin_range] at this
    · simpa using this.symm
    · rintro ⟨i, hi⟩; cases hi

open Classical in
lemma coeff_renameInr (F : MvPowerSeries β K) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (renameInr (α := α) F) = if a = 0 then coeff b F else 0 := by
  classical
  unfold renameInr
  split_ifs with ha
  · subst ha
    have : Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : α →₀ ℕ), b) = Finsupp.embDomain (Function.Embedding.inr : β ↪ α ⊕ β) b := by
      ext (j | j)
      · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.embDomain_notin_range]
        · rfl
        · rintro ⟨i, hi⟩; cases hi
      · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]; exact (Finsupp.embDomain_apply_self (Function.Embedding.inr : β ↪ α ⊕ β) b j).symm
    rw [this]; exact coeff_embDomain_rename _ F b
  · refine coeff_rename_eq_zero _ F ?_
    rintro ⟨d, hd⟩
    apply ha; ext j
    have := DFunLike.congr_fun hd (Sum.inl j)
    rw [Finsupp.mapDomain_notin_range] at this
    · simpa using this.symm
    · rintro ⟨i, hi⟩; cases hi

lemma radiusPow_sumElim (ρ : α → ℝ) (ρ' : β → ℝ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    radiusPow (Sum.elim ρ ρ') (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) = radiusPow ρ a * radiusPow ρ' b := by
  show (a.sumElim b).prod _ = _
  rw [Finsupp.prod_sumElim]; rfl

lemma radiusPow_one (b : β →₀ ℕ) : radiusPow (fun _ : β => (1 : ℝ)) b = 1 := by simp [radiusPow]

lemma composeExpansions_eq_renameInl_of_eq_C (τ₁ : PowerSeriesHom vk K α) (τ₂ : K → MvPowerSeries β K) (f g : K) (h2 : τ₂ f = C g) :
    composeExpansions τ₁ τ₂ f = renameInl (τ₁ g) := by
  classical
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_composeExpansions, coeff_renameInl, h2, coeff_C]
  split_ifs <;> simp

lemma composeExpansions_eq_renameInr (τ₁ : K → MvPowerSeries α K) (τ₂ : K → MvPowerSeries β K) (f : K)
    (h1 : ∀ d, τ₁ (coeff d (τ₂ f)) = C (coeff d (τ₂ f))) : composeExpansions τ₁ τ₂ f = renameInr (τ₂ f) := by
  classical
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_composeExpansions, coeff_renameInr, h1, coeff_C]

lemma composeExpansions_of_eq_C_add_X (τ₁ : PowerSeriesHom vk K α) (τ₂ : K → MvPowerSeries β K) (f : K) (i : β) (h2 : τ₂ f = C f + X i) :
    composeExpansions τ₁ τ₂ f = renameInl (τ₁ f) + X (Sum.inr i) := by
  classical
  have hs : (Finsupp.single i 1 : β →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_composeExpansions, map_add, coeff_renameInl, h2, coeff_X]
  simp only [sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff]
  by_cases hb : b = 0
  · subst hb; simp [coeff_C, coeff_X, Ne.symm hs]
  · by_cases hb' : b = Finsupp.single i 1
    · subst hb'; simp [hs, coeff_C, coeff_X, coeff_one]
    · simp [hb, hb', coeff_C, coeff_X]

lemma isBoundedOnPolydisc_schwarz {w : SeminormPoint vk K} {μ m' t : ℝ} (hm : 0 < m') (hmμ : m' ≤ μ) {F : MvPowerSeries (α ⊕ β) K}
    (hF : IsBoundedOnPolydisc w (Sum.elim (fun _ => μ) (fun _ => 1)) F t) (hv : ∀ b, coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, b)) F = 0) :
    IsBoundedOnPolydisc w (Sum.elim (fun _ => m') (fun _ => 1)) F (t * (m' / μ)) := by
  have hμ : 0 < μ := lt_of_lt_of_le hm hmμ
  have hs0 : 0 ≤ m' / μ := div_nonneg hm.le hμ.le
  have hs1 : m' / μ ≤ 1 := (div_le_one hμ).2 hmμ
  refine ⟨hF.1, fun d => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  have ht := hF.2 (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
  rw [radiusPow_sumElim, radiusPow_const, radiusPow_one] at ht ⊢
  by_cases ha : a = 0
  · subst ha; rw [hv, toFun_zero]; simp only [zero_mul]
    have t0 : 0 ≤ t := le_trans (mul_nonneg (w.nonneg _) (radiusPow_nonneg (fun j => by cases j <;> simp [hμ.le]) _)) (hF.2 0)
    exact mul_nonneg t0 hs0
  · have hd : Finsupp.degree a ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    have e : m' ^ Finsupp.degree a = μ ^ Finsupp.degree a * (m' / μ) ^ Finsupp.degree a := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    calc w.v (coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) F) * (μ ^ Finsupp.degree a * (m' / μ) ^ Finsupp.degree a * 1)
        = (w.v (coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) F) * (μ ^ Finsupp.degree a * 1)) * (m' / μ) ^ Finsupp.degree a := by ring
      _ ≤ t * (m' / μ) ^ Finsupp.degree a := by gcongr
      _ ≤ t * (m' / μ) := by
          have t0 : 0 ≤ t := le_trans (mul_nonneg (w.nonneg _) (by positivity)) ht
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0 hs1 hd) t0

lemma toFun_coeff_mul_pow_degree_le_div {w : SeminormPoint vk K} {μ μ₁ : ℝ} (hμ : 0 ≤ μ) (hμ₁ : 0 < μ₁) (hle : μ ≤ μ₁) {F : MvPowerSeries α K}
    (hF : IsBoundedOnPolydisc w (fun _ => μ₁) F 1) (d : α →₀ ℕ) (hd : d ≠ 0) : w.v (coeff d F) * μ ^ Finsupp.degree d ≤ μ / μ₁ := by
  have hs0 : 0 ≤ μ / μ₁ := div_nonneg hμ hμ₁.le
  have hs1 : μ / μ₁ ≤ 1 := (div_le_one hμ₁).2 hle
  have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  have e : μ ^ Finsupp.degree d = μ₁ ^ Finsupp.degree d * (μ / μ₁) ^ Finsupp.degree d := by
    rw [← mul_pow]; congr 1; field_simp
  have h1 := hF.2 d
  rw [radiusPow_const] at h1
  rw [e, ← mul_assoc]
  calc w.v (coeff d F) * μ₁ ^ Finsupp.degree d * (μ / μ₁) ^ Finsupp.degree d ≤ 1 * (μ / μ₁) ^ Finsupp.degree d := by
        gcongr
    _ ≤ μ / μ₁ := by rw [one_mul]; exact pow_le_of_le_one hs0 hs1 hdeg

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
