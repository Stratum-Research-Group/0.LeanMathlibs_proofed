import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.VariableEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {α σ σ' : Type}

lemma hasCoeffsIn_add {R : Subalgebra vk.integer K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F + G) := fun d => by rw [map_add]; exact R.add_mem (hF d) (hG d)

lemma hasCoeffsIn_mul {R : Subalgebra vk.integer K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]; exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_C {R : Subalgebra vk.integer K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact R.zero_mem

lemma hasCoeffsIn_X {R : Subalgebra vk.integer K} (j : α) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma hasCoeffsIn_rename_inlEmbedding {R : Subalgebra vk.integer K} {A : MvPowerSeries σ K} (hA : HasCoeffsIn (R : Set K) A) :
    HasCoeffsIn (R : Set K) (rename (inlEmbedding σ σ') A) := fun d => by
  classical
  rw [coeff_rename_inlEmbedding]; split_ifs
  · exact hA _
  · exact R.zero_mem

lemma hasCoeffsIn_mono {R₀ R : Subalgebra vk.integer K} (h : R₀ ≤ R) {A : MvPowerSeries α K} (hA : HasCoeffsIn (R₀ : Set K) A) :
    HasCoeffsIn (R : Set K) A := fun d => h (hA d)

lemma isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma exists_mapCoeffsSumSwap_eq_rename_add_C_mul {R₀ R : Subalgebra vk.integer K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f) (T : K)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (A : MvPowerSeries σ K)
    (hA : HasCoeffsIn (R₀ : Set K) A) :
    ∃ H : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) H ∧ killCompl (inlEmbedding σ σ') H = 0 ∧
      mapCoeffsSumSwap q A = rename (inlEmbedding σ σ') A + C T * H := by
  classical
  let H : MvPowerSeries (σ ⊕ σ') K := fun d =>
    if h : (splitExponent d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitExponent d).1) _ h)
  have hH : ∀ d, coeff d H = if h : (splitExponent d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitExponent d).1) _ h) :=
    fun d => rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro d; rw [hH]; split_ifs with h
    · exact R.zero_mem
    · exact (Classical.choose_spec (hq _ (hA (splitExponent d).1) _ h)).1
  · ext x; rw [coeff_killCompl, hH, map_zero]; simp
  · ext d; rw [coeff_mapCoeffsSumSwap, map_add, coeff_rename_inlEmbedding, coeff_C_mul, hH]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, hq0]; simp
    · rw [zero_add]; exact (Classical.choose_spec (hq _ (hA (splitExponent d).1) _ h)).2

lemma eq_of_C_mul_eq_C_mul {T : K} (hT : T ≠ 0) {F G : MvPowerSeries α K} (h : C T * F = C T * G) : F = G := by
  have h1 : C T⁻¹ * C T = (1 : MvPowerSeries α K) := by rw [← map_mul, inv_mul_cancel₀ hT, map_one]
  calc F = C T⁻¹ * (C T * F) := by rw [← mul_assoc, h1, one_mul]
    _ = G := by rw [h, ← mul_assoc, h1, one_mul]

lemma killCompl_inrEmbedding_eq_one_of_mul_eq_one {U : MvPowerSeries σ K} {Ui' : MvPowerSeries (σ ⊕ σ') K} (hU1 : constantCoeff U = 1)
    (h : rename (inlEmbedding σ σ') U * Ui' = 1) : killCompl (inrEmbedding σ σ') Ui' = (1 : MvPowerSeries σ' K) := by
  have := congrArg (killCompl (inrEmbedding σ σ')) h
  rwa [map_mul, map_one, killCompl_inrEmbedding_rename_inlEmbedding, hU1, map_one, one_mul] at this

lemma constantCoeff_subst {β : Type} (c : α → MvPowerSeries β K) (hc : HasSubst c) (hc0 : ∀ s, constantCoeff (c s) = 0)
    (W : MvPowerSeries α K) : constantCoeff (subst c W) = constantCoeff W := by
  have h := constantCoeff_subst_eq_zero hc hc0 (f := W - C (constantCoeff W)) (by simp)
  rw [subst_sub hc, map_sub, sub_eq_zero, subst_C, constantCoeff_C] at h
  exact h

lemma mapCoeffsSumSwap_eq_rename_of_hasCoeffsIn_bot (q : K →+* MvPowerSeries σ' K) (hqk : ∀ c : k, q (algebraMap k K c) = C (algebraMap k K c))
    {w : MvPowerSeries σ K} (hw : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) w) : mapCoeffsSumSwap q w = rename (inlEmbedding σ σ') w := by
  classical
  ext d
  rw [coeff_mapCoeffsSumSwap, coeff_rename_inlEmbedding]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hw (splitExponent d).1)
  rw [← hc, show algebraMap vk.integer K c = algebraMap k K (c : k) from rfl, hqk, coeff_C]

lemma splitExponent_equivMapDomain_sumComm (d : (σ ⊕ σ') →₀ ℕ) :
    splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = ((splitExponent d).2, (splitExponent d).1) := by
  refine Prod.ext ?_ ?_ <;> ext y <;> rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
