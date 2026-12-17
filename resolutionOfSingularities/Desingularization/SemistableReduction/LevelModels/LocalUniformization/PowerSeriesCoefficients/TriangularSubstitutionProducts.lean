import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TriangularSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {σ σ' : Type}

theorem isTriangular_X_inl (i : σ) : IsTriangular (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K) (Finsupp.single i 1) 0 := by
  classical
  constructor
  · intro e he
    rw [coeff_X] at he
    split_ifs at he with h
    · subst h; rw [leftExponent_single_inl, rightExponent_single_inl]; exact ⟨le_rfl, by simp⟩
    · exact absurd rfl he
  · intro e he
    rw [coeff_X]
    by_cases h : rightExponent e = 0
    · have : e = Finsupp.single (Sum.inl i) 1 := eq_of_leftExponent_eq_of_rightExponent_eq (by rw [he, leftExponent_single_inl]) (by rw [h, rightExponent_single_inl])
      rw [if_pos this, if_pos h]
    · have : e ≠ Finsupp.single (Sum.inl i) 1 := by rintro rfl; exact h (rightExponent_single_inl _ _)
      rw [if_neg this, if_neg h]

theorem isTriangular_of_coeff_eq_X_inr (g : MvPowerSeries (σ ⊕ σ') K) (j : σ')
    (h1 : ∀ d, leftExponent d = 0 → coeff d g = coeff d (X (Sum.inr j)))
    (h2 : ∀ d, rightExponent d = 0 → coeff d g = 0) : IsTriangular g 0 (Finsupp.single j 1) := by
  classical
  constructor
  · intro e he
    refine ⟨zero_le, ?_⟩
    rw [Finsupp.degree_single]
    have : rightExponent e ≠ 0 := fun h => he (h2 e h)
    have : Finsupp.degree (rightExponent e) ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    omega
  · intro e he
    rw [h1 e he, coeff_X]
    by_cases h : rightExponent e = Finsupp.single j 1
    · rw [if_pos h, if_pos (eq_of_leftExponent_eq_of_rightExponent_eq (by rw [he, leftExponent_single_inr]) (by rw [h, rightExponent_single_inr]))]
    · rw [if_neg h, if_neg]; rintro rfl; exact h (rightExponent_single_inr _ _)

theorem isTriangular_prod_pow_subst (g : σ' → MvPowerSeries (σ ⊕ σ') K)
    (h1 : ∀ j d, leftExponent d = 0 → coeff d (g j) = coeff d (X (Sum.inr j)))
    (h2 : ∀ j d, rightExponent d = 0 → coeff d (g j) = 0) (d : (σ ⊕ σ') →₀ ℕ) :
    IsTriangular (d.prod fun s m => (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g s) ^ m)
      (leftExponent d) (rightExponent d) := by
  classical
  refine Finsupp.induction d ?_ ?_
  · rw [Finsupp.prod_zero_index, leftExponent_zero, rightExponent_zero]; exact isTriangular_one
  · intro s m d' _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s m => (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g s) ^ m) (pow_zero _), leftExponent_add, rightExponent_add]
    refine IsTriangular.mul ?_ ih
    cases s with
    | inl i =>
      have := (isTriangular_X_inl (K := K) (σ' := σ') i).pow m
      rw [leftExponent_single_inl, rightExponent_single_inl]; simpa [Finsupp.smul_single] using this
    | inr j =>
      have := (isTriangular_of_coeff_eq_X_inr (g j) j (h1 j) (h2 j)).pow m
      rw [leftExponent_single_inr, rightExponent_single_inr]; simpa [Finsupp.smul_single] using this

theorem coeff_mem_span_of_coeff_subst_mem_span [Finite σ] [Finite σ'] {R : Subalgebra vk.integer K} {S : Set K}
    (g : σ' → MvPowerSeries (σ ⊕ σ') K) (hgR : ∀ j, HasCoeffsIn (R : Set K) (g j))
    (h1 : ∀ j d, leftExponent d = 0 → coeff d (g j) = coeff d (X (Sum.inr j)))
    (h2 : ∀ j d, rightExponent d = 0 → coeff d (g j) = 0) (F : MvPowerSeries (σ ⊕ σ') K) (n : ℕ)
    (h : ∀ d, Finsupp.degree (rightExponent d) ≤ n →
      coeff d (subst (Sum.elim (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') K)) g) F) ∈ span R S) :
    ∀ d, Finsupp.degree (rightExponent d) ≤ n → coeff d F ∈ span R S := by
  classical
  set c : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun i => X (Sum.inl i)) g with hc
  have hc0 : ∀ s, constantCoeff (c s) = 0 := by
    rintro (i | j)
    · simp [c]
    · simp only [c, Sum.elim_inr]; rw [← coeff_zero_eq_constantCoeff_apply]; exact h2 j 0 (by simp)
  have hS : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hcR : ∀ d : (σ ⊕ σ') →₀ ℕ, HasCoeffsIn (R : Set K) (d.prod fun s m => c s ^ m) := by
    intro d
    apply Finset.prod_induction _ (fun H => HasCoeffsIn (R : Set K) H) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one
    intro s _
    apply hasCoeffsIn_pow
    rcases s with i | j
    · intro e; simp only [c, Sum.elim_inl]; rw [coeff_X]; split_ifs; exacts [R.one_mem, R.zero_mem]
    · exact hgR j
  suffices H : ∀ N e, Finsupp.degree (leftExponent e) = N → Finsupp.degree (rightExponent e) ≤ n → coeff e F ∈ span R S from
    fun e he => H _ e rfl he
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro e hN hn
  have h0 := h e hn
  rw [coeff_subst hS] at h0
  have hfin : (Function.support fun d => coeff d F • coeff e (d.prod fun s m => c s ^ m)).Finite :=
    coeff_subst_finite hS F e
  rw [finsum_eq_sum_of_support_subset _ (s := insert e hfin.toFinset) (fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx))),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)] at h0
  have he1 : coeff e (e.prod fun s m => c s ^ m) = 1 := by
    rw [(isTriangular_prod_pow_subst g h1 h2 e).2 e rfl, if_pos rfl]
  rw [he1, smul_eq_mul, mul_one] at h0
  have hrest : ∑ d ∈ (insert e hfin.toFinset).erase e,
      coeff d F • coeff e (d.prod fun s m => c s ^ m) ∈ span R S := by
    refine sum_mem_span _ _ (fun d hd => ?_)
    have hde : d ≠ e := Finset.ne_of_mem_erase hd
    by_cases hr : coeff e (d.prod fun s m => c s ^ m) = 0
    · rw [hr, smul_zero]; exact zero_mem_span
    · have t := isTriangular_prod_pow_subst g h1 h2 d
      obtain ⟨hle, hdeg⟩ := t.1 e hr
      have hne : leftExponent d ≠ leftExponent e := by
        intro hpa
        have := t.2 e hpa.symm
        rw [this] at hr
        split_ifs at hr with hb
        · exact hde (eq_of_leftExponent_eq_of_rightExponent_eq hpa hb.symm)
        · exact hr rfl
      rw [smul_eq_mul]
      exact mul_mem_span_right (ih _ (by rw [← hN]; exact degree_lt_of_le_of_ne hle hne) d rfl (hdeg.trans hn)) (hcR d e)
  have := sub_mem_span h0 hrest
  simpa using this
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
