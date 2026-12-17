import Desingularization.SemistableReduction.ValuedFields.Charts.PerronKernel
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.DenseValueGroup
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement Desingularization.SemistableReduction.RegularModels.ValuationCharts.PerronKernel

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def openSubset {r : ℕ} (u : Ω) (x : Fin r → Ω) : Option (Fin r) → Ω := fun o => o.elim u x

def morphism {r : ℕ} (p : (Fin r → ℤ) × ℤ) : Option (Fin r) → ℤ := fun o => o.elim p.2 p.1

theorem mono {r : ℕ} (u : Ω) (x : Fin r → Ω) (v : Option (Fin r) → ℤ) :
    Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) v = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x (fun i => v (some i)) * u ^ v none := by
  simp only [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial, Fintype.prod_option, openSubset, Option.elim]
  rw [mul_comm]

theorem mono_of_isAlgClosedNontrivialCountableValued {r : ℕ} (u : Ω) (x : Fin r → Ω) (p : (Fin r → ℤ) × ℤ) :
    Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) (morphism p) = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x p.1 * u ^ p.2 := by
  rw [mono]; rfl

theorem valuation_mono {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a) = ∏ i, w (u i) ^ a i := by
  simp [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial, map_prod, map_zpow₀]

theorem ker_eq_zero {r : ℕ} {u : Ω} {x : Fin r → Ω} (hx : Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w x) (v : Option (Fin r) → ℤ)
    (h1 : ∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) v) = w (algebraMap k Ω γ)) (h0 : v none = 0) : v = 0 := by
  obtain ⟨γ, hγ, h1⟩ := h1
  rw [mono, h0, zpow_zero, mul_one, valuation_mono] at h1
  have := hx.2 _ γ hγ (by rw [Valuation.comap_apply]; exact h1)
  funext o
  cases o with
  | none => exact h0
  | some i => exact congrFun this i

theorem dense_of_isAlgClosedNontrivialCountableValued (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) :
    ∃ γ : k, γ ≠ 0 ∧ a < w (algebraMap k Ω γ) ∧ w (algebraMap k Ω γ) < b := by
  haveI : IsAlgClosed k := hG.1
  obtain ⟨t, ht0, ht1⟩ := hG.2.1
  obtain ⟨t0, h0, h1⟩ : ∃ t0 : k, 0 < w (algebraMap k Ω t0) ∧ w (algebraMap k Ω t0) < 1 := by
    rw [Valuation.comap_apply] at ht0 ht1
    rcases lt_or_gt_of_ne ht1 with h | h
    · exact ⟨t, pos_iff_ne_zero.2 ht0, h⟩
    · refine ⟨t⁻¹, ?_, ?_⟩
      · rw [map_inv₀, map_inv₀]; exact inv_pos.2 (pos_iff_ne_zero.2 ht0)
      · rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  have hD := valuation_denseRange (k := k) (w := w) h0 h1
  have hb : 0 < b := ha.trans hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hb) h1
  have hT0 : 0 < w (algebraMap k Ω t0) ^ n := pow_pos h0 n
  have hbT : b * w (algebraMap k Ω t0) ^ n ≤ 1 := by
    have := mul_lt_mul_of_pos_left hn hb
    rw [mul_inv_cancel₀ hb.ne'] at this
    exact this.le
  obtain ⟨γ, hγ, h2, h3⟩ := hD (a * w (algebraMap k Ω t0) ^ n) (b * w (algebraMap k Ω t0) ^ n)
    (mul_pos ha hT0) (mul_lt_mul_of_pos_right hab hT0) hbT
  have ht0ne : t0 ≠ 0 := by rintro rfl; simp at h0
  refine ⟨γ / t0 ^ n, div_ne_zero hγ (pow_ne_zero _ ht0ne), ?_, ?_⟩
  · simp only [map_div₀, map_pow]; rw [lt_div_iff₀ hT0]; exact h2
  · simp only [map_div₀, map_pow]; rw [div_lt_iff₀ hT0]; exact h3

theorem valuationIndependent_smul {m : ℕ} {X : Fin m → Ω} (hX : Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w X) {κ : Fin m → k} (hκ : ∀ j, κ j ≠ 0) :
    Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w (fun j => algebraMap k Ω (κ j) * X j) := by
  refine ⟨fun j => mul_ne_zero ((_root_.map_ne_zero _).2 (hκ j)) (hX.1 j), fun a γ hγ h => ?_⟩
  rw [Valuation.comap_apply] at h
  have hne : ∏ j, κ j ^ a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hκ j)
  refine hX.2 a (γ / ∏ j, κ j ^ a j) (div_ne_zero hγ hne) ?_
  have hsplit : ∏ j, w (algebraMap k Ω (κ j) * X j) ^ a j =
      w (algebraMap k Ω (∏ j, κ j ^ a j)) * ∏ j, w (X j) ^ a j := by
    simp only [map_mul, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]
  have hP : w (algebraMap k Ω (∏ j, κ j ^ a j)) ≠ 0 := (Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hne)
  rw [Valuation.comap_apply, map_div₀, map_div₀, ← h, hsplit, mul_div_cancel_left₀ _ hP]

theorem mem_of_isAlgClosedNontrivialCountableValued {r : ℕ} {π' : k} {x0' : Ω} {x' : Fin r → Ω} (hx' : ∀ i, x' i ≠ 0) (hπ' : π' ≠ 0)
    (hprod : x0' * ∏ i, x' i = algebraMap k Ω π') {s : ℝ≥0} (hs0 : s ≤ w x0') (hs : ∀ i, s ≤ w (x' i))
    {γ ϖ : k} (hϖ : ϖ ≠ 0) (α : Fin r → ℤ)
    (hlt : w (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α) < w (algebraMap k Ω ϖ) * s ^ monomialDegree α) :
    ∃ g ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g := by
  set N := Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.negPart α with hN
  have hna : ∀ i, 0 ≤ α i + N := by
    intro i
    have h1 : (-α i).toNat ≤ N :=
      Finset.single_le_sum (f := fun j => (-α j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (-α i)
    omega
  have key : ∀ i, x' i ^ α i * x' i ^ N = x' i ^ (α i + N).toNat := by
    intro i
    rw [← zpow_natCast (x' i) N, ← zpow_add₀ (hx' i), ← zpow_natCast, Int.toNat_of_nonneg (hna i)]
  have hPn : ∏ i, x' i ^ (α i + N).toNat = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * (∏ i, x' i) ^ N := by
    rw [← Finset.prod_pow, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (key i).symm
  have hg0eq : x0' ^ N * ∏ i, x' i ^ (α i + N).toNat = algebraMap k Ω (π' ^ N) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α := by
    rw [hPn, map_pow, ← hprod]; ring
  have hϖ' : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 hϖ
  have hπ'' : algebraMap k Ω π' ≠ 0 := (_root_.map_ne_zero _).2 hπ'
  set c : k := γ / (ϖ * π' ^ N) with hc
  have heq : algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α =
      algebraMap k Ω ϖ * (algebraMap k Ω c * (x0' ^ N * ∏ i, x' i ^ (α i + N).toNat)) := by
    rw [hg0eq, hc, map_div₀, map_mul, map_pow]
    first | (field_simp; done) | (field_simp; ring)
  have hglow : s ^ monomialDegree α ≤ w (x0' ^ N * ∏ i, x' i ^ (α i + N).toNat) := by
    rw [map_mul, map_pow, map_prod, monomialDegree, ← hN, pow_add]
    simp only [map_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul (pow_le_pow_left₀ zero_le hs0 _)
      (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => pow_le_pow_left₀ zero_le (hs i) _) zero_le zero_le
  have hc1 : w (algebraMap k Ω c) ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have : w (algebraMap k Ω ϖ) * s ^ monomialDegree α ≤ w (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α) := by
      rw [heq, map_mul, map_mul]
      calc w (algebraMap k Ω ϖ) * s ^ monomialDegree α
          ≤ w (algebraMap k Ω ϖ) * w (x0' ^ N * ∏ i, x' i ^ (α i + N).toNat) := mul_le_mul_of_nonneg_left hglow zero_le
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le hcon.le) zero_le
    exact absurd hlt (not_lt.2 this)
  have hx0T : x0' ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x' := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxT : ∀ i, x' i ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x' := fun i =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact ⟨_, mul_mem (Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin.algebraMap_mem_of_le _ hc1) (mul_mem (pow_mem hx0T _) (prod_mem fun i _ => pow_mem (hxT i) _)), heq⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity
