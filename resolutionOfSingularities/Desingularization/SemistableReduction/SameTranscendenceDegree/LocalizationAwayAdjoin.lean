import Desingularization.SemistableReduction.SameTranscendenceDegree.CoeffsValuationLtOne
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

namespace RootCountBounds

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def localizationAwayAdjoin (B : Subalgebra k Ω) (ζ : Ω) : Subalgebra k Ω where
  carrier := {g | ∃ (L : ℕ) (Q : Polynomial B), g * ζ ^ L = aeval ζ Q}
  mul_mem' := by
    rintro a b ⟨L, Q, h⟩ ⟨L', Q', h'⟩
    exact ⟨L + L', Q * Q', by rw [map_mul, ← h, ← h', pow_add]; ring⟩
  add_mem' := by
    rintro a b ⟨L, Q, h⟩ ⟨L', Q', h'⟩
    exact ⟨L + L', Q * X ^ L' + Q' * X ^ L, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, ← h, ← h', pow_add]; ring⟩
  algebraMap_mem' c := ⟨0, C (algebraMap k B c), by rw [pow_zero, mul_one, aeval_C]; rfl⟩

theorem mem_localizationAwayAdjoin_of_mem {B : Subalgebra k Ω} {ζ b : Ω} (hb : b ∈ B) : b ∈ localizationAwayAdjoin B ζ :=
  ⟨0, C ⟨b, hb⟩, by rw [pow_zero, mul_one, aeval_C]; rfl⟩

theorem mem_localizationAwayAdjoin_of_mem_sup_adjoin (S₀ : Subalgebra k Ω) {r : ℕ} (x' : Fin r → Ω) {ζ g : Ω} (hζ : ζ ≠ 0)
    (hg : g ∈ S₀ ⊔ Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x')))) :
    g ∈ localizationAwayAdjoin (S₀ ⊔ Algebra.adjoin k (Set.range x')) ζ := by
  refine (sup_le (fun b hb => mem_localizationAwayAdjoin_of_mem ((le_sup_left :
    S₀ ≤ S₀ ⊔ Algebra.adjoin k (Set.range x')) hb)) (Algebra.adjoin_le ?_) :
    S₀ ⊔ Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x'))) ≤ _) hg
  rintro a (rfl | rfl | ⟨i, rfl⟩)
  · exact ⟨0, X, by simp⟩
  · exact ⟨1, 1, by simp [hζ]⟩
  · exact mem_localizationAwayAdjoin_of_mem ((le_sup_right : Algebra.adjoin k (Set.range x') ≤ S₀ ⊔ _)
      (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem exists_laurentMonomial_eq_prod_mul_of_pos {r : ℕ} (x' : Fin r → Ω) (hx : ∀ i, x' i ≠ 0) {α : Fin r → ℤ} (hα : ∀ i, 0 < α i) :
    ∃ z ∈ Algebra.adjoin k (Set.range x'), laurentMonomial x' α = (∏ i, x' i) * z := by
  refine ⟨∏ i, x' i ^ (α i - 1).toNat,
    prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _, ?_⟩
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : α i = 1 + ((α i - 1).toNat : ℤ) := by
    have := hα i
    omega
  conv_lhs => rw [h, zpow_add₀ (hx i), zpow_one, zpow_natCast]

theorem exists_eq_mul_zpow_add_prod_mul_add_prod_pow_mul {S₀ Rp D : Subalgebra k Ω} {r : ℕ} {x' : Fin r → Ω} {ζ v c : Ω} {α : Fin r → ℤ} {β : ℤ}
    {N j j₀ e : ℕ} (hS : S₀ ≤ D) (hDR : D ≤ Rp) (hz : ζ ^ β ∈ D)
    (hxD : Algebra.adjoin k (Set.range x') ≤ D) (hx : ∀ i, x' i ≠ 0)
    (hc : c = v * (laurentMonomial x' α * ζ ^ β))
    (hcase : (∀ i, 0 < α i) ∨ (α = 0 ∧ (j : ℤ) - j₀ = e * β))
    (hv : ∃ f₀ ∈ S₀, ∃ P ∈ D, ∃ s ∈ Rp, v = f₀ + (∏ i, x' i) * P + (∏ i, x' i) ^ N * s) :
    ∃ f, f ∈ S₀ ∧ ∃ β' : ℤ, ∃ P, P ∈ D ∧ ∃ s, s ∈ Rp ∧
      c = f * ζ ^ β' + (∏ i, x' i) * P + (∏ i, x' i) ^ N * s ∧ (f = 0 ∨ (j : ℤ) - j₀ = e * β') := by
  obtain ⟨f₀, hf₀, P, hP, s, hs, rfl⟩ := hv
  have hμ : (∏ i, x' i) ∈ D := prod_mem fun i _ => hxD (Algebra.subset_adjoin ⟨i, rfl⟩)
  rcases hcase with hα | ⟨rfl, hj⟩
  · obtain ⟨z, hz', hzm⟩ := exists_laurentMonomial_eq_prod_mul_of_pos (k := k) x' hx hα
    have hzD := hxD hz'
    refine ⟨0, S₀.zero_mem, 0, (f₀ + (∏ i, x' i) * P) * z * ζ ^ β,
      mul_mem (mul_mem (add_mem (hS hf₀) (mul_mem hμ hP)) hzD) hz,
      (∏ i, x' i) * s * z * ζ ^ β,
      mul_mem (mul_mem (mul_mem (hDR hμ) hs) (hDR hzD)) (hDR hz), ?_, Or.inl rfl⟩
    rw [hc, hzm]
    ring
  · refine ⟨f₀, hf₀, β, P * ζ ^ β, mul_mem hP hz, s * ζ ^ β, mul_mem hs (hDR hz), ?_, Or.inr hj⟩
    have h1 : laurentMonomial x' (0 : Fin r → ℤ) = 1 := by simp [laurentMonomial]
    rw [hc, h1]
    ring

theorem valuation_prod_lt_one {w : Valuation Ω ℝ≥0} {r : ℕ} (hr : 0 < r) {x' : Fin r → Ω}
    (hx : ∀ i, w (x' i) < 1) : w (∏ i, x' i) < 1 := by
  let i₀ : Fin r := ⟨0, hr⟩
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h1 : ∏ i ∈ Finset.univ.erase i₀, w (x' i) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => (hx i).le
  calc w (x' i₀) * ∏ i ∈ Finset.univ.erase i₀, w (x' i) ≤ w (x' i₀) * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hx i₀

end RootCountBounds
end Desingularization.SemistableReduction.GoodCharts
