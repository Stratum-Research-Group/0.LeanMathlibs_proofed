import Desingularization.SemistableReduction.SameTranscendenceDegree.ValueOutsideGroupPrinciples
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace RootCountBounds

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def CoeffsValLtOne (F : Polynomial Ω) : Prop := ∀ i, w (F.coeff i) < 1

variable {w}

theorem CoeffsValLtOne.add {F G : Polynomial Ω} (hF : CoeffsValLtOne w F) (hG : CoeffsValLtOne w G) : CoeffsValLtOne w (F + G) := fun i => by
  rw [coeff_add]; exact w.map_add_lt (hF i) (hG i)

theorem CoeffsValLtOne.sum {ι : Type*} (s : Finset ι) {F : ι → Polynomial Ω} (h : ∀ i ∈ s, CoeffsValLtOne w (F i)) :
    CoeffsValLtOne w (∑ i ∈ s, F i) := fun n => by
  rw [finsetSum_coeff]
  exact w.map_sum_lt one_ne_zero fun i hi => h i hi n

theorem coeffsValLtOne_C_mul_X_pow {a : Ω} (ha : w a < 1) (n : ℕ) : CoeffsValLtOne w (C a * X ^ n) := fun i => by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact ha
  · simp

theorem CoeffsValLtOne.X_pow_mul {F : Polynomial Ω} (hF : CoeffsValLtOne w F) (n : ℕ) : CoeffsValLtOne w (X ^ n * F) := fun i => by
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hF _
  · simp

theorem CoeffsValLtOne.expand {F : Polynomial Ω} (hF : CoeffsValLtOne w F) {e : ℕ} (he : 0 < e) : CoeffsValLtOne w (Polynomial.expand Ω e F) := fun i => by
  rw [coeff_expand he]
  split_ifs
  · exact hF _
  · simp

theorem CoeffsValLtOne.comp_C_mul_X {F : Polynomial Ω} (hF : CoeffsValLtOne w F) {a : Ω} (ha : w a = 1) : CoeffsValLtOne w (F.comp (C a * X)) :=
  fun i => by
    rw [comp_C_mul_X_coeff, map_mul, map_pow, ha, one_pow, mul_one]
    exact hF i

theorem rootCount_comp_C_mul_X (F : Polynomial Ω) {a : Ω} (ha : a ≠ 0) :
    rootCount (F.comp (C a * X)) (fun τ => w (1 - τ) < 1) = rootCount F (fun τ => w (a - τ) < w a) := by
  have h0 : w a ≠ 0 := (w.ne_zero_iff).2 ha
  have hr : (F.comp (C a * X)).roots = F.roots.map (fun x => a⁻¹ * x) := by
    have := roots_comp_C_mul_X_add_C F a 0 (isUnit_iff_ne_zero.2 ha)
    simpa using this
  unfold rootCount
  rw [hr, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun τ _ => ?_
  have h1 : 1 - a⁻¹ * τ = a⁻¹ * (a - τ) := by field_simp
  simp only [Function.comp, h1, map_mul, map_inv₀]
  rw [inv_mul_lt_iff₀ (pos_iff_ne_zero.2 h0), mul_one]

theorem rootCount_C_mul (F : Polynomial Ω) {b : Ω} (hb : b ≠ 0) (P : Ω → Prop) : rootCount (C b * F) P = rootCount F P := by
  unfold rootCount
  rw [roots_C_mul _ hb]

theorem mul_rootCount_le_rootCount_of_coeffsValLtOne_sub {p : ℕ} (hC : RootCountResidueClassExpand Ω w p) (φ ψ : Polynomial Ω) {u M ζ : Ω} {e j₀ L : ℕ} (hpe : p ∣ e)
    (he : 0 < e) (hζ : w ζ = 1) (hu : u ≠ 0) (hM : M ≠ 0)
    (hc : ∀ j, w (φ.coeff j * u ^ j / M) ≤ 1) (hj : w (φ.coeff j₀ * u ^ j₀ / M) = 1)
    (hψ : ∀ n, w (ψ.coeff n) ≤ 1)
    (hD : CoeffsValLtOne w (X ^ j₀ * Polynomial.expand Ω e (ψ.comp (C ζ * X)) -
      C (ζ ^ L) * X ^ (e * L) * (C M⁻¹ * φ.comp (C u * X)))) :
    ψ ≠ 0 ∧ p * rootCount ψ (fun τ => w (ζ - τ) < 1) ≤ rootCount φ (fun τ => w (u - τ) < w u) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have hcf : ∀ j, (C M⁻¹ * φ.comp (C u * X)).coeff j = φ.coeff j * u ^ j / M := fun j => by
    rw [coeff_C_mul, comp_C_mul_X_coeff]
    field_simp
  obtain ⟨hQ, hn⟩ := hC (C M⁻¹ * φ.comp (C u * X)) (ψ.comp (C ζ * X)) (ζ ^ L) e j₀ (e * L) hpe he
    (by rw [map_pow, hζ, one_pow]) (fun i => by rw [hcf]; exact hc i)
    (fun i => by
      rw [comp_C_mul_X_coeff, map_mul, map_pow, hζ, one_pow, mul_one]
      exact hψ i)
    ⟨j₀, by rw [hcf]; exact hj⟩ hD
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp at hQ
  · rw [rootCount_C_mul _ (inv_ne_zero hM), rootCount_comp_C_mul_X _ hu, rootCount_comp_C_mul_X _ hζ0, hζ] at hn
    exact hn

theorem coeffsValLtOne_C_mul_X_pow_sub_C_mul_X_pow {c f ζ : Ω} {β : ℤ} {e j j₀ L n : ℕ} (hζ : w ζ = 1) (hζ0 : ζ ≠ 0)
    (hn : (n : ℤ) = L + β) (hcl : w (c - f * ζ ^ β) < 1)
    (hd : f = 0 ∨ (j : ℤ) - j₀ = e * β) :
    CoeffsValLtOne w (C (f * ζ ^ n) * X ^ (j₀ + n * e) - C (ζ ^ L * c) * X ^ (e * L + j)) := by
  have hzL : w (ζ ^ L) = 1 := by rw [map_pow, hζ, one_pow]
  rcases hd with rfl | hd
  · have h1 : w (ζ ^ L * c) < 1 := by
      rw [map_mul, hzL, one_mul]
      simpa using hcl
    have := coeffsValLtOne_C_mul_X_pow h1 (e * L + j)
    intro i
    simpa [coeff_C_mul_X_pow] using this i
  · have he : j₀ + n * e = e * L + j := by
      zify
      rw [hn]
      linear_combination (-1 : ℤ) * hd
    rw [he, ← sub_mul, ← C_sub]
    refine coeffsValLtOne_C_mul_X_pow ?_ _
    have h2 : f * ζ ^ n - ζ ^ L * c = -(ζ ^ L * (c - f * ζ ^ β)) := by
      have : ζ ^ n = ζ ^ L * ζ ^ β := by
        rw [← zpow_natCast ζ n, hn, zpow_add₀ hζ0, zpow_natCast]
      rw [this]
      ring
    rw [h2, Valuation.map_neg, map_mul, hzL, one_mul]
    exact hcl

theorem coeffsValLtOne_X_pow_mul_expand_comp_sub (φ G : Polynomial Ω) {u M ζ : Ω} {e j₀ L : ℕ} (f : ℕ → Ω) (β : ℕ → ℤ) (n : ℕ → ℕ)
    (he : 0 < e) (hζ : w ζ = 1) (hζ0 : ζ ≠ 0) (hG : CoeffsValLtOne w G)
    (hn : ∀ j ∈ φ.support, (n j : ℤ) = L + β j)
    (hcl : ∀ j ∈ φ.support, w (φ.coeff j * u ^ j / M - f j * ζ ^ β j) < 1)
    (hd : ∀ j ∈ φ.support, f j = 0 ∨ (j : ℤ) - j₀ = e * β j) :
    CoeffsValLtOne w (X ^ j₀ * Polynomial.expand Ω e
        ((∑ j ∈ φ.support, C (f j) * X ^ n j + G).comp (C ζ * X)) -
      C (ζ ^ L) * X ^ (e * L) * (C M⁻¹ * φ.comp (C u * X))) := by
  have hP : C M⁻¹ * φ.comp (C u * X) = ∑ j ∈ φ.support, C (φ.coeff j * u ^ j / M) * X ^ j := by
    ext i
    rw [coeff_C_mul, comp_C_mul_X_coeff, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hi
    · field_simp
    · simp [notMem_support_iff.1 hi]
  have hE : X ^ j₀ * Polynomial.expand Ω e
        ((∑ j ∈ φ.support, C (f j) * X ^ n j + G).comp (C ζ * X)) =
      ∑ j ∈ φ.support, C (f j * ζ ^ n j) * X ^ (j₀ + n j * e) +
        X ^ j₀ * Polynomial.expand Ω e (G.comp (C ζ * X)) := by
    rw [add_comp, sum_comp, map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (C (f j) * X ^ n j).comp (C ζ * X) = C (f j * ζ ^ n j) * X ^ n j := by
      rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, C_mul, C_pow]
      ring
    rw [h1, map_mul, expand_C, map_pow, expand_X, ← pow_mul, pow_add]
    ring
  have hB : C (ζ ^ L) * X ^ (e * L) * ∑ j ∈ φ.support, C (φ.coeff j * u ^ j / M) * X ^ j =
      ∑ j ∈ φ.support, C (ζ ^ L * (φ.coeff j * u ^ j / M)) * X ^ (e * L + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, pow_add]
    ring
  rw [hP, hE, hB, add_sub_right_comm, ← Finset.sum_sub_distrib]
  exact (CoeffsValLtOne.sum _ fun j hj => coeffsValLtOne_C_mul_X_pow_sub_C_mul_X_pow hζ hζ0 (hn j hj) (hcl j hj) (hd j hj)).add
    (((hG.comp_C_mul_X hζ).expand he).X_pow_mul _)

end RootCountBounds
end Desingularization.SemistableReduction.GoodCharts
