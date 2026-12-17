import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CoefficientHypotheses
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

variable (v θ ρ A W) in
noncomputable def Q (g : K) : ℝ≥0 := ⨅ x : A, generator v θ ρ (g - W * x)

theorem quot_le (g : K) {x : K} (hx : x ∈ A) : Q v θ ρ A W g ≤ generator v θ ρ (g - W * x) :=
  ciInf_le (OrderBot.bddBelow _) (⟨x, hx⟩ : A)

theorem le_bound_of_norm_le {g : K} {c : ℝ≥0} (h : ∀ x ∈ A, c ≤ generator v θ ρ (g - W * x)) : c ≤ Q v θ ρ A W g :=
  le_ciInf fun x => h x x.2

theorem norm_zero (r : ℝ≥0) : generator v θ r (0 : K) = 0 :=
  le_antisymm (bound_le fun m => by simp [term]) zero_le

theorem norm_neg (r : ℝ≥0) (b : K) : generator v θ r (-b) = generator v θ r b := by
  simp only [generator, coeffMap, map_neg, Valuation.map_neg]

theorem norm_le_of_bound {g : K} : Q v θ ρ A W g ≤ generator v θ ρ g := by
  simpa using quot_le (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) g A.zero_mem

theorem quot_X {x : K} (hx : x ∈ A) : Q v θ ρ A W (W * x) = 0 :=
  le_antisymm ((quot_le _ hx).trans (by rw [sub_self, norm_zero])) zero_le

theorem quot_neg (a : K) : Q v θ ρ A W (-a) = Q v θ ρ A W a := by
  refine le_antisymm (le_bound_of_norm_le fun x hx => ?_) (le_bound_of_norm_le fun x hx => ?_)
  · refine (quot_le _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← norm_neg ρ (a - W * x)]; congr 1; ring
  · refine (quot_le _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← norm_neg ρ (-a - W * x)]; congr 1; ring

theorem coeff_algebraMap (c : k) {m : ℕ} (hm : 0 < m) : coeffMap θ m (algebraMap k K c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coeffMap, map_smul, map_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_one, if_neg hm.ne', smul_zero]

theorem constantCoeff_algebraMap {c : k} (hc : c ≠ 0) : initialIndex v θ ρ (algebraMap k K c) := by
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
  refine ⟨hc', fun m hm => ?_⟩
  rw [coeff_algebraMap c hm, map_zero, zero_mul, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hc'

theorem constantCoeff_one : initialIndex v θ ρ (1 : K) := by
  simpa using constantCoeff_algebraMap (θ := θ) (ρ := ρ) (v := v) (c := (1 : k)) one_ne_zero

theorem ZeroIndex.valuation_pos {γ : K} (hγ : initialIndex v θ ρ γ) : 0 < v γ := by
  rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hγ.1

theorem term_constantCoeff_le (hc : ∀ g, coeffMap θ 0 g = g) {γ : K} (hγ : initialIndex v θ ρ γ) (i : ℕ) :
    term v ρ (θ γ) i ≤ v γ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [term_eq_coeff_mul_pow, hc, pow_zero, mul_one]
  · exact (hγ.2 i hi).le

theorem constantCoeff_mul (hc : ∀ g, coeffMap θ 0 g = g) {γ γ' : K} (hγ : initialIndex v θ ρ γ)
    (hγ' : initialIndex v θ ρ γ') : initialIndex v θ ρ (γ * γ') := by
  refine ⟨mul_ne_zero hγ.1 hγ'.1, fun m hm => ?_⟩
  have hpos : 0 < v γ * v γ' := mul_pos (ZeroIndex.valuation_pos hγ) (ZeroIndex.valuation_pos hγ')
  rw [coeff_eq, map_mul, PowerSeries.coeff_mul, map_mul]
  rcases (Finset.HasAntidiagonal.antidiagonal m).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, map_zero, zero_mul]; exact hpos
  obtain ⟨p0, hp0, hmax⟩ := (Finset.HasAntidiagonal.antidiagonal m).exists_max_image
    (fun p => v (PowerSeries.coeff p.1 (θ γ) * PowerSeries.coeff p.2 (θ γ'))) hne
  refine lt_of_le_of_lt (mul_le_mul' (v.map_sum_le fun p hp => hmax p hp) le_rfl) ?_
  have hp0' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp0
  rw [term_eq_monomial _ _ p0 hp0']
  rcases Nat.eq_zero_or_pos p0.1 with h1 | h1
  · have h2 : 0 < p0.2 := by omega
    calc term v ρ (θ γ) p0.1 * term v ρ (θ γ') p0.2 ≤ v γ * term v ρ (θ γ') p0.2 :=
          mul_le_mul' (term_constantCoeff_le hc hγ _) le_rfl
      _ < v γ * v γ' := mul_lt_mul_of_pos_left (hγ'.2 _ h2) (ZeroIndex.valuation_pos hγ)
  · calc term v ρ (θ γ) p0.1 * term v ρ (θ γ') p0.2 ≤ term v ρ (θ γ) p0.1 * v γ' :=
          mul_le_mul' le_rfl (term_constantCoeff_le hc hγ' _)
      _ < v γ * v γ' := mul_lt_mul_of_pos_right (hγ.2 _ h1) (ZeroIndex.valuation_pos hγ')

variable (h : CoefficientHypotheses v θ ρ A W)
include h

theorem norm_add_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    generator v θ ρ (a + b) ≤ max (generator v θ ρ a) (generator v θ ρ b) := by
  rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_add]; exact bound_add_le (h.conv a ha) (h.conv b hb)

theorem norm_mul_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    generator v θ ρ (a * b) ≤ generator v θ ρ a * generator v θ ρ b := by
  rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_mul]; exact bound_mul_le (h.conv a ha) (h.conv b hb)

theorem norm_mul {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    generator v θ ρ (a * b) = generator v θ ρ a * generator v θ ρ b := by
  rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_mul]
  exact bound_mul (h.conv a ha) (h.conv b hb) (by rw [← map_mul]; exact h.conv _ (A.mul_mem ha hb)) h.pos

theorem quot_minIndex {γ x : K} (hγA : γ ∈ A) (hγ : initialIndex v θ ρ γ) (hx : x ∈ A) :
    Q v θ ρ A W (γ + W * x) = v γ := by
  refine le_antisymm ((quot_le _ hx).trans (le_of_eq ?_)) (le_bound_of_norm_le fun x' hx' => ?_)
  · rw [add_sub_cancel_right]; exact generatorBound_minIndex h.const le_rfl hγ
  · have e : γ + W * x - W * x' = γ + W * (x - x') := by ring
    rw [e]
    exact coeff_valuation_lt h.const h.pos le_rfl h.conv h.WA h.Wlt hγA hγ (A.sub_mem hx hx')

theorem quot_minIndex_eq {γ : K} (hγA : γ ∈ A) (hγ : initialIndex v θ ρ γ) : Q v θ ρ A W γ = v γ := by
  simpa using quot_minIndex h hγA hγ A.zero_mem

theorem quot_mk {g : K} (hg : g ∈ A) :
    Q v θ ρ A W g = 0 ∨ ∃ γ ∈ A, initialIndex v θ ρ γ ∧ ∃ x ∈ A, g = γ + W * x := by
  by_cases hQ : Q v θ ρ A W g = 0
  · exact Or.inl hQ
  right
  have hpos : 0 < Q v θ ρ A W g := pos_iff_ne_zero.2 hQ
  obtain ⟨x, hx, -, hx2⟩ := h.div g hg (Q v θ ρ A W g / 2) (half_pos hpos)
  rcases hx2 with hx2 | hx2
  · exact absurd ((quot_le g hx).trans hx2) (not_le.2 (half_lt_self hpos))
  · exact ⟨g - W * x, A.sub_mem hg (A.mul_mem h.WA hx), hx2, x, hx, by ring⟩

theorem quot_add_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Q v θ ρ A W (a + b) ≤ max (Q v θ ρ A W a) (Q v θ ρ A W b) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨x, hx⟩, hx'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨⟨y, hy⟩, hy'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  have e : a + b - W * (x + y) = (a - W * x) + (b - W * y) := by ring
  have := (quot_le (v := v) (θ := θ) (ρ := ρ) (W := W) (a + b) (A.add_mem hx hy)).trans
    (le_of_eq (congrArg (generator v θ ρ) e))
  have hWx := A.mul_mem h.WA hx
  have hWy := A.mul_mem h.WA hy
  exact absurd (this.trans (norm_add_le h (A.sub_mem ha hWx) (A.sub_mem hb hWy)))
    (not_le.2 (max_lt hx' hy'))

theorem quot_mul_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Q v θ ρ A W (a * b) ≤ Q v θ ρ A W a * generator v θ ρ b := by
  have key : ∀ x ∈ A, Q v θ ρ A W (a * b) ≤ generator v θ ρ (a - W * x) * generator v θ ρ b := by
    intro x hx
    have e : a * b - W * (x * b) = (a - W * x) * b := by ring
    calc Q v θ ρ A W (a * b) ≤ generator v θ ρ (a * b - W * (x * b)) := quot_le _ (A.mul_mem hx hb)
      _ = generator v θ ρ ((a - W * x) * b) := by rw [e]
      _ ≤ _ := norm_mul_le h (A.sub_mem ha (A.mul_mem h.WA hx)) hb
  by_cases hb0 : generator v θ ρ b = 0
  · have := key 0 A.zero_mem; rw [hb0, mul_zero] at this; rw [hb0, mul_zero]; exact this
  have hbp : 0 < generator v θ ρ b := pos_iff_ne_zero.2 hb0
  have : Q v θ ρ A W (a * b) / generator v θ ρ b ≤ Q v θ ρ A W a :=
    le_bound_of_norm_le fun x hx => (div_le_iff₀ hbp).2 (key x hx)
  exact (div_le_iff₀ hbp).1 this

theorem quot_mul {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Q v θ ρ A W (a * b) = Q v θ ρ A W a * Q v θ ρ A W b := by
  rcases quot_mk h ha with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0, zero_mul]; exact le_antisymm ((quot_mul_le h ha hb).trans (by rw [h0, zero_mul])) zero_le
  rcases quot_mk h hb with h0 | ⟨γ', hγA', hγ', y, hy, rfl⟩
  · rw [h0, mul_zero, mul_comm]
    exact le_antisymm ((quot_mul_le h hb ha).trans (by rw [h0, zero_mul])) zero_le
  have e : (γ + W * x) * (γ' + W * y) = γ * γ' + W * (x * γ' + γ * y + W * x * y) := by ring
  have hz : x * γ' + γ * y + W * x * y ∈ A :=
    A.add_mem (A.add_mem (A.mul_mem hx hγA') (A.mul_mem hγA hy)) (A.mul_mem (A.mul_mem h.WA hx) hy)
  rw [e, quot_minIndex h (A.mul_mem hγA hγA') (constantCoeff_mul h.const hγ hγ') hz, quot_minIndex h hγA hγ hx,
    quot_minIndex h hγA' hγ' hy, map_mul]

theorem quot_congr {a b : K} (ha : a ∈ A) (hb : b ∈ A) (hab : Q v θ ρ A W (a - b) = 0) :
    Q v θ ρ A W a = Q v θ ρ A W b := by
  have h1 := quot_add_le h hb (A.sub_mem ha hb)
  rw [add_sub_cancel, hab, max_eq_left zero_le] at h1
  have h2 := quot_add_le h ha (A.sub_mem hb ha)
  rw [add_sub_cancel, ← neg_sub, quot_neg, hab, max_eq_left zero_le] at h2
  exact le_antisymm h1 h2

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
