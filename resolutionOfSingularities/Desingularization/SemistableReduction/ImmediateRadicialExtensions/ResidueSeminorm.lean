import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DivisionHypothesesGaussNorm

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

variable (v θ ρ A W) in
noncomputable def residueSeminorm (g : K) : ℝ≥0 := ⨅ x : A, Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)

theorem residueSeminorm_le_gaussNorm_sub_mul (g : K) {x : K} (hx : x ∈ A) : residueSeminorm v θ ρ A W g ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) :=
  ciInf_le (OrderBot.bddBelow _) (⟨x, hx⟩ : A)

theorem le_residueSeminorm {g : K} {c : ℝ≥0} (h : ∀ x ∈ A, c ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) : c ≤ residueSeminorm v θ ρ A W g :=
  le_ciInf fun x => h x x.2

theorem gaussNorm_zero (r : ℝ≥0) : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (0 : K) = 0 :=
  le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => by simp [gaussNormTerm]) zero_le

theorem gaussNorm_neg (r : ℝ≥0) (b : K) : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (-b) = Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r b := by
  simp only [Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm, familyCoeff, map_neg, Valuation.map_neg]

theorem residueSeminorm_apply_le_gaussNorm_apply {g : K} : residueSeminorm v θ ρ A W g ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g := by
  simpa using residueSeminorm_le_gaussNorm_sub_mul (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) g A.zero_mem

theorem residueSeminorm_divisor_mul {x : K} (hx : x ∈ A) : residueSeminorm v θ ρ A W (W * x) = 0 :=
  le_antisymm ((residueSeminorm_le_gaussNorm_sub_mul _ hx).trans (by rw [sub_self, gaussNorm_zero])) zero_le

theorem residueSeminorm_neg (a : K) : residueSeminorm v θ ρ A W (-a) = residueSeminorm v θ ρ A W a := by
  refine le_antisymm (le_residueSeminorm fun x hx => ?_) (le_residueSeminorm fun x hx => ?_)
  · refine (residueSeminorm_le_gaussNorm_sub_mul _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← gaussNorm_neg ρ (a - W * x)]; congr 1; ring
  · refine (residueSeminorm_le_gaussNorm_sub_mul _ (A.neg_mem hx)).trans (le_of_eq ?_)
    rw [← gaussNorm_neg ρ (-a - W * x)]; congr 1; ring

theorem familyCoeff_algebraMap_of_pos (c : k) {m : ℕ} (hm : 0 < m) : familyCoeff θ m (algebraMap k K c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, familyCoeff, map_smul, map_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_one, if_neg hm.ne', smul_zero]

theorem isIndexZero_algebraMap {c : k} (hc : v (algebraMap k K c) = 1) : IsIndexZero v θ ρ (algebraMap k K c) := by
  refine ⟨fun h0 => by rw [h0, map_zero] at hc; exact zero_ne_one hc, fun m hm => ?_⟩
  rw [familyCoeff_algebraMap_of_pos c hm, map_zero, zero_mul, hc]; exact one_pos

theorem isIndexZero_one : IsIndexZero v θ ρ (1 : K) := by
  simpa using isIndexZero_algebraMap (θ := θ) (ρ := ρ) (v := v) (c := (1 : k)) (by simp)

theorem IsIndexZero.valuation_pos {γ : K} (hγ : IsIndexZero v θ ρ γ) : 0 < v γ := by
  rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hγ.1

theorem gaussNormTerm_le_valuation_of_isIndexZero (hc : ∀ g, familyCoeff θ 0 g = g) {γ : K} (hγ : IsIndexZero v θ ρ γ) (i : ℕ) :
    gaussNormTerm v ρ (θ γ) i ≤ v γ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [gaussNormTerm_apply_eq, hc, pow_zero, mul_one]
  · exact (hγ.2 i hi).le

theorem isIndexZero_mul (hc : ∀ g, familyCoeff θ 0 g = g) {γ γ' : K} (hγ : IsIndexZero v θ ρ γ)
    (hγ' : IsIndexZero v θ ρ γ') : IsIndexZero v θ ρ (γ * γ') := by
  refine ⟨mul_ne_zero hγ.1 hγ'.1, fun m hm => ?_⟩
  have hpos : 0 < v γ * v γ' := mul_pos (IsIndexZero.valuation_pos hγ) (IsIndexZero.valuation_pos hγ')
  rw [familyCoeff_eq_coeff, map_mul, PowerSeries.coeff_mul, map_mul]
  rcases (Finset.HasAntidiagonal.antidiagonal m).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, map_zero, zero_mul]; exact hpos
  obtain ⟨p0, hp0, hmax⟩ := (Finset.HasAntidiagonal.antidiagonal m).exists_max_image
    (fun p => v (PowerSeries.coeff p.1 (θ γ) * PowerSeries.coeff p.2 (θ γ'))) hne
  refine lt_of_le_of_lt (mul_le_mul' (v.map_sum_le fun p hp => hmax p hp) le_rfl) ?_
  have hp0' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp0
  rw [valuation_coeff_mul_coeff_mul_pow_eq _ _ p0 hp0']
  rcases Nat.eq_zero_or_pos p0.1 with h1 | h1
  · have h2 : 0 < p0.2 := by omega
    calc gaussNormTerm v ρ (θ γ) p0.1 * gaussNormTerm v ρ (θ γ') p0.2 ≤ v γ * gaussNormTerm v ρ (θ γ') p0.2 :=
          mul_le_mul' (gaussNormTerm_le_valuation_of_isIndexZero hc hγ _) le_rfl
      _ < v γ * v γ' := mul_lt_mul_of_pos_left (hγ'.2 _ h2) (IsIndexZero.valuation_pos hγ)
  · calc gaussNormTerm v ρ (θ γ) p0.1 * gaussNormTerm v ρ (θ γ') p0.2 ≤ gaussNormTerm v ρ (θ γ) p0.1 * v γ' :=
          mul_le_mul' le_rfl (gaussNormTerm_le_valuation_of_isIndexZero hc hγ' _)
      _ < v γ * v γ' := mul_lt_mul_of_pos_right (hγ.2 _ h1) (IsIndexZero.valuation_pos hγ')

variable (h : DivisionHypotheses v θ ρ A W)
include h

theorem gaussNorm_add_le_max_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (a + b) ≤ max (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ a) (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b) := by
  rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_add]; exact gaussNorm_add_le_max (h.conv a ha) (h.conv b hb)

theorem gaussNorm_mul_le_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (a * b) ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ a * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_mul]; exact gaussNorm_mul_le (h.conv a ha) (h.conv b hb)

theorem gaussNorm_mul_of_mem {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (a * b) = Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ a * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_mul]
  exact gaussNorm_mul_of_convergesOnClosedBall (h.conv a ha) (h.conv b hb) (by rw [← map_mul]; exact h.conv _ (A.mul_mem ha hb)) h.pos

theorem residueSeminorm_add_mul_of_isIndexZero {γ x : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) (hx : x ∈ A) :
    residueSeminorm v θ ρ A W (γ + W * x) = v γ := by
  refine le_antisymm ((residueSeminorm_le_gaussNorm_sub_mul _ hx).trans (le_of_eq ?_)) (le_residueSeminorm fun x' hx' => ?_)
  · rw [add_sub_cancel_right]; exact gaussNorm_of_isIndexZero h.const le_rfl hγ
  · have e : γ + W * x - W * x' = γ + W * (x - x') := by ring
    rw [e]
    exact valuation_le_gaussNorm_add_mul_of_isIndexZero h.const h.pos le_rfl h.conv h.WA h.Wlt hγA hγ (A.sub_mem hx hx')

theorem residueSeminorm_of_isIndexZero {γ : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) : residueSeminorm v θ ρ A W γ = v γ := by
  simpa using residueSeminorm_add_mul_of_isIndexZero h hγA hγ A.zero_mem

theorem residueSeminorm_eq_zero_or_exists_isIndexZero {g : K} (hg : g ∈ A) :
    residueSeminorm v θ ρ A W g = 0 ∨ ∃ γ ∈ A, IsIndexZero v θ ρ γ ∧ ∃ x ∈ A, g = γ + W * x := by
  by_cases hQ : residueSeminorm v θ ρ A W g = 0
  · exact Or.inl hQ
  right
  have hpos : 0 < residueSeminorm v θ ρ A W g := pos_iff_ne_zero.2 hQ
  obtain ⟨x, hx, -, hx2⟩ := h.div g hg (residueSeminorm v θ ρ A W g / 2) (half_pos hpos)
  rcases hx2 with hx2 | hx2
  · exact absurd ((residueSeminorm_le_gaussNorm_sub_mul g hx).trans hx2) (not_le.2 (half_lt_self hpos))
  · exact ⟨g - W * x, A.sub_mem hg (A.mul_mem h.WA hx), hx2, x, hx, by ring⟩

theorem residueSeminorm_add_le_max {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a + b) ≤ max (residueSeminorm v θ ρ A W a) (residueSeminorm v θ ρ A W b) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨x, hx⟩, hx'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨⟨y, hy⟩, hy'⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  have e : a + b - W * (x + y) = (a - W * x) + (b - W * y) := by ring
  have := (residueSeminorm_le_gaussNorm_sub_mul (v := v) (θ := θ) (ρ := ρ) (W := W) (a + b) (A.add_mem hx hy)).trans
    (le_of_eq (congrArg (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ) e))
  have hWx := A.mul_mem h.WA hx
  have hWy := A.mul_mem h.WA hy
  exact absurd (this.trans (gaussNorm_add_le_max_of_mem h (A.sub_mem ha hWx) (A.sub_mem hb hWy)))
    (not_le.2 (max_lt hx' hy'))

theorem residueSeminorm_mul_le {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a * b) ≤ residueSeminorm v θ ρ A W a * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b := by
  have key : ∀ x ∈ A, residueSeminorm v θ ρ A W (a * b) ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (a - W * x) * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b := by
    intro x hx
    have e : a * b - W * (x * b) = (a - W * x) * b := by ring
    calc residueSeminorm v θ ρ A W (a * b) ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (a * b - W * (x * b)) := residueSeminorm_le_gaussNorm_sub_mul _ (A.mul_mem hx hb)
      _ = Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ ((a - W * x) * b) := by rw [e]
      _ ≤ _ := gaussNorm_mul_le_of_mem h (A.sub_mem ha (A.mul_mem h.WA hx)) hb
  by_cases hb0 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b = 0
  · have := key 0 A.zero_mem; rw [hb0, mul_zero] at this; rw [hb0, mul_zero]; exact this
  have hbp : 0 < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b := pos_iff_ne_zero.2 hb0
  have : residueSeminorm v θ ρ A W (a * b) / Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ b ≤ residueSeminorm v θ ρ A W a :=
    le_residueSeminorm fun x hx => (div_le_iff₀ hbp).2 (key x hx)
  exact (div_le_iff₀ hbp).1 this

theorem residueSeminorm_mul {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    residueSeminorm v θ ρ A W (a * b) = residueSeminorm v θ ρ A W a * residueSeminorm v θ ρ A W b := by
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h ha with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0, zero_mul]; exact le_antisymm ((residueSeminorm_mul_le h ha hb).trans (by rw [h0, zero_mul])) zero_le
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h hb with h0 | ⟨γ', hγA', hγ', y, hy, rfl⟩
  · rw [h0, mul_zero, mul_comm]
    exact le_antisymm ((residueSeminorm_mul_le h hb ha).trans (by rw [h0, zero_mul])) zero_le
  have e : (γ + W * x) * (γ' + W * y) = γ * γ' + W * (x * γ' + γ * y + W * x * y) := by ring
  have hz : x * γ' + γ * y + W * x * y ∈ A :=
    A.add_mem (A.add_mem (A.mul_mem hx hγA') (A.mul_mem hγA hy)) (A.mul_mem (A.mul_mem h.WA hx) hy)
  rw [e, residueSeminorm_add_mul_of_isIndexZero h (A.mul_mem hγA hγA') (isIndexZero_mul h.const hγ hγ') hz, residueSeminorm_add_mul_of_isIndexZero h hγA hγ hx,
    residueSeminorm_add_mul_of_isIndexZero h hγA' hγ' hy, map_mul]

theorem residueSeminorm_eq_of_sub_eq_zero {a b : K} (ha : a ∈ A) (hb : b ∈ A) (hab : residueSeminorm v θ ρ A W (a - b) = 0) :
    residueSeminorm v θ ρ A W a = residueSeminorm v θ ρ A W b := by
  have h1 := residueSeminorm_add_le_max h hb (A.sub_mem ha hb)
  rw [add_sub_cancel, hab, max_eq_left zero_le] at h1
  have h2 := residueSeminorm_add_le_max h ha (A.sub_mem hb ha)
  rw [add_sub_cancel, ← neg_sub, residueSeminorm_neg, hab, max_eq_left zero_le] at h2
  exact le_antisymm h1 h2

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
