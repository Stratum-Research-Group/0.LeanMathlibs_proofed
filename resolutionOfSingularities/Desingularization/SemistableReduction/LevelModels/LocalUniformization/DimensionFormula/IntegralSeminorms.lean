import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormSeparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}

structure IsIntegralSeminorm (v : A → ℝ) : Prop where
  one : v 1 = 1
  zero : v 0 = 0
  mul : ∀ a b, v (a * b) = v a * v b
  add : ∀ a b, v (a + b) ≤ max (v a) (v b)
  nonneg : ∀ a, 0 ≤ v a
  le_one : ∀ a, v a ≤ 1
  triv : (∀ c : vk.integer, v (algebraMap vk.integer A c) = vk c) ∨
    ∀ c : vk.integer, c ≠ 0 → v (algebraMap vk.integer A c) = 1

variable {v : A → ℝ}

def ker (hv : IsIntegralSeminorm v) : Ideal A where
  carrier := {a | v a = 0}
  zero_mem' := hv.zero
  add_mem' := by
    intro a b ha hb
    have := hv.add a b
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [ha, hb, max_self] at this
    exact le_antisymm this (hv.nonneg _)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [hv.mul, ha, mul_zero]

theorem mem_ker (hv : IsIntegralSeminorm v) {a : A} : a ∈ ker hv ↔ v a = 0 := Iff.rfl

theorem ker_isPrime (hv : IsIntegralSeminorm v) : (ker hv).IsPrime := by
  refine ⟨?_, fun {a b} h => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ker, hv.one]; exact one_ne_zero
  · rw [mem_ker, hv.mul] at h; exact mul_eq_zero.1 h

theorem coe_ne_zero_of_ne_zero (hv : IsIntegralSeminorm v) {b : A} (hb : v b ≠ 0) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact hv.zero)

noncomputable def extend (v : A → ℝ) (x : K) : ℝ := by
  classical
  exact if h : ∃ a b : A, v b ≠ 0 ∧ x = a / b then v h.choose / v h.choose_spec.choose else 0

theorem extend_div (hv : IsIntegralSeminorm v) (a b : A) (hb : v b ≠ 0) : extend v ((a : K) / b) = v a / v b := by
  have h : ∃ a' b' : A, v b' ≠ 0 ∧ (a : K) / b = a' / b' := ⟨a, b, hb, rfl⟩
  unfold extend
  rw [dif_pos h]
  obtain ⟨hb', e⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hb')] at e
  have e' : a * h.choose_spec.choose = h.choose * b := Subtype.ext (by push_cast; exact e)
  have e'' := congrArg v e'
  rw [hv.mul, hv.mul] at e''
  rw [div_eq_div_iff hb' hb]
  linarith

theorem extend_coe (hv : IsIntegralSeminorm v) (a : A) : extend v a = v a := by
  have := extend_div hv a 1 (by rw [hv.one]; exact one_ne_zero)
  simpa [hv.one] using this

theorem extend_one (hv : IsIntegralSeminorm v) : extend v 1 = 1 := by
  have := extend_coe hv 1
  simpa [hv.one] using this

theorem mem_localizationAt_ker_iff (hv : IsIntegralSeminorm v) {x : K} : x ∈ localizationAt A (ker hv) ↔ ∃ a b : A, v b ≠ 0 ∧ x = a / b :=
  mem_localizationAt_iff (ker_isPrime hv)

theorem extend_nonneg (hv : IsIntegralSeminorm v) (x : K) : 0 ≤ extend v x := by
  unfold extend; split_ifs
  · exact div_nonneg (hv.nonneg _) (hv.nonneg _)
  · exact le_rfl

theorem extend_eq_zero_iff (hv : IsIntegralSeminorm v) (x : K) (hx : x ∈ localizationAt A (ker hv)) :
    extend v x = 0 ↔ ¬ IsUnitIn (localizationAt A (ker hv)) x := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  rw [extend_div hv a b hb, div_eq_zero_iff]
  constructor
  · rintro (h | h) hu
    · obtain ⟨-, hne, hinv⟩ := hu
      obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_ker_iff hv).1 hinv
      have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
      have e1 : (1 : K) = ((a * c : A) : K) / ((b * d : A) : K) := by
        push_cast; rw [← div_mul_div_comm, ← e, mul_inv_cancel₀ hne]
      have := extend_div hv (a * c) (b * d) hbd
      rw [← e1, hv.mul, h, zero_mul, zero_div, extend_one hv] at this
      exact one_ne_zero this
    · exact hb h
  · intro hn; left; by_contra ha; apply hn
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_ne_zero hv ha) (coe_ne_zero_of_ne_zero hv hb), ?_⟩
    rw [inv_div]; exact (mem_localizationAt_ker_iff hv).2 ⟨b, a, ha, rfl⟩

theorem extend_mul (hv : IsIntegralSeminorm v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extend v (x * y) = extend v x * extend v y := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b * ((c : K) / d) = ((a * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_mul_div_comm]
  rw [e, extend_div hv _ _ hbd, extend_div hv _ _ hb, extend_div hv _ _ hd, hv.mul, hv.mul, div_mul_div_comm]

theorem extend_add_le (hv : IsIntegralSeminorm v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extend v (x + y) ≤ max (extend v x) (extend v y) := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b + (c : K) / d = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hd)]
  have hpos : 0 < v b * v d :=
    mul_pos ((hv.nonneg b).lt_of_ne' hb) ((hv.nonneg d).lt_of_ne' hd)
  rw [e, extend_div hv _ _ hbd, extend_div hv _ _ hb, extend_div hv _ _ hd, hv.mul b d, div_le_iff₀ hpos]
  calc v (a * d + b * c) ≤ max (v (a * d)) (v (b * c)) := hv.add _ _
    _ = max (v a / v b) (v c / v d) * (v b * v d) := by
      rw [hv.mul, hv.mul, max_mul_of_nonneg _ _ hpos.le]
      congr 1 <;> field_simp

noncomputable def toPoint (hv : IsIntegralSeminorm v) : SeminormPoint vk K where
  R := localizationAt A (ker hv)
  v := extend v
  junk := fun x hx => by
    unfold extend; rw [dif_neg]; exact fun h => hx ((mem_localizationAt_ker_iff hv).2 h)
  nonneg := extend_nonneg hv
  one := extend_one hv
  mul := extend_mul hv
  add := extend_add_le hv
  triv := by
    have hsplit : ∀ c : k, c ≠ 0 → (∃ h : vk c ≤ 1, extend v (algebraMap k K c) = v (algebraMap vk.integer A ⟨c, h⟩)) ∨
        (∃ h : vk c⁻¹ ≤ 1, v (algebraMap vk.integer A ⟨c⁻¹, h⟩) ≠ 0 →
          extend v (algebraMap k K c) = 1 / v (algebraMap vk.integer A ⟨c⁻¹, h⟩)) := by
      intro c hc0
      rcases le_total (vk c) 1 with h | h
      · left
        exact ⟨h, extend_coe hv (algebraMap vk.integer A ⟨c, h⟩)⟩
      · right
        have h' : vk c⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
        refine ⟨h', fun hb => ?_⟩
        have e : algebraMap k K c = ((1 : A) : K) / ((algebraMap vk.integer A ⟨c⁻¹, h'⟩ : A) : K) := by
          show algebraMap k K c = 1 / algebraMap k K c⁻¹
          rw [map_inv₀, one_div, inv_inv]
        rw [e, extend_div hv 1 _ hb, hv.one]
    rcases hv.triv with ht | ht
    · left
      intro c
      by_cases hc0 : c = 0
      · subst hc0
        have e : algebraMap k K 0 = ((0 : A) : K) := by simp
        rw [e, extend_coe hv 0, hv.zero, map_zero]; rfl
      rcases hsplit c hc0 with ⟨h, e⟩ | ⟨h, e⟩
      · rw [e, ht]
      · have hb : v (algebraMap vk.integer A ⟨c⁻¹, h⟩) ≠ 0 := by
          rw [ht]; simp [hc0]
        rw [e hb, ht]
        simp [map_inv₀]
    · right
      intro c hc0
      rcases hsplit c hc0 with ⟨h, e⟩ | ⟨h, e⟩
      · rw [e, ht _ (fun e0 => hc0 (congrArg Subtype.val e0))]
      · have hne : (⟨c⁻¹, h⟩ : vk.integer) ≠ 0 := fun e0 => inv_ne_zero hc0 (congrArg Subtype.val e0)
        rw [e (by rw [ht _ hne]; exact one_ne_zero), ht _ hne, div_one]
  supp := extend_eq_zero_iff hv

theorem toPoint_support (hv : IsIntegralSeminorm v) : (toPoint hv).R = localizationAt A (ker hv) := rfl
theorem toPoint_toFun (hv : IsIntegralSeminorm v) (a : A) : (toPoint hv).v a = v a := extend_coe hv a
theorem toPoint_support_mem_spec (hv : IsIntegralSeminorm v) : (toPoint hv).R ∈ spec A := ⟨ker hv, ker_isPrime hv, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
