import Foliation.Curves.GlobalStep.SeparationOnCharts

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Compat.Algebra GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

structure IsUltrametricMulSeminormLeOne (v : A → ℝ) : Prop where
  map_one : v 1 = 1
  map_zero : v 0 = 0
  map_mul : ∀ a b, v (a * b) = v a * v b
  map_add_le_max : ∀ a b, v (a + b) ≤ max (v a) (v b)
  nonneg : ∀ a, 0 ≤ v a
  le_one : ∀ a, v a ≤ 1

variable {v : A → ℝ}

def mulSeminormKer (hv : IsUltrametricMulSeminormLeOne v) : Ideal A where
  carrier := {a | v a = 0}
  zero_mem' := hv.map_zero
  add_mem' := by
    intro a b ha hb
    have := hv.map_add_le_max a b
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [ha, hb, max_self] at this
    exact le_antisymm this (hv.nonneg _)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [hv.map_mul, ha, mul_zero]

theorem mem_mulSeminormKer (hv : IsUltrametricMulSeminormLeOne v) {a : A} : a ∈ mulSeminormKer hv ↔ v a = 0 := Iff.rfl

theorem mulSeminormKer_isPrime (hv : IsUltrametricMulSeminormLeOne v) : (mulSeminormKer hv).IsPrime := by
  refine ⟨?_, fun {a b} h => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_mulSeminormKer, hv.map_one]; exact one_ne_zero
  · rw [mem_mulSeminormKer, hv.map_mul] at h; exact mul_eq_zero.1 h

theorem coe_ne_zero_of_mulSeminorm_ne_zero (hv : IsUltrametricMulSeminormLeOne v) {b : A} (hb : v b ≠ 0) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact hv.map_zero)

noncomputable def mulSeminormOnFractions (v : A → ℝ) (x : K) : ℝ := by
  classical
  exact if h : ∃ a b : A, v b ≠ 0 ∧ x = a / b then v h.choose / v h.choose_spec.choose else 0

theorem mulSeminormOnFractions_div (hv : IsUltrametricMulSeminormLeOne v) (a b : A) (hb : v b ≠ 0) : mulSeminormOnFractions v ((a : K) / b) = v a / v b := by
  have h : ∃ a' b' : A, v b' ≠ 0 ∧ (a : K) / b = a' / b' := ⟨a, b, hb, rfl⟩
  unfold mulSeminormOnFractions
  rw [dif_pos h]
  obtain ⟨hb', e⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff (coe_ne_zero_of_mulSeminorm_ne_zero hv hb) (coe_ne_zero_of_mulSeminorm_ne_zero hv hb')] at e
  have e' : a * h.choose_spec.choose = h.choose * b := Subtype.ext (by push_cast; exact e)
  have e'' := congrArg v e'
  rw [hv.map_mul, hv.map_mul] at e''
  rw [div_eq_div_iff hb' hb]
  linarith

theorem mulSeminormOnFractions_coe (hv : IsUltrametricMulSeminormLeOne v) (a : A) : mulSeminormOnFractions v a = v a := by
  have := mulSeminormOnFractions_div hv a 1 (by rw [hv.map_one]; exact one_ne_zero)
  simpa [hv.map_one] using this

theorem mulSeminormOnFractions_one (hv : IsUltrametricMulSeminormLeOne v) : mulSeminormOnFractions v 1 = 1 := by
  have := mulSeminormOnFractions_coe hv 1
  simpa [hv.map_one] using this

theorem mem_localizationAt_mulSeminormKer_iff (hv : IsUltrametricMulSeminormLeOne v) {x : K} : x ∈ localizationAt A (mulSeminormKer hv) ↔ ∃ a b : A, v b ≠ 0 ∧ x = a / b :=
  mem_localizationAt_iff (mulSeminormKer_isPrime hv)

theorem mulSeminormOnFractions_nonneg (hv : IsUltrametricMulSeminormLeOne v) (x : K) : 0 ≤ mulSeminormOnFractions v x := by
  unfold mulSeminormOnFractions; split_ifs
  · exact div_nonneg (hv.nonneg _) (hv.nonneg _)
  · exact le_rfl

theorem mulSeminormOnFractions_eq_zero_iff (hv : IsUltrametricMulSeminormLeOne v) (x : K) (hx : x ∈ localizationAt A (mulSeminormKer hv)) :
    mulSeminormOnFractions v x = 0 ↔ ¬ IsUnitIn (localizationAt A (mulSeminormKer hv)) x := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hx
  rw [mulSeminormOnFractions_div hv a b hb, div_eq_zero_iff]
  constructor
  · rintro (h | h) hu
    · obtain ⟨-, hne, hinv⟩ := hu
      obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hinv
      have hbd : v (b * d) ≠ 0 := by rw [hv.map_mul]; exact mul_ne_zero hb hd
      have e1 : (1 : K) = ((a * c : A) : K) / ((b * d : A) : K) := by
        push_cast; rw [← div_mul_div_comm, ← e, mul_inv_cancel₀ hne]
      have := mulSeminormOnFractions_div hv (a * c) (b * d) hbd
      rw [← e1, hv.map_mul, h, zero_mul, zero_div, mulSeminormOnFractions_one hv] at this
      exact one_ne_zero this
    · exact hb h
  · intro hn; left; by_contra ha; apply hn
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_mulSeminorm_ne_zero hv ha) (coe_ne_zero_of_mulSeminorm_ne_zero hv hb), ?_⟩
    rw [inv_div]; exact (mem_localizationAt_mulSeminormKer_iff hv).2 ⟨b, a, ha, rfl⟩

theorem mulSeminormOnFractions_mul (hv : IsUltrametricMulSeminormLeOne v) (x : K) (hx : x ∈ localizationAt A (mulSeminormKer hv)) (y : K) (hy : y ∈ localizationAt A (mulSeminormKer hv)) :
    mulSeminormOnFractions v (x * y) = mulSeminormOnFractions v x * mulSeminormOnFractions v y := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.map_mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b * ((c : K) / d) = ((a * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_mul_div_comm]
  rw [e, mulSeminormOnFractions_div hv _ _ hbd, mulSeminormOnFractions_div hv _ _ hb, mulSeminormOnFractions_div hv _ _ hd, hv.map_mul, hv.map_mul, div_mul_div_comm]

theorem mulSeminormOnFractions_add_le_max (hv : IsUltrametricMulSeminormLeOne v) (x : K) (hx : x ∈ localizationAt A (mulSeminormKer hv)) (y : K) (hy : y ∈ localizationAt A (mulSeminormKer hv)) :
    mulSeminormOnFractions v (x + y) ≤ max (mulSeminormOnFractions v x) (mulSeminormOnFractions v y) := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_mulSeminormKer_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.map_mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b + (c : K) / d = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_mulSeminorm_ne_zero hv hb) (coe_ne_zero_of_mulSeminorm_ne_zero hv hd)]
  have hpos : 0 < v b * v d :=
    mul_pos ((hv.nonneg b).lt_of_ne' hb) ((hv.nonneg d).lt_of_ne' hd)
  rw [e, mulSeminormOnFractions_div hv _ _ hbd, mulSeminormOnFractions_div hv _ _ hb, mulSeminormOnFractions_div hv _ _ hd, hv.map_mul b d, div_le_iff₀ hpos]
  calc v (a * d + b * c) ≤ max (v (a * d)) (v (b * c)) := hv.map_add_le_max _ _
    _ = max (v a / v b) (v c / v d) * (v b * v d) := by
      rw [hv.map_mul, hv.map_mul, max_mul_of_nonneg _ _ hpos.le]
      congr 1 <;> field_simp

noncomputable def ptOfMulSeminorm (hv : IsUltrametricMulSeminormLeOne v) : SeminormPoint k K where
  R := localizationAt A (mulSeminormKer hv)
  v := mulSeminormOnFractions v
  junk := fun x hx => by
    unfold mulSeminormOnFractions; rw [dif_neg]; exact fun h => hx ((mem_localizationAt_mulSeminormKer_iff hv).2 h)
  nonneg := mulSeminormOnFractions_nonneg hv
  one := mulSeminormOnFractions_one hv
  mul := mulSeminormOnFractions_mul hv
  add := mulSeminormOnFractions_add_le_max hv
  triv := fun c => by
    calc mulSeminormOnFractions v (algebraMap k K c) = v ⟨_, A.algebraMap_mem c⟩ := mulSeminormOnFractions_coe hv ⟨_, A.algebraMap_mem c⟩
      _ ≤ 1 := hv.le_one _
  supp := mulSeminormOnFractions_eq_zero_iff hv

theorem ptOfMulSeminorm_ring (hv : IsUltrametricMulSeminormLeOne v) : (ptOfMulSeminorm hv).R = localizationAt A (mulSeminormKer hv) := rfl
theorem ptOfMulSeminorm_v_coe (hv : IsUltrametricMulSeminormLeOne v) (a : A) : (ptOfMulSeminorm hv).v a = v a := mulSeminormOnFractions_coe hv a
theorem ptOfMulSeminorm_ring_mem_spec (hv : IsUltrametricMulSeminormLeOne v) : (ptOfMulSeminorm hv).R ∈ spec A := ⟨mulSeminormKer hv, mulSeminormKer_isPrime hv, rfl⟩
