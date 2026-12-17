import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormSeparation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

structure IsBoundedNonarchimedeanAbsValue (v : A → ℝ) : Prop where
  one : v 1 = 1
  zero : v 0 = 0
  mul : ∀ a b, v (a * b) = v a * v b
  add : ∀ a b, v (a + b) ≤ max (v a) (v b)
  nonneg : ∀ a, 0 ≤ v a
  le_one : ∀ a, v a ≤ 1

variable {v : A → ℝ}

def ker (hv : IsBoundedNonarchimedeanAbsValue v) : Ideal A where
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

theorem mem_ker (hv : IsBoundedNonarchimedeanAbsValue v) {a : A} : a ∈ ker hv ↔ v a = 0 := Iff.rfl

theorem ker_isPrime (hv : IsBoundedNonarchimedeanAbsValue v) : (ker hv).IsPrime := by
  refine ⟨?_, fun {a b} h => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ker, hv.one]; exact one_ne_zero
  · rw [mem_ker, hv.mul] at h; exact mul_eq_zero.1 h

theorem coe_ne_zero_of_ne_zero (hv : IsBoundedNonarchimedeanAbsValue v) {b : A} (hb : v b ≠ 0) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact hv.zero)

noncomputable def extendToFractionField (v : A → ℝ) (x : K) : ℝ := by
  classical
  exact if h : ∃ a b : A, v b ≠ 0 ∧ x = a / b then v h.choose / v h.choose_spec.choose else 0

theorem extendToFractionField_div (hv : IsBoundedNonarchimedeanAbsValue v) (a b : A) (hb : v b ≠ 0) : extendToFractionField v ((a : K) / b) = v a / v b := by
  have h : ∃ a' b' : A, v b' ≠ 0 ∧ (a : K) / b = a' / b' := ⟨a, b, hb, rfl⟩
  unfold extendToFractionField
  rw [dif_pos h]
  obtain ⟨hb', e⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hb')] at e
  have e' : a * h.choose_spec.choose = h.choose * b := Subtype.ext (by push_cast; exact e)
  have e'' := congrArg v e'
  rw [hv.mul, hv.mul] at e''
  rw [div_eq_div_iff hb' hb]
  linarith

theorem extendToFractionField_coe (hv : IsBoundedNonarchimedeanAbsValue v) (a : A) : extendToFractionField v a = v a := by
  have := extendToFractionField_div hv a 1 (by rw [hv.one]; exact one_ne_zero)
  simpa [hv.one] using this

theorem extendToFractionField_one (hv : IsBoundedNonarchimedeanAbsValue v) : extendToFractionField v 1 = 1 := by
  have := extendToFractionField_coe hv 1
  simpa [hv.one] using this

theorem mem_localizationAt_ker_iff (hv : IsBoundedNonarchimedeanAbsValue v) {x : K} : x ∈ localizationAt A (ker hv) ↔ ∃ a b : A, v b ≠ 0 ∧ x = a / b :=
  mem_localizationAt (ker_isPrime hv)

theorem extendToFractionField_nonneg (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) : 0 ≤ extendToFractionField v x := by
  unfold extendToFractionField; split_ifs
  · exact div_nonneg (hv.nonneg _) (hv.nonneg _)
  · exact le_rfl

theorem extendToFractionField_eq_zero_iff (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) :
    extendToFractionField v x = 0 ↔ ¬ IsUnitIn (localizationAt A (ker hv)) x := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  rw [extendToFractionField_div hv a b hb, div_eq_zero_iff]
  constructor
  · rintro (h | h) hu
    · obtain ⟨-, hne, hinv⟩ := hu
      obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_ker_iff hv).1 hinv
      have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
      have e1 : (1 : K) = ((a * c : A) : K) / ((b * d : A) : K) := by
        push_cast; rw [← div_mul_div_comm, ← e, mul_inv_cancel₀ hne]
      have := extendToFractionField_div hv (a * c) (b * d) hbd
      rw [← e1, hv.mul, h, zero_mul, zero_div, extendToFractionField_one hv] at this
      exact one_ne_zero this
    · exact hb h
  · intro hn; left; by_contra ha; apply hn
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_ne_zero hv ha) (coe_ne_zero_of_ne_zero hv hb), ?_⟩
    rw [inv_div]; exact (mem_localizationAt_ker_iff hv).2 ⟨b, a, ha, rfl⟩

theorem extendToFractionField_mul (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extendToFractionField v (x * y) = extendToFractionField v x * extendToFractionField v y := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b * ((c : K) / d) = ((a * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_mul_div_comm]
  rw [e, extendToFractionField_div hv _ _ hbd, extendToFractionField_div hv _ _ hb, extendToFractionField_div hv _ _ hd, hv.mul, hv.mul, div_mul_div_comm]

theorem extendToFractionField_add_le (hv : IsBoundedNonarchimedeanAbsValue v) (x : K) (hx : x ∈ localizationAt A (ker hv)) (y : K) (hy : y ∈ localizationAt A (ker hv)) :
    extendToFractionField v (x + y) ≤ max (extendToFractionField v x) (extendToFractionField v y) := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_ker_iff hv).1 hy
  have hbd : v (b * d) ≠ 0 := by rw [hv.mul]; exact mul_ne_zero hb hd
  have e : (a : K) / b + (c : K) / d = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_ne_zero hv hb) (coe_ne_zero_of_ne_zero hv hd)]
  have hpos : 0 < v b * v d :=
    mul_pos ((hv.nonneg b).lt_of_ne' hb) ((hv.nonneg d).lt_of_ne' hd)
  rw [e, extendToFractionField_div hv _ _ hbd, extendToFractionField_div hv _ _ hb, extendToFractionField_div hv _ _ hd, hv.mul b d, div_le_iff₀ hpos]
  calc v (a * d + b * c) ≤ max (v (a * d)) (v (b * c)) := hv.add _ _
    _ = max (v a / v b) (v c / v d) * (v b * v d) := by
      rw [hv.mul, hv.mul, max_mul_of_nonneg _ _ hpos.le]
      congr 1 <;> field_simp

noncomputable def toPoint (hv : IsBoundedNonarchimedeanAbsValue v) : SeminormPoint k K where
  R := localizationAt A (ker hv)
  v := extendToFractionField v
  junk := fun x hx => by
    unfold extendToFractionField; rw [dif_neg]; exact fun h => hx ((mem_localizationAt_ker_iff hv).2 h)
  nonneg := extendToFractionField_nonneg hv
  one := extendToFractionField_one hv
  mul := extendToFractionField_mul hv
  add := extendToFractionField_add_le hv
  triv := fun c => by
    calc extendToFractionField v (algebraMap k K c) = v ⟨_, A.algebraMap_mem c⟩ := extendToFractionField_coe hv ⟨_, A.algebraMap_mem c⟩
      _ ≤ 1 := hv.le_one _
  supp := extendToFractionField_eq_zero_iff hv

theorem toPoint_support (hv : IsBoundedNonarchimedeanAbsValue v) : (toPoint hv).R = localizationAt A (ker hv) := rfl
theorem toPoint_toFun_coe (hv : IsBoundedNonarchimedeanAbsValue v) (a : A) : (toPoint hv).v a = v a := extendToFractionField_coe hv a
theorem toPoint_support_mem_spec (hv : IsBoundedNonarchimedeanAbsValue v) : (toPoint hv).R ∈ spec A := ⟨ker hv, ker_isPrime hv, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
