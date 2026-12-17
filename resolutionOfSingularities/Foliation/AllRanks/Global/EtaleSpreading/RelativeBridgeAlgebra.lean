import Foliation.Statement.RationalCharts
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_of_forall_maximal_mem_localizationAt (S : Subalgebra k E) (x : E)
    (h : ∀ M : Ideal S, M.IsMaximal → x ∈ localizationAt S M) : x ∈ S := by
  classical
  let I : Ideal S :=
    { carrier := {b : S | (b : E) * x ∈ S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : S) : E) * x ∈ S
        rw [Subalgebra.coe_add, add_mul]; exact add_mem ha hb
      zero_mem' := by show ((0 : S) : E) * x ∈ S; rw [Subalgebra.coe_zero, zero_mul]; exact zero_mem _
      smul_mem' := fun c b hb => by
        show ((c * b : S) : E) * x ∈ S
        rw [Subalgebra.coe_mul, mul_assoc]; exact mul_mem c.2 hb }
  by_cases h1 : (1 : S) ∈ I
  · have : ((1 : S) : E) * x ∈ S := h1
    rwa [Subalgebra.coe_one, one_mul] at this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (fun e => h1 (e ▸ Submodule.mem_top))
    obtain ⟨a, b, hb, e⟩ := (Local.Slicing.mem_localizationAt_iff S M hM.isPrime x).1 (h M hM)
    have hb0 : (b : E) ≠ 0 := fun h0 => hb (by
      have : b = 0 := Subtype.ext h0
      rw [this]; exact zero_mem _)
    refine absurd (hIM ?_) hb
    show (b : E) * x ∈ S
    rw [e, mul_div_cancel₀ _ hb0]; exact a.2

theorem isIntegral_of_pow_mem {O : Subalgebra k E} {m : ℕ} (hm : 0 < m) {z : E} (h : z ^ m ∈ O) :
    IsIntegral O z :=
  IsIntegral.of_pow hm (by
    have := isIntegral_algebraMap (R := O) (A := E) (x := (⟨z ^ m, h⟩ : O))
    exact this)

theorem centreMonomial_of_rescaledRoots (K : IntermediateField k E) (O : Subalgebra k E) {r : ℕ} (n ups n' : Fin r → E) (m : ℕ)
    (hm : 0 < m) (fπ : E) (hfπ : fπ ∈ K) (hn' : ∀ i, n' i = ups i * n i)
    (hu : ∀ i, ups i ^ m ∈ O ∧ ups i ^ m ≠ 0 ∧ (ups i ^ m)⁻¹ ∈ O) (a : Fin r → ℕ)
    (h : ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal →
      ∃ w ∈ localizationAt (kummerNormalization K O n m) M, w⁻¹ ∈ localizationAt (kummerNormalization K O n m) M ∧ fπ = w * ∏ i, n i ^ a i) :
    ∀ M : Ideal (kummerNormalization K O n' m), M.IsMaximal →
      ∃ w ∈ localizationAt (kummerNormalization K O n' m) M, w⁻¹ ∈ localizationAt (kummerNormalization K O n' m) M ∧ fπ = w * ∏ i, n' i ^ a i := by
  classical
  set P := ∏ i, n i ^ a i with hP

  obtain ⟨z, hz, hzi, hfz, hz0⟩ : ∃ z : E, IsIntegral O z ∧ IsIntegral O z⁻¹ ∧ fπ = z * P ∧ (P = 0 → z = 0) := by
    obtain ⟨M0, hM0⟩ := Ideal.exists_maximal (kummerNormalization K O n m)
    obtain ⟨w0, -, -, e0⟩ := h M0 hM0
    by_cases hP0 : P = 0
    · refine ⟨0, isIntegral_zero, by rw [inv_zero]; exact isIntegral_zero, ?_⟩
      exact ⟨by rw [e0, hP0, mul_zero, mul_zero], fun _ => rfl⟩
    · have hall : ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal →
          fπ / P ∈ localizationAt (kummerNormalization K O n m) M ∧ (fπ / P)⁻¹ ∈ localizationAt (kummerNormalization K O n m) M := by
        intro M hM
        obtain ⟨w, hw, hwi, e⟩ := h M hM
        have : fπ / P = w := by rw [e, mul_div_cancel_right₀ _ hP0]
        rw [this]; exact ⟨hw, hwi⟩
      have h1 := mem_of_forall_maximal_mem_localizationAt _ _ fun M hM => (hall M hM).1
      have h2 := mem_of_forall_maximal_mem_localizationAt _ _ fun M hM => (hall M hM).2
      exact ⟨fπ / P, h1.1, h2.1, by rw [div_mul_cancel₀ _ hP0], fun h => absurd h hP0⟩

  have hups0 : ∀ i, ups i ≠ 0 := fun i h0 => (hu i).2.1 (by rw [h0, zero_pow hm.ne'])
  have hupI : ∀ i, IsIntegral O (ups i) := fun i => isIntegral_of_pow_mem hm (hu i).1
  have hupI' : ∀ i, IsIntegral O (ups i)⁻¹ := fun i => isIntegral_of_pow_mem hm (by rw [inv_pow]; exact (hu i).2.2)
  set U := ∏ i, ups i ^ a i with hU
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hups0 i)
  have hP' : ∏ i, n' i ^ a i = U * P := by
    rw [hU, hP, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hn', mul_pow]
  let w' : E := z * U⁻¹
  have hUI : IsIntegral O U := IsIntegral.prod _ fun i _ => (hupI i).pow _
  have hUI' : IsIntegral O U⁻¹ := by
    rw [hU, ← Finset.prod_inv_distrib]
    exact IsIntegral.prod _ fun i _ => by rw [← inv_pow]; exact (hupI' i).pow _
  have hw'I : IsIntegral O w' := hz.mul hUI'
  have hw'I' : IsIntegral O w'⁻¹ := by
    show IsIntegral O (z * U⁻¹)⁻¹
    rw [mul_inv, inv_inv]; exact hzi.mul hUI
  have he : fπ = w' * ∏ i, n' i ^ a i := by
    rw [hP', hfz]; show z * P = z * U⁻¹ * (U * P); field_simp

  have hK : ∀ x : E, x ∈ K → x ∈ kummerExtension K n' m := fun x hx =>
    (IntermediateField.adjoin K (Set.range n' ∪ {z : E | z ^ m = 1})).algebraMap_mem ⟨x, hx⟩
  have hn'K : ∀ i, n' i ∈ kummerExtension K n' m := fun i =>
    IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
  have hQK : ∏ i, n' i ^ a i ∈ kummerExtension K n' m := prod_mem fun i _ => pow_mem (hn'K i) _
  have hw'K : w' ∈ kummerExtension K n' m ∧ w'⁻¹ ∈ kummerExtension K n' m := by
    by_cases hQ : ∏ i, n' i ^ a i = 0
    · have hP0 : P = 0 := by rw [hP'] at hQ; exact (mul_eq_zero.1 hQ).resolve_left hU0
      have hw0 : w' = 0 := by show z * U⁻¹ = 0; rw [hz0 hP0, zero_mul]
      rw [hw0, inv_zero]; exact ⟨zero_mem _, zero_mem _⟩
    · have e' : w' = fπ / ∏ i, n' i ^ a i := by rw [he, mul_div_cancel_right₀ _ hQ]
      rw [e', inv_div]
      exact ⟨div_mem (hK _ hfπ) hQK, div_mem hQK (hK _ hfπ)⟩
  intro M hM
  have hmem : ∀ x : E, IsIntegral O x → x ∈ kummerExtension K n' m → x ∈ localizationAt (kummerNormalization K O n' m) M := fun x h1 h2 =>
    Local.Slicing.le_localizationAt _ M hM.isPrime (show x ∈ kummerNormalization K O n' m from ⟨h1, h2⟩)
  exact ⟨w', hmem _ hw'I hw'K.1, hmem _ hw'I' hw'K.2, he⟩

end Foliation.AllRanks.Global.EtaleSpreading
