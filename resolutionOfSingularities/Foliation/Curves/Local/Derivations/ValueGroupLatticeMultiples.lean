import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

namespace Foliation.Curves.Local.Derivations

open Polynomial

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : Foliation.Curves.Local.Derivations.MonomialFrame K}

theorem mem_addSubgroupClosure_range_iff_exists_int_sum {r : ℕ} (g : Fin r → ℝ) (p : ℝ) :
    p ∈ AddSubgroup.closure (Set.range g) ↔ ∃ c : Fin r → ℤ, ∑ i, (c i : ℝ) * g i = p := by
  constructor
  · intro hp
    induction hp using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy
      exact ⟨c + d, by simp [add_mul, Finset.sum_add_distrib]⟩
    | neg x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨-c, by simp [Finset.sum_neg_distrib]⟩
  · rintro ⟨c, rfl⟩
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← zsmul_eq_mul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

theorem exists_nat_mul_eq_int_sum_baseChart_exponent (hF : F.IsMonomialFrame) (b : Foliation.Curves.Local.Derivations.BaseChart F) (hb : b.IsBaseChart) {γ : ℝ}
    (hγ : γ ∈ Foliation.Curves.Local.Derivations.divisibleValueGroup K) : ∃ N : ℕ, 0 < N ∧ ∃ m : Fin F.valueRank → ℤ,
      (N : ℝ) * γ = ∑ i, (m i : ℝ) * b.exponent i := by
  have hspan := hF.valueCoord_span γ hγ
  clear hγ
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc⟩ := (Foliation.Curves.Local.Derivations.mem_addSubgroupClosure_range_iff_exists_int_sum b.exponent _).1 (hb.addValReal_valueCoord_mem_lattice i)
    exact ⟨1, one_pos, c, by simp [hc]⟩
  | zero => exact ⟨1, one_pos, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, hN1, m1, h1⟩ := hx
    obtain ⟨N2, hN2, m2, h2⟩ := hy
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, fun i => (N2 : ℤ) * m1 i + (N1 : ℤ) * m2 i, ?_⟩
    have e : ((N1 * N2 : ℕ) : ℝ) * (x + y) = (N2 : ℝ) * ((N1 : ℝ) * x) + (N1 : ℝ) * ((N2 : ℝ) * y) := by
      push_cast; ring
    rw [e, h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  | smul q x _ hx =>
    obtain ⟨N, hN, m, h⟩ := hx
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, fun i => q.num * m i, ?_⟩
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have := Rat.den_mul_eq_num q
      exact_mod_cast this
    have e : ((N * q.den : ℕ) : ℝ) * (q • x) = (q.num : ℝ) * ((N : ℝ) * x) := by
      rw [Rat.smul_def]; push_cast
      rw [← hq]; ring
    rw [e, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring

theorem valuePow_sum (hF : F.IsMonomialFrame) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Foliation.Curves.Local.Derivations.divisibleValueGroup K) : F.valuePow (∑ i ∈ s, f i) = ∏ i ∈ s, F.valuePow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Foliation.Curves.Local.Derivations.xpow_zero hF]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      hF.valuePow_add _ (hf a (Finset.mem_insert_self a s)) _
        (Submodule.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

end Foliation.Curves.Local.Derivations
