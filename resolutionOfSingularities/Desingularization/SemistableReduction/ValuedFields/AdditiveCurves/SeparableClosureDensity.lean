import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DualNonvanishing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.SemistableReductionInvariant.SemistableReductionInvariant
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isSeparable_pow {M : IntermediateField k Ω} {c : Ω} (hc : IsIntegral M c) :
    ∃ n : ℕ, IsSeparable M (c ^ p ^ n) := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible (p := p) (minpoly.irreducible hc)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : aeval (c ^ p ^ n) g = 0 := by
    rw [← expand_aeval, hgf, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd M _ h0)

theorem prod_le_of_forall {s : Multiset Ω} {r : ℝ≥0} (h : ∀ a ∈ s, r ≤ w a) :
    r ^ Multiset.card s ≤ (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ, mul_comm]
    exact mul_le_mul' (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem exists_root_small_valuation [IsAlgClosed Ω] (q : ℕ) (hq : 2 ≤ q) (e c : Ω) (ε : ℝ≥0)
    (he : w e * w c < ε ^ q) :
    ∃ y : Ω, y ^ q - e * y - e * c = 0 ∧ w y < ε := by
  set H : Polynomial Ω := X ^ q - (C e * X + C (e * c))
  have hdeg1 : (C e * X + C (e * c) : Polynomial Ω).degree < (q : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le e).trans_lt (by exact_mod_cast (by omega : 1 < q))
    · exact (degree_C_le).trans_lt (by exact_mod_cast (by omega : 0 < q))
  have hmon : H.Monic := monic_X_pow_sub hdeg1
  have hnd : H.natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    by_cases h0 : (C e * X + C (e * c) : Polynomial Ω) = 0
    · rw [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).2 hdeg1
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := H))
  by_contra hno
  push Not at hno
  have hall : ∀ a ∈ H.roots, ε ≤ w a := by
    intro a ha
    have hr : H.IsRoot a := (mem_roots hmon.ne_zero).1 ha
    refine hno a ?_
    have := hr.eq_zero
    simp only [H, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at this
    linear_combination this
  have h0 := congrArg (eval 0) hfac
  rw [hmon.leadingCoeff, C_1, one_mul, eval_multiset_prod, Multiset.map_map] at h0
  have hev : eval 0 H = -(e * c) := by
    simp only [H, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [zero_pow (by omega)]; ring
  rw [hev] at h0
  have hw := congrArg w h0
  rw [Valuation.map_neg, map_mul, map_multiset_prod, Multiset.map_map] at hw
  have hprod : (H.roots.map (w ∘ eval 0 ∘ fun a => X - C a)) = H.roots.map w := by
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  rw [hprod] at hw
  have := prod_le_of_forall hall
  rw [IsAlgClosed.card_roots_eq_natDegree, hnd, hw] at this
  exact absurd (this.trans_lt he) (lt_irrefl _)

end

section
variable (p : ℕ) [Fact p.Prime] [CharP k p]
open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableReductionInvariant

include p in
theorem dense_separableClosure [IsAlgClosed Ω] {M : IntermediateField k Ω} {ε0 : Ω} (hε0 : ε0 ∈ semistableReductionInvariant M)
    (h0 : 0 < w ε0) (h1 : w ε0 < 1) {c : Ω} (hc : IsIntegral M c) : MemAlgebraicClosure w (semistableReductionInvariant M) c := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hp : p.Prime := Fact.out
  intro ε hε
  obtain ⟨n, hn⟩ := isSeparable_pow p hc
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · refine ⟨c, mem_iff.2 (by simpa using hn), by rw [sub_self, map_zero]; exact hε⟩
  by_cases hc0 : c = 0
  · exact ⟨0, (semistableReductionInvariant M).zero_mem, by rw [hc0, sub_zero, map_zero]; exact hε⟩
  set q := p ^ n
  have hq : 2 ≤ q := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hnpos
  have hwc : 0 < w c := (Valuation.pos_iff w).2 hc0
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos (pow_pos hε q) hwc) h1
  set e := ε0 ^ N
  have heM : e ∈ semistableReductionInvariant M := pow_mem hε0 N
  have he : w e * w c < ε ^ q := by
    rw [map_pow]; exact (lt_div_iff₀ hwc).1 hN
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he
    have : w ε0 ^ N = 0 := by rw [← map_pow]; exact (by rw [show ε0 ^ N = e from rfl, h, map_zero])
    exact absurd this (pow_pos h0 N).ne'
  obtain ⟨y, hy, hwy⟩ := exists_root_small_valuation q hq e c ε he
  set s := c + y
  have hcq : c ^ q ∈ semistableReductionInvariant M := mem_iff.2 hn
  have hs : s ^ q - e * s - c ^ q = 0 := by
    simp only [s, q]; rw [add_pow_char_pow]; linear_combination hy
  set K := semistableReductionInvariant M
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set Gm : Polynomial K := X ^ q - C (⟨e, heM⟩ : K) * X - C (⟨c ^ q, hcq⟩ : K)
  have hqK : (q : K) = 0 := by
    simp only [q]; push_cast; rw [CharP.cast_eq_zero, zero_pow hnpos.ne']
  have hder : derivative Gm = -C (⟨e, heM⟩ : K) := by
    simp only [Gm, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
    rw [hqK]; simp
  have hunit : IsUnit (-C (⟨e, heM⟩ : K)) := by
    refine (isUnit_C.2 (Ne.isUnit ?_)).neg
    intro h; exact he0 (congrArg Subtype.val h)
  have hsepG : Gm.Separable := by
    unfold Polynomial.Separable; rw [hder]
    obtain ⟨u, hu⟩ := hunit
    exact ⟨0, ↑u⁻¹, by rw [← hu]; simp⟩
  have hGs : aeval s Gm = 0 := by
    simp only [Gm, map_sub, map_mul, aeval_X_pow, aeval_C, aeval_X, IntermediateField.algebraMap_apply]
    exact hs
  have hsep : IsSeparable K s := hsepG.of_dvd (minpoly.dvd K s hGs)
  refine ⟨s, separates hsep, ?_⟩
  rw [show c - s = -y by simp [s], Valuation.map_neg]; exact hwy

def integralClosureField (F : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {a | MemAlgebraicClosure w F a}
  mul_mem' ha hb := mem_closure_mul ha hb
  one_mem' := mem_closure_of_mem F.one_mem
  add_mem' ha hb := mem_closure_add ha hb
  zero_mem' := mem_closure_of_mem F.zero_mem
  algebraMap_mem' c := mem_closure_of_mem (F.algebraMap_mem c)
  inv_mem' _ ha := mem_closure_inv ha

theorem mem_closure_mono {F F' : IntermediateField k Ω} (h : F ≤ F') {a : Ω} (ha : MemAlgebraicClosure w F a) :
    MemAlgebraicClosure w F' a := fun ε hε => by
  obtain ⟨c, hc, hlt⟩ := ha ε hε; exact ⟨c, h hc, hlt⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
