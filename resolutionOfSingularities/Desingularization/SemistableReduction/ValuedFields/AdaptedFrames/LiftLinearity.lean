import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedAbsoluteValue
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def linearMap (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : PowerSeries P := seqLimit fun n => normMap p A z zs φ₁ n y

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : Hypotheses p P₀ N A z zs φ₁ ε)
include H

theorem Hypotheses.lift_mem {y : P} (hy : unitSubgroup A y) : linearMap p A z zs φ₁ y ∈ residueRing N :=
  seqLimit_mem H.h0 H.h1 (one_lt_p (p := p)) H.hN (fun n => H.cauchySeq n hy) fun n => (H.phi_iterate_mem n hy).1

theorem Hypotheses.norm_lift_sub_lift_le (n : ℕ) {y : P} (hy : unitSubgroup A y) :
    bound (ε ^ (p ^ n)) (linearMap p A z zs φ₁ y - normMap p A z zs φ₁ n y) :=
  seqLimit_isBounded H.h0 H.h1 (one_lt_p (p := p)) (fun n => H.cauchySeq n hy) n

theorem Hypotheses.norm_lift_le_of_near_zero {y : P} (hy : unitSubgroup A y) : bound ε (linearMap p A z zs φ₁ y - φ₁ y) := by
  simpa [phi_iterate_zero] using H.norm_lift_sub_lift_le 0 hy

theorem Hypotheses.norm_lift_le {y : P} (hy : unitSubgroup A y) : bound 1 (linearMap p A z zs φ₁ y) := by
  have e : linearMap p A z zs φ₁ y = (linearMap p A z zs φ₁ y - φ₁ y) + φ₁ y := by ring
  rw [e]
  exact ((H.norm_lift_le_of_near_zero hy).mono H.h1.le).add (H.analytic.bd y hy)

theorem Hypotheses.isInvariant {y : P} (hy : unitSubgroup A y) :
    linearMap p A z zs φ₁ y = ∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y I) ^ p := by
  refine sub_eq_zero.1 (eq_zero_of_isBounded H.h0 H.h1 (one_lt_p (p := p)) fun n => ?_)
  have e : linearMap p A z zs φ₁ y - ∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y I) ^ p =
      (linearMap p A z zs φ₁ y - normMap p A z zs φ₁ (n + 1) y) +
      ∑ I, monomialMap zs I * (normMap p A z zs φ₁ n (constantPart p A z y I) - linearMap p A z zs φ₁ (constantPart p A z y I)) ^ p := by
    rw [normMap_succ]; simp_rw [sub_pow_char, mul_sub]; rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine ((H.norm_lift_sub_lift_le (n + 1) hy).mono (boundPow_antitone H.h0 H.h1 (one_lt_p (p := p)) (Nat.le_succ n))).add
    (isBounded_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.monomial_mul_monomial I).2.mul_of_norm_le_one ?_)
  have h := (H.norm_lift_sub_lift_le n (H.componentProj_mem hy I)).neg
  rw [neg_sub] at h
  refine (h.pow p).mono ?_
  rw [← boundPow_succ]; exact boundPow_antitone H.h0 H.h1 (one_lt_p (p := p)) (Nat.le_succ n)

theorem Hypotheses.lift_add_sub_add (n : ℕ) : ∀ y y', unitSubgroup A y → unitSubgroup A y' →
    bound (ε ^ (p ^ n)) (linearMap p A z zs φ₁ (y + y') - linearMap p A z zs φ₁ y - linearMap p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : linearMap p A z zs φ₁ (y + y') - linearMap p A z zs φ₁ y - linearMap p A z zs φ₁ y' =
        (linearMap p A z zs φ₁ (y + y') - φ₁ (y + y')) - (linearMap p A z zs φ₁ y - φ₁ y) -
        (linearMap p A z zs φ₁ y' - φ₁ y') + (φ₁ (y + y') - φ₁ y - φ₁ y') := by ring
    rw [e]
    exact (((H.norm_lift_le_of_near_zero (hy.add hy')).sub (H.norm_lift_le_of_near_zero hy)).sub (H.norm_lift_le_of_near_zero hy')).add
      (H.analytic.add y y' hy hy')
  | succ n ih =>
    intro y y' hy hy'
    rw [H.isInvariant (hy.add hy'), H.isInvariant hy, H.isInvariant hy', componentProj_add H.pb hy.1 hy'.1]
    have e : ∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y I + constantPart p A z y' I) ^ p -
        ∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y I) ^ p -
        ∑ I, monomialMap zs I * linearMap p A z zs φ₁ (constantPart p A z y' I) ^ p = ∑ I, monomialMap zs I *
          (linearMap p A z zs φ₁ (constantPart p A z y I + constantPart p A z y' I) - linearMap p A z zs φ₁ (constantPart p A z y I) -
            linearMap p A z zs φ₁ (constantPart p A z y' I)) ^ p := by
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine isBounded_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.monomial_mul_monomial I).2.mul_of_norm_le_one ?_
    rw [boundPow_succ]
    exact (ih _ _ (H.componentProj_mem hy I) (H.componentProj_mem hy' I)).pow p

theorem Hypotheses.lift_add {y y' : P} (hy : unitSubgroup A y) (hy' : unitSubgroup A y') :
    linearMap p A z zs φ₁ (y + y') = linearMap p A z zs φ₁ y + linearMap p A z zs φ₁ y' := by
  have := eq_zero_of_isBounded H.h0 H.h1 (one_lt_p (p := p)) fun n => H.lift_add_sub_add n y y' hy hy'
  rw [sub_sub, sub_eq_zero] at this; exact this

theorem Hypotheses.lift_zero : linearMap p A z zs φ₁ 0 = 0 := by
  have := H.lift_add (unitSubgroup.zero (A := A)) unitSubgroup.zero
  rw [add_zero] at this
  simpa using this

theorem Hypotheses.lift_sum {ι : Type*} (t : Finset ι) (f : ι → P) (hf : ∀ i ∈ t, unitSubgroup A (f i)) :
    linearMap p A z zs φ₁ (∑ i ∈ t, f i) = ∑ i ∈ t, linearMap p A z zs φ₁ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.lift_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      H.lift_add (hf a (Finset.mem_insert_self a t))
        (unitSubgroup.sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem Hypotheses.lift_single (K : Fin s → Fin p) {x : P} (hx : unitSubgroup A x) :
    linearMap p A z zs φ₁ (monomial z K * x ^ p) = monomialMap zs K * linearMap p A z zs φ₁ x ^ p := by
  rw [H.isInvariant ((monomial_mem H.pb K).mul (hx.pow p)), componentProj_single H.pb hx.1 K]
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI
    simp only [if_neg hI, H.lift_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

theorem Hypotheses.lift_const_sub (n : ℕ) : ∀ c ∈ P₀, ‖c‖ ≤ 1 →
    bound (ε ^ (p ^ n)) (linearMap p A z zs φ₁ c - PowerSeries.C c) := by
  induction n with
  | zero =>
    intro c hc hc1
    rw [pow_zero, pow_one]
    have hU : unitSubgroup A c := ⟨H.h0A hc, hc1⟩
    have e : linearMap p A z zs φ₁ c - PowerSeries.C c =
        (linearMap p A z zs φ₁ c - φ₁ c) + (φ₁ c - PowerSeries.C c) := by ring
    rw [e]
    exact (H.norm_lift_le_of_near_zero hU).add (le_iff_forall_coeff.1 (H.c c hc hc1)).2
  | succ n ih =>
    intro c hc hc1
    obtain ⟨c', hc', hcc⟩ := H.scal.1 c hc
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hc'1 : ‖c'‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg c') hp0, ← norm_pow, hcc]; exact hc1
    have hU' : unitSubgroup A c' := ⟨H.h0A hc', hc'1⟩
    have e1 : c = monomial z (fun _ => (⟨0, by omega⟩ : Fin p)) * c' ^ p := by
      rw [monomial_eq, monomialRing_zero, one_mul, hcc]
    have e2 : linearMap p A z zs φ₁ c = linearMap p A z zs φ₁ c' ^ p := by
      rw [e1, H.lift_single _ hU', monomialRing_zero, one_mul]
    rw [e2, ← hcc, map_pow, ← sub_pow_char, boundPow_succ]
    exact (ih c' hc' hc'1).pow p

theorem Hypotheses.lift_const {c : P} (hc : c ∈ P₀) (hc1 : ‖c‖ ≤ 1) : linearMap p A z zs φ₁ c = PowerSeries.C c :=
  sub_eq_zero.1 (eq_zero_of_isBounded H.h0 H.h1 (one_lt_p (p := p)) fun n => H.lift_const_sub n c hc hc1)

theorem Hypotheses.lift_one : linearMap p A z zs φ₁ 1 = 1 := by
  rw [H.lift_const P₀.one_mem (by simp), map_one]

theorem Hypotheses.lift_monomial (E : Fin s → Fin p) : linearMap p A z zs φ₁ (monomial z E) = monomialMap zs E := by
  have := H.lift_single E (unitSubgroup.one (A := A))
  rwa [one_pow, mul_one, H.lift_one, one_pow, mul_one] at this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
