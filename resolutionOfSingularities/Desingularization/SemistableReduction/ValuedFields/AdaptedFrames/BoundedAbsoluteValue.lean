import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnitSubgroup
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure IsBoundedAbsoluteValue (A : Subring P) (g : P → PowerSeries P) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bd : ∀ y, unitSubgroup A y → bound 1 (g y)
  add : ∀ y y', unitSubgroup A y → unitSubgroup A y' → bound δ (g (y + y') - g y - g y')
  mul : ∀ y y', unitSubgroup A y → unitSubgroup A y' → bound δ (g (y * y') - g y * g y')
  one : bound δ (g 1 - 1)

section
variable {A : Subring P} {g : P → PowerSeries P} {δ : ℝ} (h : IsBoundedAbsoluteValue A g δ)
include h

theorem IsBoundedAbsoluteValue.zero : bound δ (g 0) := by
  have := h.add 0 0 Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives.unitSubgroup.zero Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives.unitSubgroup.zero
  rw [add_zero, sub_self, zero_sub] at this
  simpa using this.neg

theorem IsBoundedAbsoluteValue.sum {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, unitSubgroup A (t i)) :
    bound δ (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : unitSubgroup A (∑ i ∈ s, t i) := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives.unitSubgroup.sum s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have e : g (t a + ∑ i ∈ s, t i) - (g (t a) + ∑ i ∈ s, g (t i)) =
      (g (t a + ∑ i ∈ s, t i) - g (t a) - g (∑ i ∈ s, t i)) + (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.add _ _ (ht a (Finset.mem_insert_self a s)) hs).add
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

theorem IsBoundedAbsoluteValue.prod {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, unitSubgroup A (t i)) :
    bound δ (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : unitSubgroup A (∏ i ∈ s, t i) := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives.unitSubgroup.prod s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hta := ht a (Finset.mem_insert_self a s)
    have e : g (t a * ∏ i ∈ s, t i) - g (t a) * ∏ i ∈ s, g (t i) =
      (g (t a * ∏ i ∈ s, t i) - g (t a) * g (∏ i ∈ s, t i)) +
        g (t a) * (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.mul _ _ hta hs).add ((h.bd _ hta).mul_of_norm_le_one (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))

theorem IsBoundedAbsoluteValue.pow {y : P} (hy : unitSubgroup A y) (n : ℕ) : bound δ (g (y ^ n) - g y ^ n) := by
  simpa using h.prod (Finset.range n) (fun _ => y) fun _ _ => hy

theorem IsBoundedAbsoluteValue.term {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P} (hz : ∀ i, unitSubgroup A (z i))
    (hzs : ∀ i, bound 1 (zs i)) (hzz : ∀ i, bound δ (g (z i) - zs i)) (I : Fin s → Fin p) {c : P}
    (hc : unitSubgroup A c) : bound δ (g (monomial z I * c ^ p) - monomialMap zs I * g c ^ p) := by
  have hm : unitSubgroup A (monomial z I) := unitSubgroup.prod _ _ fun i _ => (hz i).pow _
  have e : g (monomial z I * c ^ p) - monomialMap zs I * g c ^ p =
      (g (monomial z I * c ^ p) - g (monomial z I) * g (c ^ p)) + (g (monomial z I) * g (c ^ p) - monomialMap zs I * g c ^ p) := by
    ring
  rw [e]
  refine (h.mul _ _ hm (hc.pow p)).add (isBounded_mul_sub (h.bd _ hm) (by simpa using (h.bd c hc).pow p) ?_ (h.pow hc p))
  have e2 : g (monomial z I) - monomialMap zs I = (g (∏ i, z i ^ (I i : ℕ)) - ∏ i, g (z i ^ (I i : ℕ))) +
      (∏ i, g (z i ^ (I i : ℕ)) - ∏ i, zs i ^ (I i : ℕ)) := by
    rw [monomialMap, monomial]; ring
  rw [e2]
  refine (h.prod _ _ fun i _ => (hz i).pow _).add (isBounded_prod_sub _ _ _ h.nonneg (fun i _ => h.bd _ ((hz i).pow _))
    (fun i _ => by simpa using (hzs i).pow (I i : ℕ)) fun i _ => ?_)
  have e3 : g (z i ^ (I i : ℕ)) - zs i ^ (I i : ℕ) = (g (z i ^ (I i : ℕ)) - g (z i) ^ (I i : ℕ)) +
      (g (z i) ^ (I i : ℕ) - zs i ^ (I i : ℕ)) := by ring
  rw [e3]
  exact (h.pow (hz i) _).add (isBounded_pow_sub h.nonneg (h.bd _ (hz i)) (hzs i) (hzz i) _)

end

noncomputable def normMap (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) : ℕ → P → PowerSeries P
  | 0, y => φ₁ y
  | n + 1, y => ∑ I : Fin s → Fin p, monomialMap zs I * normMap p A z zs φ₁ n (constantPart p A z y I) ^ p

theorem phi_iterate_zero (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : normMap p A z zs φ₁ 0 y = φ₁ y := rfl

theorem normMap_succ (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (n : ℕ) (y : P) : normMap p A z zs φ₁ (n + 1) y =
      ∑ I : Fin s → Fin p, monomialMap zs I * normMap p A z zs φ₁ n (constantPart p A z y I) ^ p := rfl

theorem one_lt_p [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : Hypotheses p P₀ N A z zs φ₁ ε)
include H

theorem Hypotheses.z_smul (i : Fin s) : zs i ∈ residueRing N ∧ bound 1 (zs i) := le_iff_forall_coeff.1 (H.zs i).1

theorem Hypotheses.monomial_mul_monomial (I : Fin s → Fin p) : monomialMap zs I ∈ residueRing N ∧ bound 1 (monomialMap zs I) :=
  ⟨prod_mem fun i _ => pow_mem (H.z_smul i).1 _, isBounded_prod _ _ fun i _ => by simpa using (H.z_smul i).2.pow (I i : ℕ)⟩

theorem Hypotheses.isUnit_z (i : Fin s) : unitSubgroup A (z i) := ⟨(H.pb.1 i).1, (H.pb.1 i).2⟩

theorem Hypotheses.analytic : IsBoundedAbsoluteValue A φ₁ ε where
  nonneg := H.h0
  bd y hy := (le_iff_forall_coeff.1 (H.a y hy.1 hy.2).1).2
  add y y' hy hy' := (le_iff_forall_coeff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).1).2
  mul y y' hy hy' := (le_iff_forall_coeff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).2).2
  one := by simpa using (le_iff_forall_coeff.1 (H.c 1 P₀.one_mem (by simp))).2

theorem Hypotheses.componentProj_mem {y : P} (hy : unitSubgroup A y) (I : Fin s → Fin p) : unitSubgroup A (constantPart p A z y I) :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives.componentProj_mem H.pb hy I (Fact.out : p.Prime).ne_zero

theorem Hypotheses.phi_iterate_mem (n : ℕ) {y : P} (hy : unitSubgroup A y) :
    normMap p A z zs φ₁ n y ∈ residueRing N ∧ bound 1 (normMap p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero => exact le_iff_forall_coeff.1 (H.a y hy.1 hy.2).1
  | succ n ih =>
    rw [normMap_succ]
    exact ⟨sum_mem fun I _ => mul_mem (H.monomial_mul_monomial I).1 (pow_mem (ih (H.componentProj_mem hy I)).1 _),
      isBounded_sum _ _ zero_le_one fun I _ => (H.monomial_mul_monomial I).2.mul_of_norm_le_one (by simpa using (ih (H.componentProj_mem hy I)).2.pow p)⟩

theorem Hypotheses.cauchySeq (n : ℕ) {y : P} (hy : unitSubgroup A y) :
    bound (ε ^ (p ^ n)) (normMap p A z zs φ₁ (n + 1) y - normMap p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_one, normMap_succ, phi_iterate_zero]
    have hy2 : φ₁ y = φ₁ (∑ I, monomial z I * constantPart p A z y I ^ p) := congrArg φ₁ (componentProj_spec H.pb hy.1).2
    have ht : ∀ I ∈ (Finset.univ : Finset (Fin s → Fin p)), unitSubgroup A (monomial z I * constantPart p A z y I ^ p) :=
      fun I _ => (monomial_mem H.pb I).mul ((H.componentProj_mem hy I).pow p)
    rw [hy2]
    have e : ∑ I, monomialMap zs I * normMap p A z zs φ₁ 0 (constantPart p A z y I) ^ p - φ₁ (∑ I, monomial z I * constantPart p A z y I ^ p) =
        -((φ₁ (∑ I, monomial z I * constantPart p A z y I ^ p) - ∑ I, φ₁ (monomial z I * constantPart p A z y I ^ p)) +
          ∑ I, (φ₁ (monomial z I * constantPart p A z y I ^ p) - monomialMap zs I * φ₁ (constantPart p A z y I) ^ p)) := by
      rw [Finset.sum_sub_distrib]; simp only [phi_iterate_zero]; ring
    rw [e]
    refine (H.analytic.sum _ _ ht).add (isBounded_sum _ _ H.h0 fun I _ => ?_) |>.neg
    exact H.analytic.term H.isUnit_z (fun i => (H.z_smul i).2) (fun i => (le_iff_forall_coeff.1 (H.zs i).2.2).2) I (H.componentProj_mem hy I)
  | succ n ih =>
    rw [normMap_succ, normMap_succ (n := n), ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← sub_pow_char]
    refine isBounded_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.monomial_mul_monomial I).2.mul_of_norm_le_one ?_
    rw [boundPow_succ]
    exact (ih (H.componentProj_mem hy I)).pow p

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
