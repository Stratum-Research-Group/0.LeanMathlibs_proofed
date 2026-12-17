import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedSeries
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure Hypotheses (p : ℕ) (P₀ N : Subfield P) (A : Subring P) {s : ℕ} (z : Fin s → P)
    (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (ε : ℝ) : Prop where
  scal : scalar p P₀
  h0A : P₀.toSubring ≤ A
  hAN : A ≤ N.toSubring
  hN : IsClosed (N : Set P)
  pb : IsRingOrthogonalBasis p A z
  h1 : ε < 1
  h0 : 0 ≤ ε
  a : ∀ y ∈ A, ‖y‖ ≤ 1 → RadiusLe N 1 (φ₁ y) ∧ ‖PowerSeries.coeff 0 (φ₁ y) - y‖ ≤ ε
  b : ∀ y ∈ A, ∀ y' ∈ A, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      RadiusLe N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ RadiusLe N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  c : ∀ c ∈ P₀, ‖c‖ ≤ 1 → RadiusLe N ε (φ₁ c - PowerSeries.C c)
  zs : ∀ i, RadiusLe N 1 (zs i) ∧ PowerSeries.coeff 0 (zs i) = z i ∧ RadiusLe N ε (φ₁ (z i) - zs i)

def unitSubgroup (A : Subring P) (y : P) : Prop := y ∈ A ∧ ‖y‖ ≤ 1

theorem unitSubgroup.add {A : Subring P} {y y' : P} (h : unitSubgroup A y) (h' : unitSubgroup A y') : unitSubgroup A (y + y') :=
  ⟨A.add_mem h.1 h'.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 h'.2)⟩

theorem unitSubgroup.mul {A : Subring P} {y y' : P} (h : unitSubgroup A y) (h' : unitSubgroup A y') : unitSubgroup A (y * y') :=
  ⟨A.mul_mem h.1 h'.1, by rw [norm_mul]; exact mul_le_one₀ h.2 (norm_nonneg _) h'.2⟩

theorem unitSubgroup.one {A : Subring P} : unitSubgroup A 1 := ⟨A.one_mem, by simp⟩

theorem unitSubgroup.zero {A : Subring P} : unitSubgroup A 0 := ⟨A.zero_mem, by simp⟩

theorem unitSubgroup.pow {A : Subring P} {y : P} (h : unitSubgroup A y) (n : ℕ) : unitSubgroup A (y ^ n) := by
  induction n with
  | zero => simpa using (unitSubgroup.one : unitSubgroup A 1)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem unitSubgroup.prod {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, unitSubgroup A (f i)) :
    unitSubgroup A (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (unitSubgroup.one : unitSubgroup A 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem unitSubgroup.sum {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, unitSubgroup A (f i)) :
    unitSubgroup A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (unitSubgroup.zero : unitSubgroup A 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

noncomputable def constantPart (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (y : P) : (Fin s → Fin p) → P :=
  open Classical in
  if h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, monomial z I * c I ^ p then h.choose else 0

section
variable {A : Subring P} {s : ℕ} {z : Fin s → P} (hR : IsRingOrthogonalBasis p A z)
include hR

theorem componentProj_spec {y : P} (hy : y ∈ A) : (∀ I, constantPart p A z y I ∈ A) ∧ y = ∑ I, monomial z I * constantPart p A z y I ^ p := by
  have h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, monomial z I * c I ^ p := hR.2.1 y hy
  unfold constantPart; rw [dif_pos h]; exact h.choose_spec

theorem monomial_mem (I : Fin s → Fin p) : unitSubgroup A (monomial z I) :=
  unitSubgroup.prod _ _ fun i _ => (show unitSubgroup A (z i) from ⟨(hR.1 i).1, (hR.1 i).2⟩).pow _

theorem componentProj_mem {y : P} (hy : unitSubgroup A y) (I : Fin s → Fin p) (hp : p ≠ 0) : unitSubgroup A (constantPart p A z y I) := by
  refine ⟨(componentProj_spec hR hy.1).1 I, ?_⟩
  have h := hR.2.2 (constantPart p A z y) (componentProj_spec hR hy.1).1 I
  rw [← (componentProj_spec hR hy.1).2] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp).1 (h.trans hy.2)

variable [CharP P p] [Fact p.Prime]

theorem componentProj_unique {y : P} (hy : y ∈ A) {c : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ A)
    (hyc : y = ∑ I, monomial z I * c I ^ p) : constantPart p A z y = c := by
  funext J
  have hd : ∀ I, c I - constantPart p A z y I ∈ A := fun I => A.sub_mem (hc I) ((componentProj_spec hR hy).1 I)
  have h := hR.2.2 (fun I => c I - constantPart p A z y I) hd J
  have e : ∑ I, monomial z I * (c I - constantPart p A z y I) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub]
    rw [Finset.sum_sub_distrib, ← hyc, ← (componentProj_spec hR hy).2, sub_self]
  rw [e, norm_zero] at h
  have h2 : ‖c J - constantPart p A z y J‖ ^ p = 0 := le_antisymm h (pow_nonneg (norm_nonneg _) _)
  rw [pow_eq_zero_iff (Fact.out : p.Prime).ne_zero, norm_eq_zero, sub_eq_zero] at h2
  exact h2.symm

theorem componentProj_add {y y' : P} (hy : y ∈ A) (hy' : y' ∈ A) :
    constantPart p A z (y + y') = fun I => constantPart p A z y I + constantPart p A z y' I := by
  refine componentProj_unique hR (A.add_mem hy hy') (fun I => A.add_mem ((componentProj_spec hR hy).1 I) ((componentProj_spec hR hy').1 I)) ?_
  simp_rw [add_pow_char, mul_add]
  rw [Finset.sum_add_distrib, ← (componentProj_spec hR hy).2, ← (componentProj_spec hR hy').2]

theorem componentProj_single {x : P} (hx : x ∈ A) (K : Fin s → Fin p) :
    constantPart p A z (monomial z K * x ^ p) = fun I => if I = K then x else 0 := by
  have hm : monomial z K * x ^ p ∈ A := A.mul_mem (monomial_mem hR K).1 (A.pow_mem hx _)
  refine componentProj_unique hR hm (fun I => by split_ifs; exacts [hx, A.zero_mem]) ?_
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp [apply_ite, zero_pow hp0]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
