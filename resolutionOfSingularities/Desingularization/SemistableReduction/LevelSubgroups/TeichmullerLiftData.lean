import Desingularization.SemistableReduction.LevelSubgroups.CoefficientNormBounds
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure TeichmullerLiftHypotheses (p : ℕ) (P₀ N : Subfield P) (A : Subring P) {s : ℕ} (z : Fin s → P)
    (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (ε : ℝ) : Prop where
  scal : IsPerfectFullValueGroup p P₀
  h0A : P₀.toSubring ≤ A
  hAN : A ≤ N.toSubring
  hN : IsClosed (N : Set P)
  pb : IsOrthonormalPBasis p A z
  h1 : ε < 1
  h0 : 0 ≤ ε
  a : ∀ y ∈ A, ‖y‖ ≤ 1 → IsRestrictedGaussNormLE N 1 (φ₁ y) ∧ ‖PowerSeries.coeff 0 (φ₁ y) - y‖ ≤ ε
  b : ∀ y ∈ A, ∀ y' ∈ A, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      IsRestrictedGaussNormLE N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ IsRestrictedGaussNormLE N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  c : ∀ c ∈ P₀, ‖c‖ ≤ 1 → IsRestrictedGaussNormLE N ε (φ₁ c - PowerSeries.C c)
  zs : ∀ i, IsRestrictedGaussNormLE N 1 (zs i) ∧ PowerSeries.coeff 0 (zs i) = z i ∧ IsRestrictedGaussNormLE N ε (φ₁ (z i) - zs i)

def InUnitBall (A : Subring P) (y : P) : Prop := y ∈ A ∧ ‖y‖ ≤ 1

theorem InUnitBall.add {A : Subring P} {y y' : P} (h : InUnitBall A y) (h' : InUnitBall A y') : InUnitBall A (y + y') :=
  ⟨A.add_mem h.1 h'.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 h'.2)⟩

theorem InUnitBall.mul {A : Subring P} {y y' : P} (h : InUnitBall A y) (h' : InUnitBall A y') : InUnitBall A (y * y') :=
  ⟨A.mul_mem h.1 h'.1, by rw [norm_mul]; exact mul_le_one₀ h.2 (norm_nonneg _) h'.2⟩

theorem InUnitBall.one {A : Subring P} : InUnitBall A 1 := ⟨A.one_mem, by simp⟩

theorem InUnitBall.zero {A : Subring P} : InUnitBall A 0 := ⟨A.zero_mem, by simp⟩

theorem InUnitBall.pow {A : Subring P} {y : P} (h : InUnitBall A y) (n : ℕ) : InUnitBall A (y ^ n) := by
  induction n with
  | zero => simpa using (InUnitBall.one : InUnitBall A 1)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem InUnitBall.prod {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, InUnitBall A (f i)) :
    InUnitBall A (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InUnitBall.one : InUnitBall A 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InUnitBall.sum {A : Subring P} {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, InUnitBall A (f i)) :
    InUnitBall A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (InUnitBall.zero : InUnitBall A 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

noncomputable def pBasisCoeff (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (y : P) : (Fin s → Fin p) → P :=
  open Classical in
  if h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, basisMonomial z I * c I ^ p then h.choose else 0

section
variable {A : Subring P} {s : ℕ} {z : Fin s → P} (hR : IsOrthonormalPBasis p A z)
include hR

theorem pBasisCoeff_mem_and_eq_sum {y : P} (hy : y ∈ A) : (∀ I, pBasisCoeff p A z y I ∈ A) ∧ y = ∑ I, basisMonomial z I * pBasisCoeff p A z y I ^ p := by
  have h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, basisMonomial z I * c I ^ p := hR.2.1 y hy
  unfold pBasisCoeff; rw [dif_pos h]; exact h.choose_spec

theorem inUnitBall_basisMonomial (I : Fin s → Fin p) : InUnitBall A (basisMonomial z I) :=
  InUnitBall.prod _ _ fun i _ => (show InUnitBall A (z i) from ⟨(hR.1 i).1, (hR.1 i).2⟩).pow _

theorem inUnitBall_pBasisCoeff {y : P} (hy : InUnitBall A y) (I : Fin s → Fin p) (hp : p ≠ 0) : InUnitBall A (pBasisCoeff p A z y I) := by
  refine ⟨(pBasisCoeff_mem_and_eq_sum hR hy.1).1 I, ?_⟩
  have h := hR.2.2 (pBasisCoeff p A z y) (pBasisCoeff_mem_and_eq_sum hR hy.1).1 I
  rw [← (pBasisCoeff_mem_and_eq_sum hR hy.1).2] at h
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp).1 (h.trans hy.2)

variable [CharP P p] [Fact p.Prime]

theorem pBasisCoeff_unique {y : P} (hy : y ∈ A) {c : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ A)
    (hyc : y = ∑ I, basisMonomial z I * c I ^ p) : pBasisCoeff p A z y = c := by
  funext J
  have hd : ∀ I, c I - pBasisCoeff p A z y I ∈ A := fun I => A.sub_mem (hc I) ((pBasisCoeff_mem_and_eq_sum hR hy).1 I)
  have h := hR.2.2 (fun I => c I - pBasisCoeff p A z y I) hd J
  have e : ∑ I, basisMonomial z I * (c I - pBasisCoeff p A z y I) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub]
    rw [Finset.sum_sub_distrib, ← hyc, ← (pBasisCoeff_mem_and_eq_sum hR hy).2, sub_self]
  rw [e, norm_zero] at h
  have h2 : ‖c J - pBasisCoeff p A z y J‖ ^ p = 0 := le_antisymm h (pow_nonneg (norm_nonneg _) _)
  rw [pow_eq_zero_iff (Fact.out : p.Prime).ne_zero, norm_eq_zero, sub_eq_zero] at h2
  exact h2.symm

theorem pBasisCoeff_add {y y' : P} (hy : y ∈ A) (hy' : y' ∈ A) :
    pBasisCoeff p A z (y + y') = fun I => pBasisCoeff p A z y I + pBasisCoeff p A z y' I := by
  refine pBasisCoeff_unique hR (A.add_mem hy hy') (fun I => A.add_mem ((pBasisCoeff_mem_and_eq_sum hR hy).1 I) ((pBasisCoeff_mem_and_eq_sum hR hy').1 I)) ?_
  simp_rw [add_pow_char, mul_add]
  rw [Finset.sum_add_distrib, ← (pBasisCoeff_mem_and_eq_sum hR hy).2, ← (pBasisCoeff_mem_and_eq_sum hR hy').2]

theorem pBasisCoeff_basisMonomial_mul_pow {x : P} (hx : x ∈ A) (K : Fin s → Fin p) :
    pBasisCoeff p A z (basisMonomial z K * x ^ p) = fun I => if I = K then x else 0 := by
  have hm : basisMonomial z K * x ^ p ∈ A := A.mul_mem (inUnitBall_basisMonomial hR K).1 (A.pow_mem hx _)
  refine pBasisCoeff_unique hR hm (fun I => by split_ifs; exacts [hx, A.zero_mem]) ?_
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp [apply_ite, zero_pow hp0]

end

end Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
