import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataAtTorsorBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {K : Type u} [Field K] {n : ℕ}

noncomputable def laurentMonomial (x : Fin n → K) (T : K) (e : (Fin n → ℤ) × ℤ) : K := (∏ i, x i ^ e.1 i) * T ^ e.2

def IsInLogLattice (xs : Finset (Fin n)) (e : (Fin n → ℤ) × ℤ) : Prop := ∀ i, i ∉ xs → e.1 i = 0

variable {xs : Finset (Fin n)} {x : Fin n → K} {T : K}

theorem isInLogLattice_zero : IsInLogLattice xs 0 := fun _ _ => rfl

theorem isInLogLattice_add {e e' : (Fin n → ℤ) × ℤ} (h : IsInLogLattice xs e) (h' : IsInLogLattice xs e') : IsInLogLattice xs (e + e') := fun i hi => by
  simp [h i hi, h' i hi]

theorem isInLogLattice_neg {e : (Fin n → ℤ) × ℤ} (h : IsInLogLattice xs e) : IsInLogLattice xs (-e) := fun i hi => by simp [h i hi]

theorem isInLogLattice_sub {e e' : (Fin n → ℤ) × ℤ} (h : IsInLogLattice xs e) (h' : IsInLogLattice xs e') : IsInLogLattice xs (e - e') := fun i hi => by
  simp [h i hi, h' i hi]

theorem isInLogLattice_zsmul (z : ℤ) {e : (Fin n → ℤ) × ℤ} (h : IsInLogLattice xs e) : IsInLogLattice xs (z • e) := fun i hi => by simp [h i hi]

theorem isInLogLattice_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℤ) × ℤ) (h : ∀ l ∈ s, IsInLogLattice xs (f l)) :
    IsInLogLattice xs (∑ l ∈ s, f l) := fun i hi => by
  rw [Prod.fst_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun l hl => h l hl i hi)

theorem laurentMonomial_zero : laurentMonomial x T 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {e e' : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) (he' : IsInLogLattice xs e') :
    laurentMonomial x T (e + e') = laurentMonomial x T e * laurentMonomial x T e' := by
  unfold laurentMonomial
  have h1 : (∏ i, x i ^ (e + e').1 i) = (∏ i, x i ^ e.1 i) * ∏ i, x i ^ e'.1 i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ xs
    · rw [Prod.fst_add, Pi.add_apply, zpow_add₀ (hx i hi)]
    · simp [he i hi, he' i hi]
  rw [h1, Prod.snd_add, zpow_add₀ hT]; ring

theorem laurentMonomial_ne_zero (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : laurentMonomial x T e ≠ 0 := by
  unfold laurentMonomial
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ => ?_)) (zpow_ne_zero _ hT)
  by_cases hi : i ∈ xs
  · exact zpow_ne_zero _ (hx i hi)
  · rw [he i hi, zpow_zero]; exact one_ne_zero

theorem laurentMonomial_neg (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) :
    laurentMonomial x T (-e) = (laurentMonomial x T e)⁻¹ := by
  have h := laurentMonomial_add hx hT he (isInLogLattice_neg he)
  rw [add_neg_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem laurentMonomial_sub (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {e e' : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) (he' : IsInLogLattice xs e') :
    laurentMonomial x T (e - e') = laurentMonomial x T e / laurentMonomial x T e' := by
  rw [sub_eq_add_neg, laurentMonomial_add hx hT he (isInLogLattice_neg he'), laurentMonomial_neg hx hT he', div_eq_mul_inv]

theorem laurentMonomial_zsmul (z : ℤ) (e : (Fin n → ℤ) × ℤ) : laurentMonomial x T (z • e) = laurentMonomial x T e ^ z := by
  unfold laurentMonomial
  rw [mul_zpow, ← Finset.prod_zpow]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
  · rw [Prod.smul_snd, smul_eq_mul, mul_comm, zpow_mul]

theorem laurentMonomial_sum (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℤ) × ℤ)
    (h : ∀ l ∈ s, IsInLogLattice xs (f l)) : laurentMonomial x T (∑ l ∈ s, f l) = ∏ l ∈ s, laurentMonomial x T (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      laurentMonomial_add hx hT (h a (Finset.mem_insert_self a s)) (isInLogLattice_sum s f (fun l hl => h l (Finset.mem_insert_of_mem hl))),
      ih (fun l hl => h l (Finset.mem_insert_of_mem hl))]

theorem laurentMonomial_single (i : Fin n) : laurentMonomial x T ((Pi.single i 1 : Fin n → ℤ), (0 : ℤ)) = x i := by
  unfold laurentMonomial
  rw [zpow_zero, mul_one, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem laurentMonomial_zero_one : laurentMonomial x T ((0 : Fin n → ℤ), (1 : ℤ)) = T := by simp [laurentMonomial]

theorem isInLogLattice_single {i : Fin n} (hi : i ∈ xs) : IsInLogLattice xs ((Pi.single i 1 : Fin n → ℤ), (0 : ℤ)) := fun j hj => by
  have : j ≠ i := fun h => hj (h ▸ hi)
  simp [this]

def monomialGenerators (xs : Finset (Fin n)) (x : Fin n → K) (T : K) : Set K := x '' (xs : Set (Fin n)) ∪ {T}

theorem exists_laurentMonomial_of_mem_closure (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {y : K} (hy : y ∈ Submonoid.closure (monomialGenerators xs x T)) :
    ∃ e, IsInLogLattice xs e ∧ y = laurentMonomial x T e := by
  induction hy using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩ | hy
    · exact ⟨_, isInLogLattice_single hi, (laurentMonomial_single i).symm⟩
    · rw [Set.mem_singleton_iff.1 hy]; exact ⟨_, fun _ _ => rfl, laurentMonomial_zero_one.symm⟩
  | one => exact ⟨0, isInLogLattice_zero, laurentMonomial_zero.symm⟩
  | mul a b _ _ ha hb =>
    obtain ⟨e, he, rfl⟩ := ha
    obtain ⟨e', he', rfl⟩ := hb
    exact ⟨e + e', isInLogLattice_add he he', (laurentMonomial_add hx hT he he').symm⟩

theorem exists_laurentMonomial_of_mem_laurentMonomials (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0) {y : K} (hy : y ∈ laurentMonomials (monomialGenerators xs x T)) :
    ∃ e, IsInLogLattice xs e ∧ y = laurentMonomial x T e := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hy
  obtain ⟨e, he, rfl⟩ := exists_laurentMonomial_of_mem_closure hx hT ha
  obtain ⟨e', he', rfl⟩ := exists_laurentMonomial_of_mem_closure hx hT hb
  exact ⟨e - e', isInLogLattice_sub he he', (laurentMonomial_sub hx hT he he').symm⟩

def posPart (e : (Fin n → ℤ) × ℤ) : (Fin n → ℤ) × ℤ := (fun i => max (e.1 i) 0, max e.2 0)

theorem isInLogLattice_posPart {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : IsInLogLattice xs (posPart e) := fun i hi => by
  simp [posPart, he i hi]

theorem eq_posPart_sub_posPart_neg (e : (Fin n → ℤ) × ℤ) : e = posPart e - posPart (-e) := by
  ext i
  · simp only [posPart, Prod.fst_sub, Prod.fst_neg, Pi.sub_apply, Pi.neg_apply]; omega
  · simp only [posPart, Prod.snd_sub, Prod.snd_neg]; omega

theorem laurentMonomial_posPart_mem {k : Type u} [CommRing k] [Algebra k K] {R : Subalgebra k K} (hxR : ∀ i ∈ xs, x i ∈ R)
    (hTR : T ∈ R) {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : laurentMonomial x T (posPart e) ∈ R := by
  unfold laurentMonomial posPart
  refine R.mul_mem (R.prod_mem (fun i _ => ?_)) ?_
  · by_cases hi : i ∈ xs
    · show x i ^ max (e.1 i) 0 ∈ R
      rw [← Int.toNat_of_nonneg (le_max_right (e.1 i) 0), zpow_natCast]; exact R.pow_mem (hxR i hi) _
    · simp [he i hi]
  · show T ^ max e.2 0 ∈ R
    rw [← Int.toNat_of_nonneg (le_max_right e.2 0), zpow_natCast]; exact R.pow_mem hTR _

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
