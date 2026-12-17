import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {k : Type u} [Field k] [Algebra k Ω]

def MemPBasisSpan (p : ℕ) (X : Set Ω) {N : ℕ} (τ : Fin N → Ω) (y : Ω) : Prop :=
  ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ X) ∧ y = ∑ I, pMonomial p τ I * c I ^ p

theorem memPBasisSpan_zero (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) : MemPBasisSpan p (X : Set Ω) τ 0 :=
  ⟨fun _ => 0, fun _ => X.zero_mem, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem memPBasisSpan_add (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {y y' : Ω} (h : MemPBasisSpan p (X : Set Ω) τ y)
    (h' : MemPBasisSpan p (X : Set Ω) τ y') : MemPBasisSpan p (X : Set Ω) τ (y + y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨c + c', fun I => X.add_mem (hc I) (hc' I), ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem memPBasisSpan_sum (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, MemPBasisSpan p (X : Set Ω) τ (f i)) : MemPBasisSpan p (X : Set Ω) τ (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MemPBasisSpan p (X : Set Ω) τ) (fun _ _ => memPBasisSpan_add X τ) (memPBasisSpan_zero X τ) h

theorem memPBasisSpan_mul_pow (X : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) {y z : Ω} (h : MemPBasisSpan p (X : Set Ω) τ y)
    (hz : z ∈ X) : MemPBasisSpan p (X : Set Ω) τ (y * z ^ p) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun I => c I * z, fun I => X.mul_mem (hc I) hz, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring

theorem pMonomial_conductor_mul_sup_adjoin_singleton (A : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) (J : Ω)
    (hJ : ∀ a ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A) ∧ J ^ p * a = ∑ I, pMonomial p τ I * c I ^ p)
    (q e : Ω) (he : e ∈ A) (heq : e * q ∈ A) :
    ∀ f ∈ A ⊔ Algebra.adjoin k ({q} : Set Ω), ∃ c : (Fin N → Fin p) → Ω,
      (∀ I, c I ∈ A ⊔ Algebra.adjoin k ({q} : Set Ω)) ∧ (J * e) ^ p * f = ∑ I, pMonomial p τ I * c I ^ p := by
  intro f hf
  set X := A ⊔ Algebra.adjoin k ({q} : Set Ω) with hX
  let P : Subalgebra k Ω :=
    { carrier := Set.range (fun P : Polynomial A => Polynomial.aeval q P)
      mul_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩; exact ⟨P * P', map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩; exact ⟨P + P', map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap k A c), by simp⟩ }
  have hXP : X ≤ P := by
    refine sup_le ?_ ?_
    · intro a ha; exact ⟨Polynomial.C ⟨a, ha⟩, by simp⟩
    · rw [Algebra.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨Polynomial.X, by simp⟩
  obtain ⟨P0, rfl⟩ := hXP hf
  have hqX : q ∈ X := (le_sup_right : Algebra.adjoin k _ ≤ X) (Algebra.subset_adjoin rfl)
  show MemPBasisSpan p (X : Set Ω) τ ((J * e) ^ p * Polynomial.aeval q P0)
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  apply memPBasisSpan_sum
  intro i _
  have ha : ((P0.coeff i : A) : Ω) ∈ A := (P0.coeff i).2
  have hr : i % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  have h1 : e ^ p = e ^ (p - i % p) * e ^ (i % p) := by rw [← pow_add, Nat.sub_add_cancel hr]
  have h2 : q ^ i = q ^ (i % p) * (q ^ (i / p)) ^ p := by
    rw [← pow_mul, ← pow_add, mul_comm (i / p) p, Nat.mod_add_div]
  have key : (J * e) ^ p * (P0.coeff i • q ^ i) =
      J ^ p * (e ^ (p - i % p) * (e * q) ^ (i % p) * ((P0.coeff i : A) : Ω)) * (q ^ (i / p)) ^ p := by
    rw [Subalgebra.smul_def, smul_eq_mul, h2, mul_pow, h1, mul_pow]
    ring
  rw [key]
  obtain ⟨c, hc, hce⟩ := hJ _ (A.mul_mem (A.mul_mem (A.pow_mem he _) (A.pow_mem heq _)) ha)
  exact memPBasisSpan_mul_pow X τ ⟨c, fun I => (le_sup_left : A ≤ X) (hc I), hce⟩ (X.pow_mem hqX _)

theorem exists_pMonomial_conductor_sup_adjoin (A : Subalgebra k Ω) {N : ℕ} (τ : Fin N → Ω) (_hτ : ∀ i, τ i ∈ A) (j : Ω)
    (hj : ∀ a ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p τ I * c I ^ p)
    (Q : Finset Ω) (e : Ω → Ω) (he : ∀ q ∈ Q, e q ∈ A ∧ e q * q ∈ A) :
    ∃ J ∈ Submonoid.closure (insert j (e '' (Q : Set Ω))), ∀ f ∈ A ⊔ Algebra.adjoin k (Q : Set Ω),
      ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A ⊔ Algebra.adjoin k (Q : Set Ω)) ∧
        J ^ p * f = ∑ I, pMonomial p τ I * c I ^ p := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨j, Submonoid.subset_closure (Set.mem_insert _ _), ?_⟩
    intro f hf
    simp only [Finset.coe_empty, Algebra.adjoin_empty, sup_bot_eq] at hf ⊢
    exact hj f hf
  | insert q Q hq ih =>
    obtain ⟨J, hJm, hJ⟩ := ih (fun q' hq' => he q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨he1, he2⟩ := he q (Finset.mem_insert_self q Q)
    have hXeq : A ⊔ Algebra.adjoin k ((insert q Q : Finset Ω) : Set Ω) =
        (A ⊔ Algebra.adjoin k (Q : Set Ω)) ⊔ Algebra.adjoin k ({q} : Set Ω) := by
      rw [Finset.coe_insert, Set.insert_eq, Algebra.adjoin_union, sup_comm (Algebra.adjoin k {q}), sup_assoc]
    refine ⟨J * e q, Submonoid.mul_mem _ (Submonoid.closure_mono ?_ hJm) (Submonoid.subset_closure ?_), ?_⟩
    · refine Set.insert_subset_insert (Set.image_mono ?_)
      intro z hz; exact Finset.mem_insert_of_mem hz
    · exact Set.mem_insert_of_mem _ ⟨q, Finset.mem_insert_self q Q, rfl⟩
    · rw [hXeq]
      exact pMonomial_conductor_mul_sup_adjoin_singleton (A ⊔ Algebra.adjoin k (Q : Set Ω)) τ J hJ q (e q)
        ((le_sup_left : A ≤ _) he1) ((le_sup_left : A ≤ _) he2)

theorem exists_pow_prod_mul_mem_of_mem_sup_adjoin (A : Subalgebra k Ω) (Q : Finset Ω) (e : Ω → Ω) (he : ∀ q ∈ Q, e q ∈ A ∧ e q * q ∈ A) :
    ∀ f ∈ A ⊔ Algebra.adjoin k (Q : Set Ω), ∃ n : ℕ, (∏ q ∈ Q, e q) ^ n * f ∈ A := by
  classical
  set E := ∏ q ∈ Q, e q with hE
  have hEA : E ∈ A := A.prod_mem fun q hq => (he q hq).1
  let T : Subalgebra k Ω :=
    { carrier := {f | ∃ n : ℕ, E ^ n * f ∈ A}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : E ^ (n + m) * (a * b) = (E ^ n * a) * (E ^ m * b) := by rw [pow_add]; ring
        rw [this]; exact A.mul_mem hn hm
      one_mem' := ⟨0, by simp [A.one_mem]⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : E ^ (n + m) * (a + b) = E ^ m * (E ^ n * a) + E ^ n * (E ^ m * b) := by rw [pow_add]; ring
        rw [this]; exact A.add_mem (A.mul_mem (A.pow_mem hEA _) hn) (A.mul_mem (A.pow_mem hEA _) hm)
      zero_mem' := ⟨0, by simp [A.zero_mem]⟩
      algebraMap_mem' := fun c => ⟨0, by simp [A.algebraMap_mem c]⟩ }
  have hle : A ⊔ Algebra.adjoin k (Q : Set Ω) ≤ T := by
    refine sup_le (fun a ha => ⟨0, by simpa using ha⟩) ?_
    rw [Algebra.adjoin_le_iff]
    intro q hq
    refine ⟨1, ?_⟩
    have : E ^ 1 * q = (∏ q' ∈ Q.erase q, e q') * (e q * q) := by
      rw [pow_one, hE, ← Finset.prod_erase_mul Q e hq]; ring
    rw [this]
    exact A.mul_mem (A.prod_mem fun q' hq' => (he q' (Finset.mem_of_mem_erase hq')).1) (he q hq).2
  exact fun f hf => hle hf

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
