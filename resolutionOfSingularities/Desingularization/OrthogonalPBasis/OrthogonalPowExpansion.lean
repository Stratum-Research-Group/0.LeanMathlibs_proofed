import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]

def basisMonomial {B : ℕ} (z : σ → E) (I : σ → Fin B) : E := ∏ m, z m ^ (I m : ℕ)

def HasOrthogonalPowExpansion (B q : ℕ) (z : σ → E) : Prop :=
  (∀ x : E, ∃ a : (σ → Fin B) → E, x = ∑ I, basisMonomial z I * a I ^ q) ∧
  ∀ (a : (σ → Fin B) → E) (J : σ → Fin B), ‖a J‖ ^ q ≤ ‖∑ I, basisMonomial z I * a I ^ q‖

lemma hasOrthogonalPowExpansion_of_isOrthonormalPBasis {p : ℕ} {z : σ → E} (h : IsOrthonormalPBasis p z) : HasOrthogonalPowExpansion p p z :=
  ⟨h.1, fun a J => (h.2 a J).1⟩

lemma norm_le_one_of_isOrthonormalPBasis {p : ℕ} (hp : 0 < p) {z : σ → E} (h : IsOrthonormalPBasis p z) (m : σ) : ‖z m‖ ≤ 1 :=
  (h.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 m

lemma norm_basisMonomial_le_one {B : ℕ} {z : σ → E} (hz : ∀ m, ‖z m‖ ≤ 1) (I : σ → Fin B) : ‖basisMonomial z I‖ ≤ 1 := by
  unfold basisMonomial
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz m)

variable [IsUltrametricDist E]

lemma norm_sum_basisMonomial_mul_pow_le {B q : ℕ} {z : σ → E} (hz : ∀ m, ‖z m‖ ≤ 1) (a : (σ → Fin B) → E) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ I, ‖a I‖ ^ q ≤ C) : ‖∑ I, basisMonomial z I * a I ^ q‖ ≤ C := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 fun I _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖basisMonomial z I‖ * ‖a I‖ ^ q ≤ 1 * ‖a I‖ ^ q :=
        mul_le_mul_of_nonneg_right (norm_basisMonomial_le_one hz I) (pow_nonneg (norm_nonneg _) _)
    _ ≤ C := by rw [one_mul]; exact hC I

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def digitsEquiv (p B : ℕ) (hp : 0 < p) : (σ → Fin p) × (σ → Fin B) ≃ (σ → Fin (p * B)) where
  toFun x m := ⟨x.1 m + p * x.2 m, by
    have h1 := (x.1 m).2; have h2 := (x.2 m).2
    calc (x.1 m : ℕ) + p * x.2 m < p + p * x.2 m := by omega
      _ = p * (x.2 m + 1) := by ring
      _ ≤ p * B := Nat.mul_le_mul_left _ h2⟩
  invFun I := (fun m => ⟨I m % p, Nat.mod_lt _ hp⟩, fun m => ⟨I m / p, Nat.div_lt_of_lt_mul (I m).2⟩)
  left_inv x := by
    rcases x with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext m; ext; simp [Nat.mod_eq_of_lt (a m).2]
    · funext m; ext; simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (a m).2]
  right_inv I := by funext m; ext; simp [Nat.mod_add_div]

lemma prod_pow_digitsEquiv {E : Type u} [CommRing E] {p B : ℕ} (hp : 0 < p) (z : σ → E) (I0 : σ → Fin p)
    (I1 : σ → Fin B) : (∏ m, z m ^ ((digitsEquiv p B hp (I0, I1) m : Fin (p * B)) : ℕ)) =
      (∏ m, z m ^ (I0 m : ℕ)) * (∏ m, z m ^ (I1 m : ℕ)) ^ p := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [digitsEquiv, Equiv.coe_fn_mk]
  rw [pow_add, ← pow_mul, mul_comm p]

end

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma sum_basisMonomial_digitsEquiv {B q : ℕ} (z : σ → E) (c : (σ → Fin (p * B)) → E) :
    ∑ I, basisMonomial z I * c I ^ (q * p) = ∑ I0 : σ → Fin p, basisMonomial z I0 *
      (∑ I1 : σ → Fin B, basisMonomial z I1 * c (digitsEquiv p B hp.out.pos (I0, I1)) ^ q) ^ p := by
  rw [← (digitsEquiv p B hp.out.pos).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I0 _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I1 _ => ?_
  unfold basisMonomial
  rw [prod_pow_digitsEquiv]
  rw [mul_pow, ← pow_mul]
  ring

lemma hasOrthogonalPowExpansion_mul {B q : ℕ} {z : σ → E} (h1 : HasOrthogonalPowExpansion p p z) (hB : HasOrthogonalPowExpansion B q z) :
    HasOrthogonalPowExpansion (p * B) (q * p) z := by
  constructor
  · intro x
    obtain ⟨a, ha⟩ := h1.1 x
    choose b hb using fun I0 => hB.1 (a I0)
    refine ⟨fun I => b ((digitsEquiv p B hp.out.pos).symm I).1 ((digitsEquiv p B hp.out.pos).symm I).2, ?_⟩
    rw [sum_basisMonomial_digitsEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [ha]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [← hb I0]
  · intro c J
    rw [sum_basisMonomial_digitsEquiv]
    obtain ⟨⟨J0, J1⟩, rfl⟩ := (digitsEquiv p B hp.out.pos).surjective J
    have e1 := hB.2 (fun I1 => c (digitsEquiv p B hp.out.pos (J0, I1))) J1
    have e2 := h1.2 (fun I0 => ∑ I1 : σ → Fin B, basisMonomial z I1 * c (digitsEquiv p B hp.out.pos (I0, I1)) ^ q) J0
    calc ‖c (digitsEquiv p B hp.out.pos (J0, J1))‖ ^ (q * p)
        = (‖c (digitsEquiv p B hp.out.pos (J0, J1))‖ ^ q) ^ p := by rw [pow_mul]
      _ ≤ ‖∑ I1 : σ → Fin B, basisMonomial z I1 * c (digitsEquiv p B hp.out.pos (J0, I1)) ^ q‖ ^ p :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) e1 _
      _ ≤ _ := e2

lemma hasOrthogonalPowExpansion_one (z : σ → E) : HasOrthogonalPowExpansion 1 1 z := by
  have hm : ∀ I : σ → Fin 1, basisMonomial z I = 1 := fun I => by
    unfold basisMonomial; exact Finset.prod_eq_one fun m _ => by simp
  constructor
  · intro x; exact ⟨fun _ => x, by rw [Fintype.sum_unique]; simp [hm]⟩
  · intro a J
    rw [Fintype.sum_unique, hm, Subsingleton.elim J default]; simp

lemma hasOrthogonalPowExpansion_pow {z : σ → E} (h : IsOrthonormalPBasis p z) : ∀ N, HasOrthogonalPowExpansion (p ^ N) (p ^ N) z
  | 0 => by rw [pow_zero]; exact hasOrthogonalPowExpansion_one z
  | N + 1 => by
    rw [pow_succ']
    have := hasOrthogonalPowExpansion_mul (hasOrthogonalPowExpansion_of_isOrthonormalPBasis h) (hasOrthogonalPowExpansion_pow h N)
    rwa [mul_comm (p ^ N) p] at this

lemma sum_basisMonomial_mul_sub_pow {B k : ℕ} (z : σ → E) (a b : (σ → Fin B) → E) :
    ∑ I, basisMonomial z I * (a I - b I) ^ (p ^ k) =
      ∑ I, basisMonomial z I * a I ^ (p ^ k) - ∑ I, basisMonomial z I * b I ^ (p ^ k) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sub_pow_char_pow, mul_sub]

lemma sum_basisMonomial_mul_add_pow {B k : ℕ} (z : σ → E) (a b : (σ → Fin B) → E) :
    ∑ I, basisMonomial z I * (a I + b I) ^ (p ^ k) =
      ∑ I, basisMonomial z I * a I ^ (p ^ k) + ∑ I, basisMonomial z I * b I ^ (p ^ k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [add_pow_char_pow, mul_add]

lemma sum_basisMonomial_mul_pow_eq_sum_filter {B N : ℕ} {ι : Type*} (z : σ → E) (s : Finset ι) (k : ι → σ → Fin B) (c : ι → E) :
    ∑ i ∈ s, basisMonomial z (k i) * c i ^ (p ^ N) =
      ∑ K, basisMonomial z K * (∑ i ∈ s with k i = K, c i) ^ (p ^ N) := by
  rw [← Finset.sum_fiberwise s k]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_pow_char_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

end

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis
