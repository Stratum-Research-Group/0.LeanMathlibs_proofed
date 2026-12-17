import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SpecializationSubring
open Set MvPolynomial

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

theorem eq_of_pow_prime_pow_eq (n : ℕ) {a b : κ} (h : a ^ p ^ n = b ^ p ^ n) : a = b :=
  iterateFrobenius_inj κ p n (by simpa only [iterateFrobenius_def] using h)

def perfectClosure (R : Subring κ) : Subring κ where
  carrier := {a | ∃ n : ℕ, a ^ p ^ n ∈ R}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [mul_pow, pow_add, pow_mul, pow_mul' b]
    exact R.mul_mem (R.pow_mem hn _) (R.pow_mem hm _)
  one_mem' := ⟨0, by simpa using R.one_mem⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [add_pow_char_pow, pow_add, pow_mul, pow_mul' b]
    exact R.add_mem (R.pow_mem hn _) (R.pow_mem hm _)
  zero_mem' := ⟨0, by simpa using R.zero_mem⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [neg_pow]
    exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) hn

theorem le_perfectClosure (R : Subring κ) : R ≤ perfectClosure p R := fun a ha => ⟨0, by simpa using ha⟩

theorem exists_root_mem_perfectClosure [PerfectRing κ p] (R : Subring κ) : ∀ a ∈ perfectClosure p R, ∃ b ∈ perfectClosure p R, b ^ p = a := by
  rintro a ⟨n, hn⟩
  obtain ⟨b, hb⟩ := surjective_frobenius κ p a
  rw [frobenius_def] at hb
  exact ⟨b, ⟨n + 1, by rwa [pow_succ', pow_mul, hb]⟩, hb⟩

variable {p}

theorem pow_prime_pow_mem_of_le {R : Subring κ} {a : κ} {n m : ℕ} (h : a ^ p ^ n ∈ R) (hnm : n ≤ m) : a ^ p ^ m ∈ R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, pow_mul]
  exact R.pow_mem h _

theorem exists_pow_eq_apply_of_mem_perfectClosure [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) (a : perfectClosure p R) :
    ∃ b : κ, ∀ (n : ℕ) (h : (a : κ) ^ p ^ n ∈ R), b ^ p ^ n = φ ⟨_, h⟩ := by
  obtain ⟨n₀, h₀⟩ := a.2
  obtain ⟨b, hb⟩ := (bijective_iterateFrobenius κ p n₀).2 (φ ⟨_, h₀⟩)
  rw [iterateFrobenius_def] at hb
  refine ⟨b, fun n h => eq_of_pow_prime_pow_eq p n₀ ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hb, ← map_pow, ← map_pow]
  congr 1
  exact Subtype.ext (by simp only [SubmonoidClass.mk_pow, ← pow_mul, mul_comm])

noncomputable def perfectClosureExtendFun [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) (a : perfectClosure p R) : κ := (exists_pow_eq_apply_of_mem_perfectClosure φ a).choose

theorem perfectClosureExtendFun_pow [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) (a : perfectClosure p R) (n : ℕ) (h : (a : κ) ^ p ^ n ∈ R) :
    perfectClosureExtendFun φ a ^ p ^ n = φ ⟨_, h⟩ := (exists_pow_eq_apply_of_mem_perfectClosure φ a).choose_spec n h

theorem perfectClosureExtendFun_eq_of_pow_eq [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) (a : perfectClosure p R) {b : κ} (n : ℕ) (h : (a : κ) ^ p ^ n ∈ R)
    (hb : b ^ p ^ n = φ ⟨_, h⟩) : perfectClosureExtendFun φ a = b := eq_of_pow_prime_pow_eq p n ((perfectClosureExtendFun_pow φ a n h).trans hb.symm)

theorem perfectClosureExtendFun_of_mem [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) {a : κ} (h : a ∈ R) :
    perfectClosureExtendFun φ ⟨a, le_perfectClosure p R h⟩ = φ ⟨a, h⟩ :=
  perfectClosureExtendFun_eq_of_pow_eq φ _ 0 (by simpa using h) (by simp)

noncomputable def perfectClosureExtend [PerfectRing κ p] {R : Subring κ} (φ : R →+* κ) : perfectClosure p R →+* κ where
  toFun := perfectClosureExtendFun φ
  map_one' := (perfectClosureExtendFun_of_mem φ R.one_mem).trans (map_one φ)
  map_zero' := (perfectClosureExtendFun_of_mem φ R.zero_mem).trans (map_zero φ)
  map_mul' a b := by
    obtain ⟨n, hn⟩ := a.2
    obtain ⟨m, hm⟩ := b.2
    have ha := pow_prime_pow_mem_of_le hn (Nat.le_add_right n m)
    have hb := pow_prime_pow_mem_of_le hm (Nat.le_add_left m n)
    refine perfectClosureExtendFun_eq_of_pow_eq φ _ (n + m) (by rw [Subring.coe_mul, mul_pow]; exact R.mul_mem ha hb) ?_
    rw [mul_pow, perfectClosureExtendFun_pow φ a _ ha, perfectClosureExtendFun_pow φ b _ hb, ← map_mul]
    congr 1
    exact Subtype.ext (by simp [mul_pow])
  map_add' a b := by
    obtain ⟨n, hn⟩ := a.2
    obtain ⟨m, hm⟩ := b.2
    have ha := pow_prime_pow_mem_of_le hn (Nat.le_add_right n m)
    have hb := pow_prime_pow_mem_of_le hm (Nat.le_add_left m n)
    refine perfectClosureExtendFun_eq_of_pow_eq φ _ (n + m) (by rw [Subring.coe_add, add_pow_char_pow]; exact R.add_mem ha hb) ?_
    rw [add_pow_char_pow, perfectClosureExtendFun_pow φ a _ ha, perfectClosureExtendFun_pow φ b _ hb, ← map_add]
    congr 1
    exact Subtype.ext (by simp [add_pow_char_pow])

end

theorem exists_specialization_subring_perfect {F₀ κ : Type*} [Field F₀] [Field κ] [Algebra F₀ κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p] {ι : Type}
    (z z' : ι → κ) (hsp : ∀ p : MvPolynomial ι F₀, aeval z p = 0 → aeval z' p = 0)
    (G : Set (MvPolynomial ι F₀)) (hG : ∀ g ∈ G, aeval z g ≠ 0 ∧ aeval z' g ≠ 0) :
    ∃ (Rs : Subring κ) (φ : Rs →+* κ),
      (∀ a ∈ Rs, ∃ b ∈ Rs, b ^ p = a) ∧
      (∀ c : F₀, ∃ h : algebraMap F₀ κ c ∈ Rs, φ ⟨_, h⟩ = algebraMap F₀ κ c) ∧
      (∀ i, ∃ h : z i ∈ Rs, φ ⟨z i, h⟩ = z' i) ∧
      (∀ g ∈ G, ∃ e ∈ Rs, e * aeval z g = 1) := by
  obtain ⟨R, φ, h1, h2, h3⟩ := exists_subring_ringHom_of_specializes z z' hsp G hG
  refine ⟨perfectClosure p R, perfectClosureExtend φ, exists_root_mem_perfectClosure p R, fun c => ?_, fun i => ?_, fun g hg => ?_⟩
  · obtain ⟨h, e⟩ := h1 c
    exact ⟨le_perfectClosure p R h, (perfectClosureExtendFun_of_mem φ h).trans e⟩
  · obtain ⟨h, e⟩ := h2 i
    exact ⟨le_perfectClosure p R h, (perfectClosureExtendFun_of_mem φ h).trans e⟩
  · obtain ⟨e, he, h⟩ := h3 g hg
    exact ⟨e, le_perfectClosure p R he, h⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
