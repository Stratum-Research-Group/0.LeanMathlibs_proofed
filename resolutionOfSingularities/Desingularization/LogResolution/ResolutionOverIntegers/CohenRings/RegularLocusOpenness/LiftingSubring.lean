import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FrobeniusNormalForm
open WittVector

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} (s : Fin e → R)

variable (p) in
noncomputable def liftingSubring : Subring (WittVector p R) := ⨅ n, subringAddIdeal (frobeniusTeichmullerSubring p s n) (verschiebungIdeal p R (n + 1))

theorem mem_liftingSubring_iff {x : WittVector p R} : x ∈ liftingSubring p s ↔ ∀ n, ∃ b ∈ frobeniusTeichmullerSubring p s n, x - b ∈ verschiebungIdeal p R (n + 1) := by
  rw [liftingSubring, Subring.mem_iInf]; rfl

theorem exists_seq_mem_frobeniusTeichmullerSubring (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (b0 : WittVector p R) :
    ∃ f : ℕ → WittVector p R, f 0 = b0 ∧ (∀ n, 1 ≤ n → f n ∈ frobeniusTeichmullerSubring p s n) ∧
      ∀ n, f (n + 1) - f n ∈ verschiebungIdeal p R (n + 1) := by
  have step : ∀ n, ∀ b ∈ frobeniusTeichmullerSubring p s n, ∃ b' ∈ frobeniusTeichmullerSubring p s (n + 1), b' - b ∈ verschiebungIdeal p R (n + 1) := by
    intro n b hb
    obtain ⟨b', hb', h⟩ := frobeniusTeichmullerSubring_le_subringAddIdeal s hs n (n + 1) hb
    refine ⟨b', hb', ?_⟩
    have : b' - b = -(b - b') := by ring
    rw [this]; exact neg_mem h
  choose g hg hgs using step
  let F : (n : ℕ) → {b : WittVector p R // b ∈ frobeniusTeichmullerSubring p s n} := fun n =>
    Nat.rec ⟨b0, Subring.mem_top _⟩ (fun n x => ⟨g n x.1 x.2, hg n x.1 x.2⟩) n
  refine ⟨fun n => (F n).1, rfl, fun n _ => (F n).2, fun n => hgs n (F n).1 (F n).2⟩

theorem exists_mem_liftingSubring_coeff_zero_eq (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (c : R) : ∃ x ∈ liftingSubring p s, x.coeff 0 = c := by
  obtain ⟨f, hf0, hfB, hfs⟩ := exists_seq_mem_frobeniusTeichmullerSubring s hs (teichmuller p c)
  obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy f (sub_mem_verschiebungIdeal_of_le_of_succ f hfs)
  refine ⟨L, mem_liftingSubring_iff s |>.2 (fun n => ?_), ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨f 0, Subring.mem_top _, hL 0⟩
    · exact ⟨f n, hfB n hn, hL n⟩
  · have := sub_mem_verschiebungIdeal_iff.1 (hL 0) 0 (Nat.zero_lt_one)
    rw [this, hf0]; rfl

theorem coeff_zero_eq_of_sub_mem_verschiebungIdeal {k : ℕ} {x y : WittVector p R} (h : x - y ∈ verschiebungIdeal p R (k + 1)) :
    x.coeff 0 = y.coeff 0 :=
  sub_mem_verschiebungIdeal_iff.1 h 0 (Nat.succ_pos k)

theorem exists_mem_liftingSubring_eq_mul_p_of_coeff_zero [IsReduced R] (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) {x : WittVector p R} (hx : x ∈ liftingSubring p s)
    (h0 : x.coeff 0 = 0) : ∃ z ∈ liftingSubring p s, x = z * p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hstep : ∀ n, ∃ z ∈ frobeniusTeichmullerSubring p s n, x - z * p ∈ verschiebungIdeal p R (n + 2) := by
    intro n
    obtain ⟨b, hb, hxb⟩ := (mem_liftingSubring_iff s).1 hx (n + 1)
    have hb0 : b.coeff 0 = 0 := by rw [← coeff_zero_eq_of_sub_mem_verschiebungIdeal hxb, h0]
    obtain ⟨z, hz, rfl⟩ := exists_eq_mul_p_of_mem_succ_of_coeff_zero s hs n b hb hb0
    exact ⟨z, hz, hxb⟩
  choose z hz hxz using hstep
  have hcauchy : ∀ n m, n ≤ m → z m - z n ∈ verschiebungIdeal p R (n + 1) := by
    intro n m hnm
    apply mem_verschiebungIdeal_of_mul_p_mem_succ
    have : (z m - z n) * p = (x - z n * p) - (x - z m * p) := by ring
    rw [this]
    exact sub_mem (hxz n) (verschiebungIdeal_le_of_le (by omega) (hxz m))
  obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy z hcauchy
  refine ⟨L, (mem_liftingSubring_iff s).2 (fun n => ⟨z n, hz n, hL n⟩), ?_⟩
  have : x - L * (p : WittVector p R) = 0 := by
    have h := eq_of_forall_sub_mem_verschiebungIdeal (x := x - L * (p : WittVector p R)) (y := 0) (fun k => ?_)
    · exact h
    · rw [sub_zero]
      have hk : x - L * (p : WittVector p R) =
          (x - z k * (p : WittVector p R)) - (L - z k) * (p : WittVector p R) := by ring
      rw [hk]
      exact verschiebungIdeal_le_of_le (by omega) (sub_mem (hxz k) (mul_p_mem_verschiebungIdeal_succ (hL k)))
  exact sub_eq_zero.1 this

theorem exists_eq_mul_pow_of_mem_verschiebungIdeal [IsReduced R] (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) :
    ∀ n, ∀ x ∈ liftingSubring p s, x ∈ verschiebungIdeal p R n → ∃ z ∈ liftingSubring p s, x = z * (p : WittVector p R) ^ n := by
  intro n
  induction n with
  | zero => intro x hx _; exact ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx hxv
    have h0 : x.coeff 0 = 0 := mem_verschiebungIdeal_iff.1 hxv 0 (Nat.succ_pos n)
    obtain ⟨z, hz, rfl⟩ := exists_mem_liftingSubring_eq_mul_p_of_coeff_zero s hs hx h0
    obtain ⟨w, hw, rfl⟩ := ih z hz (mem_verschiebungIdeal_of_mul_p_mem_succ hxv)
    exact ⟨w, hw, by ring⟩

theorem eq_zero_of_mul_p_eq_zero [IsReduced R] {x : WittVector p R} (h : x * p = 0) : x = 0 := by
  have := eq_of_forall_sub_mem_verschiebungIdeal (x := x) (y := 0) (fun n => by
    rw [sub_zero]; apply mem_verschiebungIdeal_of_mul_p_mem_succ; rw [h]; exact zero_mem _)
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring
