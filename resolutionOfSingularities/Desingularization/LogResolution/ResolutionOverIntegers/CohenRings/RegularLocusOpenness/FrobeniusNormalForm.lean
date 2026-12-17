import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FrobeniusTeichmullerSubringLemmas

open WittVector

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} (s : Fin e → R)

variable (p) in
noncomputable def teichmullerMonomial (a : Fin e → Fin p) : WittVector p R := ∏ i, teichmuller p (s i) ^ (a i : ℕ)

theorem teichmullerMonomial_mem_frobeniusTeichmullerSubring (n : ℕ) (a : Fin e → Fin p) : teichmullerMonomial p s a ∈ frobeniusTeichmullerSubring p s n :=
  Subring.prod_mem _ (fun i _ => Subring.pow_mem _ (teichmuller_mem_frobeniusTeichmullerSubring s n i) _)

theorem constantCoeff_teichmullerMonomial (a : Fin e → Fin p) :
    constantCoeff (teichmullerMonomial p s a) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial s a := by
  simp only [teichmullerMonomial, map_prod, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial]
  rfl

theorem teichmullerMonomial_mul_teichmuller [NeZero p] (a : Fin e → Fin p) (i : Fin e) :
    teichmullerMonomial p s a * teichmuller p (s i) = teichmullerMonomial p s (a + Pi.single i 1) *
      (if (a i : ℕ) + 1 = p then teichmuller p (s i) ^ p else 1) := by
  unfold teichmullerMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, teichmuller p (s j) ^ (((a + Pi.single i (1 : Fin p) : Fin e → Fin p) j : Fin p) : ℕ) =
      ∏ j ∈ Finset.univ.erase i, teichmuller p (s j) ^ (a j : ℕ) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [hrest, Pi.add_apply, Pi.single_eq_same]
  have hv : ((a i + 1 : Fin p) : ℕ) = ((a i : ℕ) + 1) % p := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hp.out.one_lt]
  have hlt : (a i : ℕ) < p := (a i).2
  by_cases h : (a i : ℕ) + 1 = p
  · rw [if_pos h, hv, h, Nat.mod_self, pow_zero]
    have : teichmuller p (s i) ^ p = teichmuller p (s i) ^ (a i : ℕ) * teichmuller p (s i) := by
      rw [← pow_succ]; congr 1; exact h.symm
    rw [this]; ring
  · rw [if_neg h, hv, Nat.mod_eq_of_lt (by omega), pow_succ]; ring

variable (p) in
def IsFrobeniusNormalForm (n : ℕ) (x : WittVector p R) : Prop :=
  ∃ y : (Fin e → Fin p) → WittVector p R, (∀ a, y a ∈ frobeniusTeichmullerSubring p s n) ∧ x = ∑ a, frobenius (y a) * teichmullerMonomial p s a

theorem isFrobeniusNormalForm_frobenius [NeZero p] (n : ℕ) {b : WittVector p R} (hb : b ∈ frobeniusTeichmullerSubring p s n) : IsFrobeniusNormalForm p s n (frobenius b) := by
  classical
  refine ⟨Pi.single 0 b, fun a => ?_, ?_⟩
  · by_cases h : a = 0
    · subst h; simpa using hb
    · rw [Pi.single_eq_of_ne h]; exact Subring.zero_mem _
  · rw [Finset.sum_eq_single (0 : Fin e → Fin p)]
    · simp [teichmullerMonomial]
    · intro a _ ha; rw [Pi.single_eq_of_ne ha, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem isFrobeniusNormalForm_add (n : ℕ) {x x' : WittVector p R} (hx : IsFrobeniusNormalForm p s n x) (hx' : IsFrobeniusNormalForm p s n x') : IsFrobeniusNormalForm p s n (x + x') := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  refine ⟨y + y', fun a => Subring.add_mem _ (hy a) (hy' a), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Pi.add_apply, map_add, add_mul]

theorem isFrobeniusNormalForm_neg (n : ℕ) {x : WittVector p R} (hx : IsFrobeniusNormalForm p s n x) : IsFrobeniusNormalForm p s n (-x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨-y, fun a => Subring.neg_mem _ (hy a), ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Pi.neg_apply, map_neg, neg_mul]

theorem isFrobeniusNormalForm_zero (n : ℕ) : IsFrobeniusNormalForm p s n (0 : WittVector p R) :=
  ⟨0, fun _ => Subring.zero_mem _, by simp⟩

theorem isFrobeniusNormalForm_frobenius_mul (n : ℕ) {b x : WittVector p R} (hb : b ∈ frobeniusTeichmullerSubring p s n) (hx : IsFrobeniusNormalForm p s n x) :
    IsFrobeniusNormalForm p s n (frobenius b * x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨fun a => b * y a, fun a => Subring.mul_mem _ hb (hy a), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_mul, mul_assoc]

theorem isFrobeniusNormalForm_teichmuller_mul [NeZero p] (n : ℕ) (i : Fin e) {x : WittVector p R} (hx : IsFrobeniusNormalForm p s n x) :
    IsFrobeniusNormalForm p s n (teichmuller p (s i) * x) := by
  classical
  obtain ⟨y, hy, rfl⟩ := hx
  let c : (Fin e → Fin p) → WittVector p R := fun a =>
    if (a i : ℕ) + 1 = p then teichmuller p (s i) else 1
  refine ⟨fun b => y (b - Pi.single i 1) * c (b - Pi.single i 1), fun b => ?_, ?_⟩
  · refine Subring.mul_mem _ (hy _) ?_
    simp only [c]
    split_ifs
    · exact teichmuller_mem_frobeniusTeichmullerSubring s n i
    · exact Subring.one_mem _
  · rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : Fin p)))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hc : frobenius (c a) = if (a i : ℕ) + 1 = p then teichmuller p (s i) ^ p else 1 := by
      simp only [c]
      split_ifs
      · rw [frobenius_teichmuller_eq_teichmuller_pow, map_pow]
      · exact map_one _
    rw [map_mul, hc, mul_assoc]
    have hm := teichmullerMonomial_mul_teichmuller s a i
    calc teichmuller p (s i) * (frobenius (y a) * teichmullerMonomial p s a)
        = frobenius (y a) * (teichmullerMonomial p s a * teichmuller p (s i)) := by ring
      _ = _ := by rw [hm]; ring

theorem isFrobeniusNormalForm_of_mem_succ [NeZero p] (n : ℕ) {x : WittVector p R} (hx : x ∈ frobeniusTeichmullerSubring p s (n + 1)) : IsFrobeniusNormalForm p s n x := by
  have key : ∀ z ∈ frobeniusTeichmullerSubring p s (n + 1), ∀ x, IsFrobeniusNormalForm p s n x → IsFrobeniusNormalForm p s n (z * x) := by
    intro z hz
    have hz' : z ∈ Subring.closure ((frobenius '' (frobeniusTeichmullerSubring p s n : Set (WittVector p R))) ∪
        Set.range (fun i => teichmuller p (s i))) := hz
    clear hz
    induction hz' using Subring.closure_induction with
    | mem z hz =>
      intro x hx
      rcases hz with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
      · exact isFrobeniusNormalForm_frobenius_mul s n hb hx
      · exact isFrobeniusNormalForm_teichmuller_mul s n i hx
    | zero => intro x _; rw [zero_mul]; exact isFrobeniusNormalForm_zero s n
    | one => intro x hx; rwa [one_mul]
    | add z z' _ _ h h' => intro x hx; rw [add_mul]; exact isFrobeniusNormalForm_add s n (h x hx) (h' x hx)
    | neg z _ h => intro x hx; rw [neg_mul]; exact isFrobeniusNormalForm_neg s n (h x hx)
    | mul z z' _ _ h h' => intro x hx; rw [mul_assoc]; exact h _ (h' x hx)
  have h1 : IsFrobeniusNormalForm p s n (1 : WittVector p R) := by
    have := isFrobeniusNormalForm_frobenius s n (Subring.one_mem (frobeniusTeichmullerSubring p s n)); rwa [map_one] at this
  have := key x hx 1 h1
  rwa [mul_one] at this

theorem exists_eq_mul_p_of_mem_succ_of_frobenius [NeZero p] (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (n : ℕ)
    (hF : ∀ y ∈ frobeniusTeichmullerSubring p s n, y.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p s n, frobenius y = z * p) :
    ∀ x ∈ frobeniusTeichmullerSubring p s (n + 1), x.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p s n, x = z * p := by
  intro x hx h0
  obtain ⟨y, hy, rfl⟩ := isFrobeniusNormalForm_of_mem_succ s n hx
  have hc : ∀ a, (y a).coeff 0 = 0 := by
    have hsum : constantCoeff (∑ a, frobenius (y a) * teichmullerMonomial p s a) = 0 := h0
    rw [map_sum] at hsum
    simp only [map_mul, constantCoeff_frobenius, constantCoeff_teichmullerMonomial] at hsum
    obtain ⟨c0, -, huniq⟩ := hs 0
    have h1 := huniq (fun a => constantCoeff (y a)) hsum.symm
    have h2 := huniq 0 (by simp [zero_pow hp.out.ne_zero])
    intro a
    have := congrFun (h1.trans h2.symm) a
    simpa [constantCoeff_apply] using this
  choose z hz hzF using fun a => hF (y a) (hy a) (hc a)
  refine ⟨∑ a, z a * teichmullerMonomial p s a, Subring.sum_mem _ (fun a _ => Subring.mul_mem _ (hz a) (teichmullerMonomial_mem_frobeniusTeichmullerSubring s n a)), ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [hzF a]; ring

theorem exists_eq_mul_p_of_mem_succ_of_coeff_zero [NeZero p] (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) :
    ∀ n, ∀ x ∈ frobeniusTeichmullerSubring p s (n + 1), x.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p s n, x = z * p := by
  intro n
  induction n with
  | zero =>
    refine exists_eq_mul_p_of_mem_succ_of_frobenius s hs 0 (fun y _ hy0 => ?_)
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung y
    rw [hy0, teichmuller_zero, zero_add] at hw
    exact ⟨w', Subring.mem_top _, by rw [hw, frobenius_verschiebung]⟩
  | succ n ih =>
    refine exists_eq_mul_p_of_mem_succ_of_frobenius s hs (n + 1) (fun y hy hy0 => ?_)
    obtain ⟨z, hz, rfl⟩ := ih y hy hy0
    exact ⟨frobenius z, frobenius_mem_frobeniusTeichmullerSubring_succ s hz, by rw [map_mul, map_natCast]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring
