import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.VerschiebungIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FormallyEtaleLifting

open WittVector

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} (s : Fin e → R)

variable (p) in
noncomputable def frobeniusTeichmullerSubring : ℕ → Subring (WittVector p R)
  | 0 => ⊤
  | n + 1 => Subring.closure ((frobenius '' (frobeniusTeichmullerSubring n : Set (WittVector p R))) ∪
      Set.range (fun i => teichmuller p (s i)))

variable (p R) in
noncomputable def frobeniusPow (m : ℕ) : WittVector p R →+* WittVector p R := (frobenius : WittVector p R →+* _) ^ m

theorem frobeniusPow_zero (x : WittVector p R) : frobeniusPow p R 0 x = x := rfl

theorem frobeniusPow_succ_eq_frobeniusPow_frobenius (m : ℕ) (x : WittVector p R) : frobeniusPow p R (m + 1) x = frobeniusPow p R m (frobenius x) := by
  rw [frobeniusPow, pow_succ]; rfl

theorem frobeniusPow_succ_eq_frobenius_frobeniusPow (m : ℕ) (x : WittVector p R) : frobeniusPow p R (m + 1) x = frobenius (frobeniusPow p R m x) := by
  rw [frobeniusPow, pow_succ']; rfl

theorem frobeniusPow_teichmuller (m : ℕ) (c : R) : frobeniusPow p R m (teichmuller p c) = teichmuller p (c ^ p ^ m) := by
  induction m with
  | zero => simp [frobeniusPow_zero]
  | succ m ih => rw [frobeniusPow_succ_eq_frobenius_frobeniusPow, ih, frobenius_teichmuller_eq_teichmuller_pow, ← pow_mul, ← pow_succ]

theorem frobeniusPow_succ_verschiebung (m : ℕ) (x : WittVector p R) :
    frobeniusPow p R (m + 1) (verschiebung x) = frobeniusPow p R m x * p := by
  rw [frobeniusPow_succ_eq_frobeniusPow_frobenius, frobenius_verschiebung, map_mul, map_natCast]

theorem teichmuller_mem_frobeniusTeichmullerSubring (n : ℕ) (i : Fin e) : teichmuller p (s i) ∈ frobeniusTeichmullerSubring p s n := by
  cases n with
  | zero => exact Subring.mem_top _
  | succ n => exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem frobenius_mem_frobeniusTeichmullerSubring_succ {n : ℕ} {x : WittVector p R} (hx : x ∈ frobeniusTeichmullerSubring p s n) : frobenius x ∈ frobeniusTeichmullerSubring p s (n + 1) :=
  Subring.subset_closure (Or.inl ⟨x, hx, rfl⟩)

theorem frobeniusTeichmullerSubring_succ_le (n : ℕ) : frobeniusTeichmullerSubring p s (n + 1) ≤ frobeniusTeichmullerSubring p s n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    exact Subring.closure_mono (Set.union_subset_union (Set.image_mono ih) le_rfl)

theorem frobeniusTeichmullerSubring_le_closure (n : ℕ) :
    frobeniusTeichmullerSubring p s n ≤ Subring.closure (Set.range (frobeniusPow p R n) ∪
      Set.range (fun i => teichmuller p (s i))) := by
  induction n with
  | zero =>
    intro x _
    exact Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  | succ n ih =>
    refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := ih hx
      have : frobenius x ∈ (Subring.closure (Set.range (frobeniusPow p R n) ∪
          Set.range (fun i => teichmuller p (s i)))).map frobenius := ⟨x, hx', rfl⟩
      rw [RingHom.map_closure] at this
      refine (Subring.closure_le.2 ?_) this
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with ⟨w, rfl⟩ | ⟨i, rfl⟩
      · exact Subring.subset_closure (Or.inl ⟨w, frobeniusPow_succ_eq_frobenius_frobeniusPow n w⟩)
      · rw [frobenius_teichmuller_eq_teichmuller_pow, show teichmuller p (s i ^ p) = teichmuller p (s i) ^ p from
          map_pow _ _ _]
        have hm : teichmuller p (s i) ∈ Subring.closure (Set.range (frobeniusPow p R (n + 1)) ∪
            Set.range (fun i => teichmuller p (s i))) := Subring.subset_closure (Or.inr ⟨i, rfl⟩)
        exact Subring.pow_mem _ hm _
    · exact fun x hx => Subring.subset_closure (Or.inr hx)

theorem exists_mem_frobeniusTeichmullerSubring_coeff_zero_eq (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (n : ℕ) (c : R) : ∃ b ∈ frobeniusTeichmullerSubring p s n, b.coeff 0 = c := by
  induction n generalizing c with
  | zero => exact ⟨teichmuller p c, Subring.mem_top _, rfl⟩
  | succ n ih =>
    let K : Subring R := (frobeniusTeichmullerSubring p s (n + 1)).map constantCoeff
    suffices h : c ∈ K by
      obtain ⟨b, hb, hbc⟩ := h
      exact ⟨b, hb, hbc⟩
    obtain ⟨cc, hcc, -⟩ := hs c
    rw [hcc]
    refine K.sum_mem (fun α _ => K.mul_mem ?_ ?_)
    · obtain ⟨b, hb, hb0⟩ := ih (cc α)
      refine ⟨frobenius b, frobenius_mem_frobeniusTeichmullerSubring_succ s hb, ?_⟩
      rw [constantCoeff_frobenius, constantCoeff_apply, hb0]
    · refine K.prod_mem (fun i _ => K.pow_mem ?_ _)
      exact ⟨teichmuller p (s i), teichmuller_mem_frobeniusTeichmullerSubring s (n + 1) i, rfl⟩

theorem teichmuller_pow_mul_p_pow_mem_subringAddIdeal (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (L N k e' : ℕ) (c : R) (h : N ≤ k + e') :
    teichmuller p (c ^ p ^ e') * (p : WittVector p R) ^ k ∈ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (N + 1)) := by
  by_cases hk : N + 1 ≤ k
  · refine ⟨0, Subring.zero_mem _, ?_⟩
    rw [sub_zero]
    exact verschiebungIdeal_le_of_le hk (mul_p_pow_mem_verschiebungIdeal _ k)
  · set r := N - k with hr
    have hre : r ≤ e' := by omega
    obtain ⟨b, hb, hb0⟩ := exists_mem_frobeniusTeichmullerSubring_coeff_zero_eq s hs L (c ^ p ^ (e' - r))
    have hpow : c ^ p ^ e' = (c ^ p ^ (e' - r)) ^ p ^ r := by
      rw [← pow_mul, ← pow_add]; congr 2; omega
    refine ⟨b ^ p ^ r * (p : WittVector p R) ^ k,
      Subring.mul_mem _ (Subring.pow_mem _ hb _) (Subring.pow_mem _ (natCast_mem (frobeniusTeichmullerSubring p s L) p) _), ?_⟩
    have h1 : b - teichmuller p (c ^ p ^ (e' - r)) ∈ verschiebungIdeal p R 1 := by
      rw [sub_mem_verschiebungIdeal_iff]
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hb0]; rfl
    have h2 := mul_p_pow_mem_verschiebungIdeal_add (pow_p_pow_sub_mem_verschiebungIdeal_add le_rfl h1 r) k
    have h3 : 1 + r + k = N + 1 := by omega
    rw [h3] at h2
    rw [hpow, map_pow]
    have : teichmuller p (c ^ p ^ (e' - r)) ^ p ^ r * (p : WittVector p R) ^ k -
        b ^ p ^ r * (p : WittVector p R) ^ k =
        -((b ^ p ^ r - teichmuller p (c ^ p ^ (e' - r)) ^ p ^ r) * (p : WittVector p R) ^ k) := by ring
    rw [this]
    exact (verschiebungIdeal p R (N + 1)).neg_mem h2

theorem exists_eq_teichmuller_add_verschiebung (w : WittVector p R) :
    ∃ w' : WittVector p R, w = teichmuller p (w.coeff 0) + verschiebung w' := by
  have := eq_iterate_verschiebung (n := 1) (mem_verschiebungIdeal_iff.1 (sub_teichmuller_coeff_zero_mem_verschiebungIdeal_one w))
  refine ⟨(w - teichmuller p (w.coeff 0)).shift 1, ?_⟩
  have h2 : w - teichmuller p (w.coeff 0) = verschiebung ((w - teichmuller p (w.coeff 0)).shift 1) := by
    simpa using this
  rw [← h2]; ring

theorem verschiebung_mem_verschiebungIdeal_one (w : WittVector p R) : verschiebung w ∈ verschiebungIdeal p R 1 := by
  rw [mem_verschiebungIdeal_iff]
  intro i hi
  obtain rfl : i = 0 := by omega
  exact verschiebung_coeff_zero _

theorem frobeniusPow_mul_p_pow_mem_subringAddIdeal (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (L N : ℕ) : ∀ m j (w : WittVector p R), N ≤ m + j →
    frobeniusPow p R m w * (p : WittVector p R) ^ j ∈ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (N + 1)) := by
  intro m
  induction m with
  | zero =>
    intro j w h
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung w
    rw [frobeniusPow_zero, hw, add_mul]
    refine Subring.add_mem _ ?_ ?_
    · have := teichmuller_pow_mul_p_pow_mem_subringAddIdeal s hs L N j 0 (w.coeff 0) (by omega)
      simpa using this
    · refine ⟨0, Subring.zero_mem _, ?_⟩
      rw [sub_zero]
      exact verschiebungIdeal_le_of_le (by omega) (mul_p_pow_mem_verschiebungIdeal_add (verschiebung_mem_verschiebungIdeal_one w') j)
  | succ m ih =>
    intro j w h
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung w
    rw [hw, map_add, add_mul, frobeniusPow_succ_verschiebung, frobeniusPow_teichmuller]
    refine Subring.add_mem _ (teichmuller_pow_mul_p_pow_mem_subringAddIdeal s hs L N j (m + 1) _ (by omega)) ?_
    have := ih (j + 1) w' (by omega)
    rwa [pow_succ', ← mul_assoc] at this

theorem frobeniusTeichmullerSubring_le_subringAddIdeal (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p s) (n L : ℕ) : frobeniusTeichmullerSubring p s n ≤ subringAddIdeal (frobeniusTeichmullerSubring p s L) (verschiebungIdeal p R (n + 1)) := by
  refine le_trans (frobeniusTeichmullerSubring_le_closure s n) (Subring.closure_le.2 (Set.union_subset ?_ ?_))
  · rintro _ ⟨w, rfl⟩
    have := frobeniusPow_mul_p_pow_mem_subringAddIdeal s hs L n n 0 w (by omega)
    simpa using this
  · rintro _ ⟨i, rfl⟩
    exact le_subringAddIdeal _ _ (teichmuller_mem_frobeniusTeichmullerSubring s L i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring
