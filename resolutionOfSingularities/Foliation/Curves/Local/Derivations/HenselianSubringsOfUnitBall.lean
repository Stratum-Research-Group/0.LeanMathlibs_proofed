import Foliation.Curves.Local.Derivations.IntegerSubalgebra

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_pow_succ_sub_pow_succ_le {η η' : Ω} {m : ℝ} (hm0 : 0 ≤ m) (hη : ‖η‖ ≤ m) (hη' : ‖η'‖ ≤ m) :
    ∀ i : ℕ, ‖η ^ (i + 1) - η' ^ (i + 1)‖ ≤ m ^ i * ‖η - η'‖
  | 0 => by simp
  | i + 1 => by
    have e : η ^ (i + 1 + 1) - η' ^ (i + 1 + 1) =
        η * (η ^ (i + 1) - η' ^ (i + 1)) + η' ^ (i + 1) * (η - η') := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖η‖ * ‖η ^ (i + 1) - η' ^ (i + 1)‖ ≤ m * (m ^ i * ‖η - η'‖) :=
            mul_le_mul hη (norm_pow_succ_sub_pow_succ_le hm0 hη hη' i) (norm_nonneg _) hm0
        _ = m ^ (i + 1) * ‖η - η'‖ := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hη' _) (norm_nonneg _)

theorem eq_of_isRoot_of_norm_lt_one (F : Polynomial Ω) (hc : ∀ i, ‖F.coeff i‖ ≤ 1) (h1 : ‖F.coeff 1‖ = 1)
    {η η' : Ω} (hη : F.IsRoot η) (hη' : F.IsRoot η') (h : ‖η‖ < 1) (h' : ‖η'‖ < 1) : η = η' := by
  set m := max ‖η‖ ‖η'‖ with hm
  have hm1 : m < 1 := max_lt h h'
  have hm0 : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have hc1 : F.coeff 1 ≠ 0 := by
    intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hn : 1 ∈ Finset.range (F.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hc1))
  have hsum : ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * (η ^ i - η' ^ i) = 0 := by
    have e1 := hη
    have e2 := hη'
    rw [IsRoot, eval_eq_sum_range] at e1 e2
    simp only [mul_sub, Finset.sum_sub_distrib, e1, e2, sub_zero]
  rw [← Finset.add_sum_erase _ _ hn] at hsum
  set D := η - η' with hD
  set rest := ∑ i ∈ (Finset.range (F.natDegree + 1)).erase 1, F.coeff i * (η ^ i - η' ^ i)
    with hrestdef
  have hrest : ‖rest‖ ≤ m * ‖D‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hm0 (norm_nonneg _))
    intro i hi
    have hi1 : i ≠ 1 := Finset.ne_of_mem_erase hi
    rcases i with _ | j
    · simp [mul_nonneg hm0 (norm_nonneg _)]
    · rw [norm_mul]
      have hj : j ≠ 0 := by omega
      calc ‖F.coeff (j + 1)‖ * ‖η ^ (j + 1) - η' ^ (j + 1)‖ ≤ 1 * (m ^ j * ‖D‖) :=
            mul_le_mul (hc _) (norm_pow_succ_sub_pow_succ_le hm0 (le_max_left _ _) (le_max_right _ _) j)
              (norm_nonneg _) zero_le_one
        _ ≤ m * ‖D‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hm0 hm1.le hj) (norm_nonneg _)
  have hDle : ‖D‖ ≤ m * ‖D‖ := by
    have e : F.coeff 1 * D = -rest := by
      rw [pow_one, pow_one] at hsum; exact eq_neg_of_add_eq_zero_left hsum
    have := congrArg norm e
    rw [norm_mul, h1, one_mul, norm_neg] at this
    exact this.le.trans hrest
  have h0 : ‖D‖ ≤ 0 := by nlinarith [norm_nonneg D]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))

theorem subset_henselizationIn' (C : Set Ω) : C ⊆ henselizationIn k C := by
  intro x hx
  rw [henselizationIn, SetLike.mem_coe, Algebra.mem_sInf]
  rintro H ⟨hCH, -⟩
  exact hCH hx

theorem henselizationIn_le {C : Set Ω} {H : Subalgebra k Ω} (hC : C ⊆ H) (hH : IsDominatedHenselianSubring H) :
    henselizationIn k C ≤ H :=
  sInf_le ⟨hC, hH⟩

theorem henselizationIn_mono {C C' : Set Ω} (h : C ⊆ C') : henselizationIn k C ≤ henselizationIn k C' :=
  le_sInf fun _ hH => sInf_le ⟨h.trans hH.1, hH.2⟩

theorem isDominatedHenselianSubring_henselizationIn {C : Set Ω} {H : Subalgebra k Ω} (hC : C ⊆ H) (hH : IsDominatedHenselianSubring H) :
    IsDominatedHenselianSubring (henselizationIn k C) := by
  have hmem : ∀ x ∈ henselizationIn k C, ∀ H' : Subalgebra k Ω, C ⊆ H' → IsDominatedHenselianSubring H' → x ∈ H' :=
    fun x hx H' h1 h2 => (Algebra.mem_sInf.1 hx) H' ⟨h1, h2⟩
  refine ⟨⟨fun h hh => hH.1.1 h (hmem h hh H hC hH), fun h hh h1 => ?_⟩, ?_⟩
  · refine Algebra.mem_sInf.2 fun H' hH'' => ?_
    exact hH''.2.1.2 h (hmem h hh H' hH''.1 hH''.2) h1
  · intro F hF hcoef h0 h1
    obtain ⟨η, -, hroot, hsmall⟩ := hH.2 F hF (fun i => hmem _ (hcoef i) H hC hH) h0 h1
    refine ⟨η, Algebra.mem_sInf.2 fun H' hH'' => ?_, hroot, hsmall⟩
    obtain ⟨η', hη'H, hroot', hsmall'⟩ :=
      hH''.2.2 F hF (fun i => hmem _ (hcoef i) H' hH''.1 hH''.2) h0 h1
    have : η' = η := eq_of_isRoot_of_norm_lt_one F (fun i => hH.1.1 _ (hmem _ (hcoef i) H hC hH)) h1
      hroot' hroot hsmall' hsmall
    rw [← this]; exact hη'H

theorem henselizationIn_adjoin (C : Set Ω) : henselizationIn k (Algebra.adjoin k C : Set Ω) = henselizationIn k C := by
  unfold henselizationIn
  congr 1
  ext H
  simp only [Set.mem_ofPred_eq, SetLike.coe_subset_coe, Algebra.adjoin_le_iff]

theorem adjoin_le_henselizationIn (C : Set Ω) : Algebra.adjoin k C ≤ henselizationIn k C :=
  Algebra.adjoin_le (subset_henselizationIn' C)

theorem root_mem_relAlgClosure {M : IntermediateField k Ω} {F : Polynomial Ω} (hF : F ≠ 0)
    (hc : ∀ i, F.coeff i ∈ M) {η : Ω} (hη : F.IsRoot η) : η ∈ relAlgClosure M := by
  have hl : F ∈ lifts (algebraMap M Ω) :=
    (lifts_iff_coeff_lifts F).2 fun n => ⟨⟨F.coeff n, hc n⟩, rfl⟩
  obtain ⟨p, hp⟩ := mem_lifts F |>.1 hl
  have hp0 : p ≠ 0 := by rintro rfl; exact hF (by rw [← hp, Polynomial.map_zero])
  have halg : IsAlgebraic M η := ⟨p, hp0, by rw [aeval_def, ← eval_map, hp]; exact hη⟩
  exact (mem_relAlgClosure_iff M η).2 halg.isIntegral

theorem one_le_norm_multiset_prod (s : Multiset Ω) (hs : ∀ x ∈ s, 1 ≤ ‖x‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    nlinarith

theorem isDominatedHenselianSubring_integerSubalgebra [IsAlgClosed Ω] {M : IntermediateField k Ω} (hM : relAlgClosure M = M)
    (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : IsDominatedHenselianSubring (integerSubalgebra M hk) := by
  refine ⟨⟨fun h hh => (show h ∈ normLeOneIn M from hh).2, fun h hh h1 => ?_⟩, ?_⟩
  · refine (show h⁻¹ ∈ normLeOneIn M from ⟨M.inv_mem (show h ∈ normLeOneIn M from hh).1, ?_⟩)
    rw [norm_inv, h1, inv_one]
  · intro F hF hcoef h0 h1
    have hF0 : F ≠ 0 := hF.ne_zero
    have hprod := (IsAlgClosed.splits F).coeff_zero_eq_prod_roots_of_monic hF
    obtain ⟨η, hηr, hηs⟩ : ∃ η ∈ F.roots, ‖η‖ < 1 := by
      by_contra hne
      push Not at hne
      have := one_le_norm_multiset_prod F.roots hne
      rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h0
      linarith
    have hroot : F.IsRoot η := (mem_roots hF0).1 hηr
    have hηM : η ∈ M := by
      have := root_mem_relAlgClosure hF0 (fun i => (show F.coeff i ∈ normLeOneIn M from hcoef i).1) hroot
      rwa [hM] at this
    exact ⟨η, (show η ∈ normLeOneIn M from ⟨hηM, hηs.le⟩), hroot, hηs⟩

theorem isUnit_iff_norm_eq_one_of_isDominatedLocalSubring {H : Subalgebra k Ω} (hH : IsDominatedLocalSubring H) (a : H) :
    IsUnit a ↔ ‖(a : Ω)‖ = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    have e := congrArg (fun x : H => ‖(x : Ω)‖) v.mul_inv
    simp only [Subalgebra.coe_mul, norm_mul, Subalgebra.coe_one, norm_one] at e
    have h1 := hH.1 _ (v : H).2
    have h2 := hH.1 _ ((v⁻¹ : Hˣ) : H).2
    have h3 := norm_nonneg ((v : H) : Ω)
    have h4 := norm_nonneg (((v⁻¹ : Hˣ) : H) : Ω)
    nlinarith
  · intro h
    have ha0 : (a : Ω) ≠ 0 := by intro e; rw [e, norm_zero] at h; exact zero_ne_one h
    have e1 : a * ⟨(a : Ω)⁻¹, hH.2 _ a.2 h⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ ha0])
    exact ⟨⟨a, ⟨(a : Ω)⁻¹, hH.2 _ a.2 h⟩, e1, by rw [mul_comm]; exact e1⟩, rfl⟩

theorem norm_one_sub_eq_one_of_norm_lt_one {a : Ω} (ha : ‖a‖ < 1) : ‖1 - a‖ = 1 := by
  apply le_antisymm
  · refine (le_of_eq (by rw [sub_eq_add_neg])).trans ((IsUltrametricDist.norm_add_le_max _ _).trans ?_)
    rw [norm_one, norm_neg]; exact max_le le_rfl ha.le
  · by_contra hlt
    push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (1 - a) a
    rw [sub_add_cancel, norm_one] at this
    exact absurd this (not_le.2 (max_lt hlt ha))

theorem isLocalRing_of_isDominatedLocalSubring {H : Subalgebra k Ω} (hH : IsDominatedLocalSubring H) : IsLocalRing H := by
  have : Nontrivial H := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : ‖(a : Ω)‖ = 1
  · exact Or.inl ((isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH a).2 h)
  · right
    rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH]
    have : ‖(a : Ω)‖ < 1 := lt_of_le_of_ne (hH.1 _ a.2) h
    simpa using norm_one_sub_eq_one_of_norm_lt_one this

theorem mem_maximalIdeal_iff_norm_lt_one {H : Subalgebra k Ω} (hH : IsDominatedLocalSubring H) (a : H) :
    a ∈ @IsLocalRing.maximalIdeal H _ (isLocalRing_of_isDominatedLocalSubring hH) ↔ ‖(a : Ω)‖ < 1 := by
  let _ := isLocalRing_of_isDominatedLocalSubring hH
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH]
  exact ⟨fun h => lt_of_le_of_ne (hH.1 _ a.2) h, fun h => h.ne⟩

theorem henselianLocalRing_of_isDominatedHenselianSubring {H : Subalgebra k Ω} (hH : IsDominatedHenselianSubring H) : HenselianLocalRing H := by
  let _ := isLocalRing_of_isDominatedLocalSubring hH.1
  refine { toIsLocalRing := isLocalRing_of_isDominatedLocalSubring hH.1, is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  rw [mem_maximalIdeal_iff_norm_lt_one hH.1] at h₁
  rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH.1] at h₂
  set g := taylor a₀ f with hg
  have hgm : g.Monic := by
    unfold Monic; rw [hg, leadingCoeff_taylor]; exact hf
  set G := g.map (algebraMap H Ω) with hG
  have hGm : G.Monic := hgm.map _
  have hGc : ∀ i, G.coeff i ∈ H := fun i => by rw [hG, coeff_map]; exact (g.coeff i).2
  have hG0 : ‖G.coeff 0‖ < 1 := by
    rw [hG, coeff_map, hg, taylor_coeff_zero]; exact h₁
  have hG1 : ‖G.coeff 1‖ = 1 := by
    rw [hG, coeff_map, hg, taylor_coeff_one]; exact h₂
  obtain ⟨η, hηH, hroot, hsmall⟩ := hH.2 G hGm hGc hG0 hG1
  refine ⟨⟨η, hηH⟩ + a₀, ?_, ?_⟩
  · have e : G.eval (algebraMap H Ω ⟨η, hηH⟩) = algebraMap H Ω (g.eval ⟨η, hηH⟩) := by
      rw [hG, eval_map, eval₂_hom]
    have h0 : g.eval ⟨η, hηH⟩ = 0 := by
      apply Subtype.ext
      have h3 : algebraMap H Ω (g.eval ⟨η, hηH⟩) = 0 := e.symm.trans hroot
      rw [ZeroMemClass.coe_zero]; exact h3
    rw [hg, taylor_eval] at h0
    exact h0
  · rw [add_sub_cancel_right, mem_maximalIdeal_iff_norm_lt_one hH.1]
    exact hsmall

end Foliation.Curves.Local.Derivations
