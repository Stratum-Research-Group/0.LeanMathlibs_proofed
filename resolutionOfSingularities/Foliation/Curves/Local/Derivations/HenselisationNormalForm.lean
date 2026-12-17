import Foliation.Curves.Local.Derivations.HenselRootAdjoin

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem isHenselRoot_zero (S : Subalgebra k Ω) : IsHenselRoot S 0 := ⟨by simp, X, monic_X, by simp, by simp⟩

theorem aeval_mem_subalgebra_of_le (A : Subalgebra k Ω) {S : Subalgebra k Ω} (hSA : ∀ s ∈ S, s ∈ A) {x : Ω}
    (hx : x ∈ A) (P : Polynomial S) : aeval x P ∈ A := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Subalgebra.smul_def]
  exact A.mul_mem (hSA _ (P.coeff i).2) (A.pow_mem hx i)

theorem inv_mem_adjoinLocalization {S : Subalgebra k Ω} {η y : Ω} (hy : y ∈ adjoinLocalization S η) (h1 : ‖y‖ = 1) :
    y⁻¹ ∈ adjoinLocalization S η := by
  obtain ⟨P, Q, hQ, rfl⟩ := hy
  have hP : ‖aeval η P‖ = 1 := by rw [norm_div, hQ, div_one] at h1; exact h1
  exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem adjoinLocalization_le_of_mem {S : Subalgebra k Ω} {η η' : Ω} (h : η ∈ adjoinLocalization S η') : adjoinLocalization S η ≤ adjoinLocalization S η' := by
  rintro _ ⟨P, Q, hQ, rfl⟩
  have hA := aeval_mem_subalgebra_of_le (adjoinLocalization S η') (fun s hs => subset_adjoinLocalization S η' hs) h
  rw [div_eq_mul_inv]
  exact mul_mem (hA P) (inv_mem_adjoinLocalization (hA Q) hQ)

section U
variable [IsUltrametricDist Ω]

theorem norm_le_one_of_mem_adjoinLocalization {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η x : Ω}
    (hη : ‖η‖ ≤ 1) (hx : x ∈ adjoinLocalization S η) : ‖x‖ ≤ 1 := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  rw [norm_div, hQ, div_one]
  exact norm_aeval_le_one_of_bounded hS P hη

theorem norm_coeff_zero_lt_one_of_root (p : Polynomial Ω) (hp : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ < 1)
    (hr : p.IsRoot x) : ‖p.coeff 0‖ < 1 := by
  have e := congrArg (eval x) (X_mul_divX_add p)
  rw [hr.eq_zero, eval_add, eval_mul, eval_X, eval_C] at e
  have e' : p.coeff 0 = -(x * eval x (divX p)) := by linear_combination e
  rw [e', norm_neg, norm_mul]
  have : ‖eval x (divX p)‖ ≤ 1 := norm_eval_le_one_of_norm_coeff_le_one _ (fun i => by rw [coeff_divX]; exact hp _) hx.le
  calc ‖x‖ * ‖eval x (divX p)‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hx

variable [CharZero k]

theorem exists_isHenselRoot_adjoinLocalization_sup (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) {η1 η2 : Ω}
    (h1 : IsHenselRoot S η1) (h2 : IsHenselRoot S η2) :
    ∃ η, IsHenselRoot S η ∧ adjoinLocalization S η1 ≤ adjoinLocalization S η ∧ adjoinLocalization S η2 ≤ adjoinLocalization S η := by
  obtain ⟨hη2, G2, hG2, hG2r, hG2c⟩ := h2
  have hc : (aeval η1).toRingHom.comp (C : S →+* Polynomial S) = algebraMap S Ω :=
    RingHom.ext fun s => by simp
  obtain ⟨η, hη, hm1, hm2⟩ := exists_isHenselRoot_mem_adjoinLocalization_of_root hac htriv1 hS hSn h1 (G2.map C) (hG2.map C)
    (by rw [coeff_map, aeval_C]; exact hG2c)
    (by rw [IsRoot, Polynomial.map_map, hc, eval_map_algebraMap]; exact hG2r) hη2
  exact ⟨η, hη, adjoinLocalization_le_of_mem hm1, adjoinLocalization_le_of_mem hm2⟩

def normalFormSubalgebra (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) : Subalgebra k Ω where
  carrier := {x | ∃ η, IsHenselRoot S η ∧ x ∈ adjoinLocalization S η}
  mul_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2⟩ := exists_isHenselRoot_adjoinLocalization_sup hac htriv1 hS hSn h1 h2
    exact ⟨η, hη, mul_mem (l1 ha) (l2 hb)⟩
  add_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2⟩ := exists_isHenselRoot_adjoinLocalization_sup hac htriv1 hS hSn h1 h2
    exact ⟨η, hη, add_mem (l1 ha) (l2 hb)⟩
  algebraMap_mem' c := ⟨0, isHenselRoot_zero S, (adjoinLocalization S 0).algebraMap_mem c⟩

theorem isDominatedHenselianSubring_normalFormSubalgebra (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) :
    IsDominatedHenselianSubring (normalFormSubalgebra hac htriv1 S hS hSn) := by
  refine ⟨⟨fun x ⟨η, hη, hx⟩ => norm_le_one_of_mem_adjoinLocalization hS hη.1.le hx,
    fun x ⟨η, hη, hx⟩ h1 => ⟨η, hη, inv_mem_adjoinLocalization hx h1⟩⟩, ?_⟩
  intro F hF hcoef h0 h1
  obtain ⟨θ, hθr, hθs⟩ := exists_root_norm_lt_one_of_monic hac F hF h0

  have hcomm : ∀ s : Finset ℕ, ∃ η, IsHenselRoot S η ∧ ∀ i ∈ s, F.coeff i ∈ adjoinLocalization S η := by
    intro s
    refine Finset.induction_on s ⟨0, isHenselRoot_zero S, by simp⟩ ?_
    intro i s _ ih
    obtain ⟨η, hη, hs⟩ := ih
    obtain ⟨η', hη', hi'⟩ := hcoef i
    obtain ⟨η'', hη'', l1, l2⟩ := exists_isHenselRoot_adjoinLocalization_sup hac htriv1 hS hSn hη hη'
    exact ⟨η'', hη'', fun j hj => (Finset.mem_insert.1 hj).elim (fun h => h ▸ l2 hi')
      (fun h => l1 (hs j h))⟩
  obtain ⟨η, hη, hcη⟩ := hcomm (Finset.range (F.natDegree + 1))

  have hden : ∀ s : Finset ℕ, (∀ i ∈ s, F.coeff i ∈ adjoinLocalization S η) → ∃ Q : Polynomial S,
      ‖aeval η Q‖ = 1 ∧ ∀ i ∈ s, ∃ P : Polynomial S, F.coeff i * aeval η Q = aeval η P := by
    intro s
    refine Finset.induction_on s (fun _ => ⟨1, by simp, by simp⟩) ?_
    intro i s' _ ih hs
    obtain ⟨Q, hQ, hP⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨Pi, Qi, hQi, hci⟩ := hs i (Finset.mem_insert_self i s')
    have hQi0 : aeval η Qi ≠ 0 := by intro h; rw [h, norm_zero] at hQi; exact zero_ne_one hQi
    refine ⟨Q * Qi, by rw [_root_.map_mul, norm_mul, hQ, hQi, one_mul], fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨Pi * Q, by
        rw [_root_.map_mul, _root_.map_mul, hci, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hQi0]⟩
    · obtain ⟨P, hP⟩ := hP j hj
      exact ⟨P * Qi, by rw [_root_.map_mul, _root_.map_mul, ← mul_assoc, hP]⟩
  obtain ⟨Q, hQ, hP⟩ := hden _ hcη
  set q := aeval η Q with hqdef

  set G2 := F.scaleRoots q with hG2
  have hG2m : G2.Monic := (monic_scaleRoots_iff q).2 hF
  have hl : G2 ∈ lifts (aeval η : Polynomial S →ₐ[S] Ω).toRingHom := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [hG2, coeff_scaleRoots]
    rcases lt_trichotomy i F.natDegree with hi | hi | hi
    · obtain ⟨P, hP⟩ := hP i (Finset.mem_range.2 (by omega))
      refine ⟨P * Q ^ (F.natDegree - i - 1), ?_⟩
      show aeval η (P * Q ^ (F.natDegree - i - 1)) = F.coeff i * q ^ (F.natDegree - i)
      rw [_root_.map_mul, _root_.map_pow, ← hP, ← hqdef, mul_assoc, ← pow_succ']
      congr 2
      omega
    · subst hi
      refine ⟨1, ?_⟩
      simp [hF.coeff_natDegree]
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  obtain ⟨B, hB, -, hBm⟩ := lifts_and_natDegree_eq_and_monic hl hG2m
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hQ; exact zero_ne_one hQ
  have hB1 : ‖aeval η (B.coeff 1)‖ = 1 := by
    have := congrArg (fun p => p.coeff 1) hB
    simp only [coeff_map] at this
    rw [show aeval η (B.coeff 1) = (aeval η).toRingHom (B.coeff 1) from rfl, this, hG2,
      coeff_scaleRoots, norm_mul, h1, norm_pow, hQ, one_pow, one_mul]
  have hroot : (B.map (aeval η).toRingHom).IsRoot (q * θ) := by
    rw [hB, hG2, IsRoot]
    have := scaleRoots_eval₂_mul (RingHom.id Ω) θ q (p := F)
    simp only [eval₂_id, RingHom.id_apply] at this
    rw [this, hθr.eq_zero, mul_zero]
  have hqθ : ‖q * θ‖ < 1 := by rw [norm_mul, hQ, one_mul]; exact hθs
  obtain ⟨η', hη', hm, hqθm⟩ := exists_isHenselRoot_mem_adjoinLocalization_of_root hac htriv1 hS hSn hη B hBm hB1 hroot hqθ
  have hq' : q ∈ adjoinLocalization S η' := adjoinLocalization_le_of_mem hm (aeval_mem_adjoinLocalization S η Q)
  have hθ : θ = (q * θ) * q⁻¹ := by field_simp
  exact ⟨θ, ⟨η', hη', by rw [hθ]; exact mul_mem hqθm (inv_mem_adjoinLocalization hq' hQ)⟩, hθr, hθs⟩

theorem henselizationIn_le_normalFormSubalgebra (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) :
    henselizationIn k (S : Set Ω) ≤ normalFormSubalgebra hac htriv1 S hS hSn :=
  henselizationIn_le (fun s hs => ⟨0, isHenselRoot_zero S, subset_adjoinLocalization S 0 hs⟩) (isDominatedHenselianSubring_normalFormSubalgebra hac htriv1 S hS hSn)

end U

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem henselizationInNormalForm (K : IntermediateField k Ω) : HenselizationInNormalForm K := by
  intro h S hS hSn x hx
  have := h.2.1
  have := h.1
  obtain ⟨η, ⟨hηs, G, hG, hGr, hGc⟩, P, Q, hQ, rfl⟩ :=
    henselizationIn_le_normalFormSubalgebra h.2.2.isAlgClosed h.2.2.norm_algebraMap_eq_one S hS hSn hx
  have hGc' : ∀ i, ‖(G.map (algebraMap S Ω)).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact hS _ (G.coeff i).2
  have hcf : ∀ (R : Polynomial S) (i : ℕ),
      ∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ (R.map (algebraMap S Ω)).coeff i = a / s := fun R i =>
    ⟨(R.coeff i : Ω), (R.coeff i).2, 1, S.one_mem, norm_one, by rw [coeff_map, div_one]; rfl⟩
  refine ⟨P.map (algebraMap S Ω), Q.map (algebraMap S Ω), G.map (algebraMap S Ω), η,
    fun i => ⟨hcf P i, hcf Q i, hcf G i⟩, hG.map _, ?_, ?_, (isRoot_map_algebraMap_iff G η).2 hGr, hηs, ?_, ?_⟩
  · exact norm_coeff_zero_lt_one_of_root _ hGc' hηs ((isRoot_map_algebraMap_iff G η).2 hGr)
  · rw [coeff_map]; exact hGc
  · rw [eval_map_algebraMap]; exact hQ
  · rw [eval_map_algebraMap, eval_map_algebraMap]

end Foliation.Curves.Local.Derivations
