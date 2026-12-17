import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension
open IsLocalRing RingTheory.Sequence
open scoped Pointwise
universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

def HasNonzeroElementKilledBy (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] : Prop := ∃ v : M, v ≠ 0 ∧ ∀ a ∈ I, a • v = 0

theorem exists_isPrime_le_annihilates {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] (h : HasNonzeroElementKilledBy I M) :
    ∃ q : Ideal R, q.IsPrime ∧ I ≤ q ∧ HasNonzeroElementKilledBy q M := by
  obtain ⟨v, hv, hI⟩ := h
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R v hv
  obtain ⟨hp, w, rfl⟩ := isAssociatedPrime_iff.1 hq
  refine ⟨_, hp, fun a ha => hle (by simpa using hI a ha), w, ?_, fun a ha => by simpa using ha⟩
  rintro rfl
  exact hp.ne_top (by simp)

theorem exists_isSMulRegular_mem_or_ideal_annihilates (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (∃ x ∈ I, IsSMulRegular M x) ∨ HasNonzeroElementKilledBy I M := by
  by_contra h
  rw [not_or] at h
  have hsub : (I : Set R) ⊆ ⋃ p ∈ associatedPrimes R M, p := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro x hx
    by_contra hn
    exact h.1 ⟨x, hx, isSMulRegular_iff_right_eq_zero_of_smul.2 fun v hv => by
      by_contra h0; exact hn ⟨v, h0, hv⟩⟩
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R M) (f := id) ⊥ ⊥
    (fun q hq _ _ => hq.isPrime)).1 hsub
  obtain ⟨hp, w, rfl⟩ := isAssociatedPrime_iff.1 hq
  refine h.2 ⟨w, ?_, fun a ha => by simpa using hle ha⟩
  rintro rfl
  exact hp.ne_top (by simp)

omit [IsNoetherianRing R] in
theorem quotSMulTop_mk_eq_zero_iff {M : Type u} [AddCommGroup M] [Module R M] (x : R) (v : M) :
    (Submodule.Quotient.mk v : QuotSMulTop x M) = 0 ↔ ∃ w, x • w = v := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]; simp

omit [IsNoetherianRing R] in
theorem annihilates_quotSMulTop_of_annihilates_quotSMulTop {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] {x y : R} (hx : IsSMulRegular M x)
    (hy : IsSMulRegular M y) (hyI : y ∈ I) (h : HasNonzeroElementKilledBy I (QuotSMulTop x M)) : HasNonzeroElementKilledBy I (QuotSMulTop y M) := by
  obtain ⟨v, hv, hI⟩ := h
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have key : ∀ a ∈ I, ∃ w, x • w = a • v := fun a ha =>
    (quotSMulTop_mk_eq_zero_iff x _).1 (by rw [Submodule.Quotient.mk_smul]; exact hI a ha)
  obtain ⟨w, hw⟩ := key y hyI
  refine ⟨Submodule.Quotient.mk w, fun h0 => hv ?_, fun a ha => ?_⟩
  · obtain ⟨z, rfl⟩ := (quotSMulTop_mk_eq_zero_iff y w).1 h0
    exact (quotSMulTop_mk_eq_zero_iff x v).2 ⟨z, hy (by show y • x • z = y • v; rw [smul_comm, hw])⟩
  · obtain ⟨z, hz⟩ := key a ha
    rw [← Submodule.Quotient.mk_smul]
    exact (quotSMulTop_mk_eq_zero_iff y _).2 ⟨z, hx (by
      show x • y • z = x • a • w
      rw [smul_comm x y, hz, smul_comm x a, hw, smul_comm])⟩

variable [IsLocalRing R]

theorem sup_span_annihilates_quotSMulTop {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hxm : x ∈ maximalIdeal R) (hx : IsSMulRegular M x) (h : HasNonzeroElementKilledBy I M) :
    HasNonzeroElementKilledBy (I ⊔ Ideal.span {x}) (QuotSMulTop x M) := by
  let N : Submodule R M := Submodule.torsionBySet R M I
  have hN : ∀ v, v ∈ N ↔ ∀ a ∈ I, a • v = 0 := fun v => by simp [N, Submodule.mem_torsionBySet_iff]
  have hex : ∃ v ∈ N, ¬ ∃ w, x • w = v := by
    by_contra hn
    push Not at hn
    have hle : N ≤ Ideal.span {x} • N := fun v hv => by
      obtain ⟨w, rfl⟩ := hn v hv
      refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ((hN w).2 fun a ha => hx ?_)
      show x • a • w = x • (0 : M)
      rw [smul_comm, (hN _).1 hv a ha, smul_zero]
    have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ N (IsNoetherian.noetherian N) hle
      (((Ideal.span_singleton_le_iff_mem _).2 hxm).trans (maximalIdeal_le_jacobson _))
    obtain ⟨v, hv, hI⟩ := h
    exact hv (by simpa [h0] using (hN v).2 hI)
  obtain ⟨v, hv, hn⟩ := hex
  refine ⟨Submodule.Quotient.mk v, fun h0 => hn ((quotSMulTop_mk_eq_zero_iff x v).1 h0), fun a ha => ?_⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  rw [← Submodule.Quotient.mk_smul, add_smul, (hN v).1 hv b hb, zero_add]
  exact (quotSMulTop_mk_eq_zero_iff x _).2 ⟨d • v, by rw [mul_smul, smul_comm]⟩

def HasWeaklyRegularSequenceOfLength (R : Type u) [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ rs : List R, rs.length = d ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsWeaklyRegular M rs

theorem depth_le_coheight_of_annihilates : ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], HasWeaklyRegularSequenceOfLength R M d →
    ∀ I : PrimeSpectrum R, HasNonzeroElementKilledBy I.asIdeal M → (d : ℕ∞) ≤ Order.coheight I
  | 0, _, _, _, _, _, _, _ => by simp
  | d + 1, M, _, _, _, ⟨x :: rs, hl, hm, hr⟩, I, hI => by
    obtain ⟨hx, hr⟩ := (isWeaklyRegular_cons_iff M x rs).1 hr
    obtain ⟨q, hq, hle, hk⟩ := exists_isPrime_le_annihilates (sup_span_annihilates_quotSMulTop (hm x (by simp)) hx hI)
    have h1 := depth_le_coheight_of_annihilates d _ ⟨rs, by simpa using hl, fun r h => hm r (by simp [h]), hr⟩ ⟨q, hq⟩ hk
    have hlt : I < ⟨q, hq⟩ := by
      refine lt_of_le_of_ne (le_sup_left.trans hle) fun e => ?_
      obtain ⟨v, hv, hIv⟩ := hI
      have hxI : x ∈ I.asIdeal := by
        rw [e]; exact hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
      exact hv (hx (by show x • v = x • (0 : M); rw [hIv x hxI, smul_zero]))
    push_cast
    exact (add_le_add_left h1 1).trans (Order.coheight_add_one_le hlt)

theorem isWeaklyRegular_of_perm {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {rs rs' : List R}
    (h : IsWeaklyRegular M rs) (hp : rs.Perm rs') (hm : ∀ r ∈ rs, r ∈ maximalIdeal R) : IsWeaklyRegular M rs' :=
  h.of_perm_of_subset_jacobson_annihilator hp fun r hr => maximalIdeal_le_jacobson _ (hm r hr)

theorem depth_quotSMulTop_of_isSMulRegular : ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], HasWeaklyRegularSequenceOfLength R M (d + 1) →
    ∀ x ∈ maximalIdeal R, IsSMulRegular M x → HasWeaklyRegularSequenceOfLength R (QuotSMulTop x M) d
  | 0, _, _, _, _, _, _, _, _ => ⟨[], rfl, by simp, IsWeaklyRegular.nil _ _⟩
  | d + 1, M, _, _, _, ⟨y :: y' :: rs, hl, hm, hr⟩, x, hxm, hx => by
    obtain ⟨hy, hr⟩ := (isWeaklyRegular_cons_iff M y _).1 hr
    have hym := hm y (by simp)
    have hy' := ((isWeaklyRegular_cons_iff _ y' _).1 hr).1
    have hnk : ¬ HasNonzeroElementKilledBy (maximalIdeal R) (QuotSMulTop y M) := fun ⟨v, hv, h⟩ =>
      hv (hy' (by show y' • v = y' • (0 : QuotSMulTop y M); rw [h y' (hm y' (by simp)), smul_zero]))
    obtain ⟨z, hzm, hz⟩ | ⟨v, hv, h⟩ := exists_isSMulRegular_mem_or_ideal_annihilates (maximalIdeal R) (QuotSMulTop x M × QuotSMulTop y M)
    · have hzx : IsSMulRegular (QuotSMulTop x M) z :=
        hz.of_injective (LinearMap.inl R _ _) LinearMap.inl_injective
      have hzy : IsSMulRegular (QuotSMulTop y M) z :=
        hz.of_injective (LinearMap.inr R _ _) LinearMap.inr_injective
      obtain ⟨r1, l1, m1, h1⟩ :=
        depth_quotSMulTop_of_isSMulRegular d _ ⟨y' :: rs, by simpa using hl, fun r h => hm r (by simp_all), hr⟩ z hzm hzy
      have w1 : IsWeaklyRegular M (z :: y :: r1) :=
        isWeaklyRegular_of_perm ((isWeaklyRegular_cons_iff M y _).2 ⟨hy, (isWeaklyRegular_cons_iff _ z _).2 ⟨hzy, h1⟩⟩)
          (.swap _ _ _)
          (by simp only [List.forall_mem_cons]; exact ⟨hym, hzm, m1⟩)
      have w2 : IsWeaklyRegular M [z, x] :=
        isWeaklyRegular_of_perm ((isWeaklyRegular_cons_iff M x _).2 ⟨hx, (isWeaklyRegular_cons_iff _ z _).2 ⟨hzx, .nil _ _⟩⟩)
          (.swap _ _ _)
          (by simp only [List.forall_mem_cons]; exact ⟨hxm, hzm, by simp⟩)
      obtain ⟨hzM, w1⟩ := (isWeaklyRegular_cons_iff M z _).1 w1
      have hxz := ((isWeaklyRegular_cons_iff _ x _).1 ((isWeaklyRegular_cons_iff M z _).1 w2).2).1
      obtain ⟨r2, l2, m2, h2⟩ := depth_quotSMulTop_of_isSMulRegular d _
        ⟨y :: r1, by simp [l1], by simp only [List.forall_mem_cons]; exact ⟨hym, m1⟩, w1⟩ x hxm hxz
      have w3 : IsWeaklyRegular M (x :: z :: r2) :=
        isWeaklyRegular_of_perm ((isWeaklyRegular_cons_iff M z _).2 ⟨hzM, (isWeaklyRegular_cons_iff _ x _).2 ⟨hxz, h2⟩⟩)
          (.swap _ _ _)
          (by simp only [List.forall_mem_cons]; exact ⟨hzm, hxm, m2⟩)
      exact ⟨z :: r2, by simp [l2], by simp only [List.forall_mem_cons]; exact ⟨hzm, m2⟩,
        ((isWeaklyRegular_cons_iff M x _).1 w3).2⟩
    · exfalso
      by_cases h2 : v.2 = 0
      · exact hnk (annihilates_quotSMulTop_of_annihilates_quotSMulTop hx hy hym
          ⟨v.1, fun h1 => hv (Prod.ext h1 h2), fun a ha => congrArg Prod.fst (h a ha)⟩)
      · exact hnk ⟨v.2, h2, fun a ha => congrArg Prod.snd (h a ha)⟩

theorem exists_isWeaklyRegular_mem_prime_length_add_coheight (I : PrimeSpectrum R) : ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    HasWeaklyRegularSequenceOfLength R M d → ∃ rs : List R, (∀ r ∈ rs, r ∈ I.asIdeal) ∧ IsWeaklyRegular M rs ∧
      (d : ℕ∞) ≤ rs.length + Order.coheight I
  | 0, _, _, _, _, _ => ⟨[], by simp, .nil _ _, by simp⟩
  | d + 1, M, _, _, _, h => by
    obtain ⟨x, hxI, hx⟩ | hk := exists_isSMulRegular_mem_or_ideal_annihilates I.asIdeal M
    · obtain ⟨rs, h1, h2, h3⟩ := exists_isWeaklyRegular_mem_prime_length_add_coheight I d _ (depth_quotSMulTop_of_isSMulRegular d M h x (le_maximalIdeal I.2.ne_top hxI) hx)
      refine ⟨x :: rs, by simp only [List.forall_mem_cons]; exact ⟨hxI, h1⟩,
        (isWeaklyRegular_cons_iff M x _).2 ⟨hx, h2⟩, ?_⟩
      rw [List.length_cons]; push_cast
      calc (d : ℕ∞) + 1 ≤ rs.length + Order.coheight I + 1 := add_le_add_left h3 1
        _ = _ := by ring
    · exact ⟨[], by simp, .nil _ _, by simpa using depth_le_coheight_of_annihilates _ M h I hk⟩

theorem depth_le_height_add_ringKrullDim_quotient {d : ℕ} (h : HasWeaklyRegularSequenceOfLength R R d) (I : Ideal R) [hI : I.IsPrime] :
    (d : WithBot ℕ∞) ≤ (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ I) := by
  obtain ⟨rs, h1, h2, h3⟩ := exists_isWeaklyRegular_mem_prime_length_add_coheight ⟨I, hI⟩ d R h
  have hr := h2.isRegular_of_isLocalization_of_mem (Localization.AtPrime I) I h1
  have e := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height I (Localization.AtPrime I), List.length_map] at e
  have hnt : Nontrivial (Localization.AtPrime I ⧸
      Ideal.ofList (rs.map (algebraMap R (Localization.AtPrime I)))) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => hr.2 (by rw [h]; simp)
  have hl : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ I.height := by
    rw [← e]; exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  have e1 : ringKrullDim (R ⧸ I) = (Order.coheight (⟨I, hI⟩ : PrimeSpectrum R) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]; rfl
  rw [e1]
  calc (d : WithBot ℕ∞) ≤ ((rs.length + Order.coheight (⟨I, hI⟩ : PrimeSpectrum R) : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast h3
    _ ≤ _ := by rw [WithBot.coe_add]; exact add_le_add_left hl _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension
