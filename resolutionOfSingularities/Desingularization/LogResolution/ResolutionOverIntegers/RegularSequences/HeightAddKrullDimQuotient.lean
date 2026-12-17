import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.HeightAddKrullDimQuotientDefs
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.CycleRationalEquivalenceDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

universe u

namespace HeightAddDimension

open IsLocalRing Ideal

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

lemma height_le_length_of_mem_minimalPrimes_ofList (l : List A) {K : Ideal A} (hK : K ∈ (ofList l).minimalPrimes) :
    K.height ≤ l.length := by
  classical
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span (s := {r | r ∈ l})
    (List.finite_toSet l) hK
  refine h1.trans ?_
  rw [← List.coe_toFinset, Set.ncard_coe_finset]
  exact_mod_cast List.toFinset_card_le l

lemma height_ofList_le_length (l : List A) (hl : ofList l ≠ ⊤) : (ofList l).height ≤ l.length := by
  obtain ⟨K, hK⟩ := Ideal.nonempty_minimalPrimes hl
  rw [Ideal.height_eq_inf_minimalPrimes]
  exact (iInf₂_le K hK).trans (height_le_length_of_mem_minimalPrimes_ofList l hK)

lemma height_ofList_append_eq_length (l : List A) (y : A) (hne : ofList (l ++ [y]) ≠ ⊤)
    (hh : (ofList l).height = l.length) (hy : ∀ K ∈ (ofList l).minimalPrimes, y ∉ K) :
    (ofList (l ++ [y])).height = (l ++ [y]).length := by
  refine le_antisymm (height_ofList_le_length _ hne) ?_
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ (fun P hP => ?_)
  have := hP.isPrime
  have hlP : ofList l ≤ P := le_trans (by rw [ofList_append]; exact le_sup_left) hP.1.2
  have hyP : y ∈ P := hP.1.2 (by
    rw [ofList_append]; exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le hlP
  have := hq.isPrime
  have hlt : q < P := lt_of_le_of_ne hqP (fun e => hy q hq (e ▸ hyP))
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2 : (ofList l).height ≤ q.height := Ideal.height_mono hq.1.2
  rw [hh] at h2
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  exact le_trans (add_le_add h2 le_rfl) h1

lemma exists_mem_not_mem_minimalPrimes_of_length_lt_height (l : List A) (I : Ideal A) (hI : (l.length : ℕ∞) < I.height) :
    ∃ y ∈ I, ∀ K ∈ (ofList l).minimalPrimes, y ∉ K := by
  have hS := (ofList l).finite_minimalPrimes_of_isNoetherianRing
  have : ¬((I : Set A) ⊆ ⋃ K ∈ hS.toFinset, (K : Set A)) := by
    refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
    · rintro K hK - -
      rw [Set.Finite.mem_toFinset] at hK
      exact hK.isPrime
    · push Not
      intro K hK e
      rw [Set.Finite.mem_toFinset] at hK
      have := (Ideal.height_mono e).trans (height_le_length_of_mem_minimalPrimes_ofList l hK)
      exact absurd hI (not_lt.mpr this)
  simp_rw [Set.not_subset, Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset] at this
  obtain ⟨y, hy1, hy2⟩ := this
  exact ⟨y, hy1, fun K hK hyK => hy2 K hK hyK⟩

lemma mem_of_pow_mul_mem_of_forall_mul_mem (I : Ideal A) (y : A) (hreg : ∀ b, y * b ∈ I → b ∈ I) :
    ∀ n : ℕ, ∀ b, y ^ n * b ∈ I → b ∈ I := by
  intro n
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    apply hreg
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact hb

lemma exists_not_mem_sup_span_sub_pow_mul_mem [IsLocalRing A] (I : Ideal A) (y : A) (hy : y ∈ maximalIdeal A) (a₀ : A)
    (ha : a₀ ∉ I) : ∃ c : A, c ∉ I ⊔ span {y} ∧ ∃ n : ℕ, a₀ - y ^ n * c ∈ I := by
  have hyt : (span {y} : Ideal A) ≠ ⊤ := fun h => by
    rw [Ideal.span_singleton_eq_top] at h
    exact (IsLocalRing.mem_maximalIdeal _).mp hy h
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A ⧸ I) (span {y} : Ideal A) hyt
  have hex : ∃ n, (Submodule.Quotient.mk a₀ : A ⧸ I) ∉
      (span {y} : Ideal A) ^ n • (⊤ : Submodule A (A ⧸ I)) := by
    by_contra hcon
    push Not at hcon
    have : (Submodule.Quotient.mk a₀ : A ⧸ I) ∈
        (⨅ i : ℕ, (span {y} : Ideal A) ^ i • ⊤ : Submodule A (A ⧸ I)) :=
      Submodule.mem_iInf _ |>.mpr hcon
    rw [hK, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at this
    exact ha this
  classical
  have hN := Nat.find_spec hex
  have hN0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hN
    rw [h0, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hmem : (Submodule.Quotient.mk a₀ : A ⧸ I) ∈
      (span {y} : Ideal A) ^ n • (⊤ : Submodule A (A ⧸ I)) := by
    have := Nat.find_min hex (show n < Nat.find hex by omega)
    push Not at this
    exact this
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨w, -, hw⟩ := hmem
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective I w
  rw [← Submodule.Quotient.mk_smul] at hw
  refine ⟨c, ?_, n, ?_⟩
  · intro hc
    apply hN
    rw [hn]
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hj
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨Submodule.Quotient.mk t, Submodule.mem_top, ?_⟩
    rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have : y ^ (n + 1) • t - y ^ n • (i + t * y) = - (y ^ n * i) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact I.neg_mem (I.mul_mem_left _ hi)
  · exact (Submodule.Quotient.eq I).mp hw.symm

end

section

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

lemma mem_ofList_of_mul_mem_of_height_append_eq_length (hR : IsWeaklyRegularOfHeightOfListEqLength.{u}) (l : List A) (y : A)
    (hm : ∀ x ∈ l ++ [y], x ∈ maximalIdeal A)
    (hh : (ofList (l ++ [y])).height = (l ++ [y]).length) :
    ∀ b, y * b ∈ ofList l → b ∈ ofList l := by
  have hw := hR A (l ++ [y]) hm hh
  have hreg := hw.regular_mod_prev l.length (by simp)
  have e2 : List.take l.length (l ++ [y]) = l := by simp
  have e3 : (l ++ [y])[l.length]'(by simp) = y := by simp
  rw [e3] at hreg
  rw [e2] at hreg
  have e : (ofList l • (⊤ : Submodule A A)) = ofList l := by rw [smul_eq_mul, Ideal.mul_top]
  intro b hb
  have := @hreg (Submodule.Quotient.mk b) 0 (by
    beta_reduce
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, e, smul_eq_mul]
    exact hb)
  rw [Submodule.Quotient.mk_eq_zero, e] at this
  exact this

theorem le_coheight_of_mul_mem_ofList (hR : IsWeaklyRegularOfHeightOfListEqLength.{u}) (d : ℕ) (hmd : (maximalIdeal A).height = d) :
    ∀ k : ℕ, ∀ l : List A, (∀ x ∈ l, x ∈ maximalIdeal A) → (ofList l).height = l.length →
      l.length + k ≤ d → ∀ a₀ : A, a₀ ∉ ofList l → ∀ P : PrimeSpectrum A,
      (∀ a ∈ P.asIdeal, a * a₀ ∈ ofList l) → (k : ℕ∞) ≤ Order.coheight P := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro l hl hh hk a₀ ha₀ P hP
    obtain ⟨y, hym, hyK⟩ := exists_mem_not_mem_minimalPrimes_of_length_lt_height l (maximalIdeal A)
      (by rw [hmd]; exact_mod_cast (show l.length < d by omega))
    have hm' : ∀ x ∈ l ++ [y], x ∈ maximalIdeal A := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hl x h
      · rw [List.mem_singleton] at h; exact h ▸ hym
    have hne : ofList (l ++ [y]) ≠ ⊤ := fun h => by
      have : ofList (l ++ [y]) ≤ maximalIdeal A := Ideal.span_le.mpr (fun x hx => hm' x hx)
      exact (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ this))
    have hh' := height_ofList_append_eq_length l y hne hh hyK
    have hreg := mem_ofList_of_mul_mem_of_height_append_eq_length hR l y hm' hh'
    have hyP : y ∉ P.asIdeal := fun h => ha₀ (hreg a₀ (hP y h))
    obtain ⟨c, hc, n, hn⟩ := exists_not_mem_sup_span_sub_pow_mul_mem (ofList l) y hym a₀ ha₀
    have hPc : ∀ a ∈ P.asIdeal, a * c ∈ ofList l := by
      intro a ha
      apply mem_of_pow_mul_mem_of_forall_mul_mem (ofList l) y hreg n
      have h1 := hP a ha
      have h2 := (ofList l).mul_mem_left a hn
      have : y ^ n * (a * c) = a * a₀ - a * (a₀ - y ^ n * c) := by ring
      rw [this]
      exact (ofList l).sub_mem h1 h2
    have hJe : ofList (l ++ [y]) = ofList l ⊔ span {y} := by
      rw [ofList_append, ofList_singleton]
    have hcJ : c ∉ ofList (l ++ [y]) := hJe ▸ hc
    have hmc : (Submodule.Quotient.mk c : A ⧸ ofList (l ++ [y])) ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero]
    obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hmc
    obtain ⟨hQp, w, hw⟩ := (isAssociatedPrime_iff).mp hQ
    obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective (ofList (l ++ [y])) w
    have hQc' : ∀ a ∈ Q, a * c' ∈ ofList (l ++ [y]) := by
      intro a ha
      rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero] at ha
      exact ha
    have hc' : c' ∉ ofList (l ++ [y]) := by
      intro h
      apply hQp.ne_top
      rw [eq_top_iff]
      intro a _
      rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact (ofList (l ++ [y])).mul_mem_left a h
    have hmemQ : ∀ a, a * c ∈ ofList (l ++ [y]) → a ∈ Q := by
      intro a ha
      apply hle
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact ha
    let Q' : PrimeSpectrum A := ⟨Q, hQp⟩
    have hPQle : P.asIdeal ≤ Q := fun a ha =>
      hmemQ a (by rw [hJe]; exact Ideal.mem_sup_left (hPc a ha))
    have hyQ : y ∈ Q := hmemQ y (by
      rw [hJe]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self y)))
    have hPQ : P < Q' := by
      refine lt_of_le_of_ne (show P.asIdeal ≤ Q'.asIdeal from hPQle) (fun e => hyP ?_)
      have e' := congrArg PrimeSpectrum.asIdeal e
      rw [e']
      exact hyQ
    have hQ' := ih (l ++ [y]) hm' hh' (by simp; omega) c' hc' Q' hQc'
    have h3 := Order.coheight_add_one_le hPQ
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ Order.coheight Q' + 1 := by gcongr
      _ ≤ Order.coheight P := h3

lemma exists_list_mem_height_ofList_eq_of_le_height (p : Ideal A) [p.IsPrime] :
    ∀ t : ℕ, (t : ℕ∞) ≤ p.height →
      ∃ l : List A, l.length = t ∧ (∀ x ∈ l, x ∈ p) ∧ (ofList l).height = t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨[], rfl, by simp, by simp [Ideal.height_bot]⟩
  | succ t ih =>
    intro ht
    obtain ⟨l, hlen, hlp, hh⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ t) ht)
    obtain ⟨y, hyp, hyK⟩ := exists_mem_not_mem_minimalPrimes_of_length_lt_height l p
      (by rw [hlen]; exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) ht)
    have hm' : ∀ x ∈ l ++ [y], x ∈ p := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hlp x h
      · rw [List.mem_singleton] at h; exact h ▸ hyp
    have hne : ofList (l ++ [y]) ≠ ⊤ := fun h => by
      have : ofList (l ++ [y]) ≤ p := Ideal.span_le.mpr (fun x hx => hm' x hx)
      exact (‹p.IsPrime›).ne_top (top_le_iff.mp (h ▸ this))
    refine ⟨l ++ [y], by simp [hlen], hm', ?_⟩
    rw [height_ofList_append_eq_length l y hne (by rw [hh, hlen]) hyK]
    simp [hlen]

end

lemma ringKrullDim_quotient_eq_coheight {A : Type u} [CommRing A] (P : PrimeSpectrum A) :
    ringKrullDim (A ⧸ P.asIdeal) = Order.coheight P := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  have : PrimeSpectrum.zeroLocus (P.asIdeal : Set A) = Set.Ici P := by
    ext q
    simp [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, PrimeSpectrum.asIdeal_le_asIdeal]
  rw [this]

end HeightAddDimension

open IsLocalRing Ideal in
theorem height_add_krullDim_quotient_eq_krullDim (hR : IsWeaklyRegularOfHeightOfListEqLength.{u}) : HeightAddKrullDimQuotientEqKrullDim.{u} := by
  intro A _ _ p
  have hd : ringKrullDim A = (maximalIdeal A).spanFinrank :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  set d := (maximalIdeal A).spanFinrank with hd0
  have hmd : (maximalIdeal A).height = d := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hd] at this
    exact_mod_cast this
  rw [HeightAddDimension.ringKrullDim_quotient_eq_coheight, PrimeSpectrum.height_eq_orderHeight, hd]
  have hup : Order.height p + Order.coheight p ≤ d := by
    have h1 : ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) p)
    rw [hd] at h1
    exact_mod_cast h1
  have hhle : Order.height p ≤ d := le_trans le_self_add hup
  have hhfin : Order.height p ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hhle
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hhfin
  have hhd : h ≤ d := by rw [← hh] at hhle; exact_mod_cast hhle
  obtain ⟨l, hlen, hlp, hlh⟩ := HeightAddDimension.exists_list_mem_height_ofList_eq_of_le_height p.asIdeal h
    (by rw [PrimeSpectrum.height_eq_orderHeight, ← hh])
  have hlm : ∀ x ∈ l, x ∈ maximalIdeal A :=
    fun x hx => IsLocalRing.le_maximalIdeal p.isPrime.ne_top (hlp x hx)
  have hle : ofList l ≤ p.asIdeal := Ideal.span_le.mpr (fun x hx => hlp x hx)
  have hmin : p.asIdeal ∈ (ofList l).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le hle
      (by rw [hlh, PrimeSpectrum.height_eq_orderHeight, ← hh])
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A
    (A ⧸ ofList l) (by rw [Ideal.annihilator_quotient]; exact hmin)
  obtain ⟨hpp, w, hw⟩ := (isAssociatedPrime_iff).mp hass
  obtain ⟨a₀, rfl⟩ := Submodule.Quotient.mk_surjective (ofList l) w
  have hP : ∀ a ∈ p.asIdeal, a * a₀ ∈ ofList l := by
    intro a ha
    rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at ha
    exact ha
  have ha₀ : a₀ ∉ ofList l := by
    intro h0
    apply hpp.ne_top
    rw [eq_top_iff]
    intro a _
    rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact (ofList l).mul_mem_left a h0
  have hK := HeightAddDimension.le_coheight_of_mul_mem_ofList hR d hmd (d - h) l hlm (by rw [hlh, hlen])
    (by omega) a₀ ha₀ p hP
  have hlow : (d : ℕ∞) ≤ Order.height p + Order.coheight p := by
    rw [← hh]
    calc (d : ℕ∞) = ((h + (d - h) : ℕ) : ℕ∞) := by congr 1; omega
      _ = (h : ℕ∞) + ((d - h : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (h : ℕ∞) + Order.coheight p := by gcongr
  have key := le_antisymm hup hlow
  exact_mod_cast key

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence
