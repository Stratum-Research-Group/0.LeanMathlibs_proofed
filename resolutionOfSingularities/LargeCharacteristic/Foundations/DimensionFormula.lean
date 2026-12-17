import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Foundations.Dimension

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

section Integral

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C] [Algebra.IsIntegral R C]

theorem dimensionFormula_height_le_under (Q : Ideal C) [Q.IsPrime] :
    Q.height ≤ (Q.under R).height := by
  have hsm : StrictMono (PrimeSpectrum.comap (algebraMap R C)) := by
    intro I J hIJ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hIJ ⊢
    exact Ideal.IsIntegral.comap_lt_comap (R := R) hIJ
  have h := Order.height_le_height_apply_of_strictMono _ hsm (⟨Q, inferInstance⟩ : PrimeSpectrum C)
  have e1 := PrimeSpectrum.height_eq_orderHeight (⟨Q, inferInstance⟩ : PrimeSpectrum C)
  have e2 := PrimeSpectrum.height_eq_orderHeight
    (PrimeSpectrum.comap (algebraMap R C) (⟨Q, inferInstance⟩ : PrimeSpectrum C))
  calc Q.height = _ := e1
    _ ≤ _ := h
    _ = (Q.under R).height := e2.symm

theorem dimensionFormula_height_eq_under [IsDomain R] [IsIntegrallyClosed R] [IsDomain C]
    [FaithfulSMul R C] [IsNoetherianRing R] [IsNoetherianRing C] (Q : Ideal C) [Q.IsPrime] :
    Q.height = (Q.under R).height := by
  refine le_antisymm (dimensionFormula_height_le_under Q) ?_
  have : Q.LiesOver (Q.under R) := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q]
  exact le_self_add

theorem dimensionFormula_ringKrullDim_quotient_under (Q : Ideal C) :
    ringKrullDim (C ⧸ Q) = ringKrullDim (R ⧸ Q.under R) :=
  (ringKrullDim_eq_of_isIntegral (A := R ⧸ Q.under R) (B := C ⧸ Q)
    Ideal.algebraMap_quotient_injective).symm

end Integral

section Polynomial

variable (k : Type*) [Field k]

theorem dimensionFormula_ringKrullDim_mvPolynomial (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add, WithBot.coe_natCast]

variable {k}

private lemma dimensionFormula_degreeOf_rename_succAbove {n : ℕ} (i : Fin (n + 1))
    (h : MvPolynomial (Fin n) k) : MvPolynomial.degreeOf i (MvPolynomial.rename i.succAbove h) = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  by_contra hne
  have hv : i ∈ (MvPolynomial.rename i.succAbove h).vars :=
    (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
  exact Fin.succAbove_ne i j hj

theorem dimensionFormula_le_ringKrullDim_quotient_prime {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) k} (hf : Prime f) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {f}) := by
  classical
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf

  obtain ⟨d, hd, hd0⟩ : ∃ d ∈ f.support, d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
      ext m
      rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]
        by_contra hne
        exact hm (hcon m (MvPolynomial.mem_support_iff.mpr hne))
    have hc0 : MvPolynomial.coeff 0 f ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hC
      exact hf.ne_zero hC
    exact hf.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd0 (Finsupp.ext hcon)
  have hdeg : 0 < MvPolynomial.degreeOf i f :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (MvPolynomial.monomial_le_degreeOf i hd)
  set y : Fin n → MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {f} :=
    fun j => Ideal.Quotient.mk _ (MvPolynomial.X (i.succAbove j)) with hy
  have hind : AlgebraicIndependent k y := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro h hh
    have e : MvPolynomial.aeval y h =
        Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.rename i.succAbove h) := by
      have e1 : (Ideal.Quotient.mkₐ k (Ideal.span {f})) (MvPolynomial.rename i.succAbove h) =
          MvPolynomial.aeval (fun j => Ideal.Quotient.mkₐ k (Ideal.span {f})
            (MvPolynomial.X (i.succAbove j))) h := by
        rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename i.succAbove h),
          MvPolynomial.aeval_rename, ← MvPolynomial.comp_aeval_apply]
        rfl
      rw [← Ideal.Quotient.mkₐ_eq_mk k, e1]
      rfl
    rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hh
    obtain ⟨g, hg⟩ := hh
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero] at hg
      exact MvPolynomial.rename_injective _ (Fin.succAbove_right_injective) (by rw [hg, map_zero])
    · have h1 := congrArg (MvPolynomial.degreeOf i) hg
      rw [dimensionFormula_degreeOf_rename_succAbove, MvPolynomial.degreeOf_mul_eq hf.ne_zero hg0] at h1
      omega
  exact le_ringKrullDim_of_algebraicIndependent y hind

end Polynomial

section Polynomial2

variable {k : Type*} [Field k]

private lemma dimensionFormula_height_succ_le {α β : Type*} [PartialOrder α] [PartialOrder β]
    (F : α → β) (hF : StrictMono F) (b : β) (hb : ∀ a, b < F a) (a : α) :
    Order.height a + 1 ≤ Order.height (F a) := by
  classical
  let G : WithBot α → β := fun x => WithBot.recBotCoe b F x
  have hG : StrictMono G := by
    intro x y hxy
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy (lt_irrefl _)
      | coe y => exact hb y
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy (not_lt_bot)
      | coe y => exact hF (WithBot.coe_lt_coe.mp hxy)
  have h := Order.height_le_height_apply_of_strictMono G hG (a : WithBot α)
  rw [Order.height_coe_withBot] at h
  exact h

private lemma dimensionFormula_height_quotient_add_one_le {R : Type*} [CommRing R] [IsDomain R]
    {f : R} (hf : f ≠ 0) (P : Ideal R) [P.IsPrime] (hfP : f ∈ P) :
    haveI := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk (Ideal.span {f}))
      Ideal.Quotient.mk_surjective (I := P) (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem P).mpr hfP)
    (P.map (Ideal.Quotient.mk (Ideal.span {f}))).height + 1 ≤ P.height := by
  set π := Ideal.Quotient.mk (Ideal.span {f})
  have hker : RingHom.ker π ≤ P := by
    rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem P).mpr hfP
  have hP' := Ideal.map_isPrime_of_surjective (f := π) Ideal.Quotient.mk_surjective hker
  let F : PrimeSpectrum (R ⧸ Ideal.span {f}) → PrimeSpectrum R := PrimeSpectrum.comap π
  have hF : StrictMono F := by
    intro I J hIJ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hIJ ⊢
    refine lt_of_le_of_ne (Ideal.comap_mono hIJ.le) fun h => hIJ.ne ?_
    have h2 := congrArg (Ideal.map π) h
    change (I.asIdeal.comap π).map π = (J.asIdeal.comap π).map π at h2
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h2
  have hb : ∀ I, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < F I := by
    intro I
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne bot_le fun h => hf ?_
    have : f ∈ I.asIdeal.comap π := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      exact I.asIdeal.zero_mem
    have h' : f ∈ (⊥ : Ideal R) := by
      change f ∈ (F I).asIdeal at this
      rw [← h] at this; exact this
    exact (Submodule.mem_bot R).mp h'
  have h := dimensionFormula_height_succ_le F hF _ hb ⟨P.map π, hP'⟩
  have e1 := PrimeSpectrum.height_eq_orderHeight (⟨P.map π, hP'⟩ : PrimeSpectrum (R ⧸ Ideal.span {f}))
  have e2 := PrimeSpectrum.height_eq_orderHeight (F ⟨P.map π, hP'⟩)
  have e3 : (F ⟨P.map π, hP'⟩).asIdeal = P := by
    change (P.map π).comap π = P
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left]
    exact hker
  rw [e3] at e2
  rw [e1, e2]
  exact h

theorem dimensionFormula_mvPolynomial_le (s : ℕ) (P : Ideal (MvPolynomial (Fin s) k)) [P.IsPrime] :
    (s : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin s) k ⧸ P) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  by_cases hP0 : P = ⊥
  · subst hP0
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      dimensionFormula_ringKrullDim_mvPolynomial]
    simp
  obtain ⟨f, hfP, hf⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹P.IsPrime› hP0
  have hfprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  set C' := MvPolynomial (Fin s) k ⧸ Ideal.span {f}
  obtain ⟨t, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k C'
  let alg : Algebra (MvPolynomial (Fin t) k) C' := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin t) k) C' := alg
  letI : SMul (MvPolynomial (Fin t) k) C' := alg.toSMul
  letI : Module (MvPolynomial (Fin t) k) C' := alg.toModule
  have : Algebra.IsIntegral (MvPolynomial (Fin t) k) C' := ⟨fun x => hgint x⟩
  have : FaithfulSMul (MvPolynomial (Fin t) k) C' :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin t) k) C').mpr hginj
  have hdimC' : ringKrullDim C' = t := by
    rw [← ringKrullDim_eq_of_isIntegral (A := MvPolynomial (Fin t) k) (B := C') hginj,
      dimensionFormula_ringKrullDim_mvPolynomial]
  have hts : t < s := by
    have h := ringKrullDim_quotient_lt (Ideal.span {f}) (by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hf.ne_zero)
      (by
        rw [dimensionFormula_ringKrullDim_mvPolynomial]
        rw [← WithBot.coe_natCast, ← WithBot.coe_top]
        exact WithBot.coe_lt_coe.mpr (ENat.coe_lt_top s))
    rw [hdimC', dimensionFormula_ringKrullDim_mvPolynomial] at h
    exact_mod_cast h
  have hst : s ≤ t + 1 := by
    cases s with
    | zero => omega
    | succ n =>
      have h := dimensionFormula_le_ringKrullDim_quotient_prime hf
      rw [hdimC'] at h
      have : n ≤ t := by exact_mod_cast h
      omega
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {f})) ≤ P := by
    rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem P).mpr hfP
  haveI hP' := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk (Ideal.span {f}))
    Ideal.Quotient.mk_surjective hker
  set P' := P.map (Ideal.Quotient.mk (Ideal.span {f}))
  have ihP := ih t hts (P'.under (MvPolynomial (Fin t) k))
  rw [← dimensionFormula_height_eq_under (R := MvPolynomial (Fin t) k) (C := C') P',
    ← dimensionFormula_ringKrullDim_quotient_under (R := MvPolynomial (Fin t) k) (C := C') P'] at ihP
  have hdq : ringKrullDim (C' ⧸ P') = ringKrullDim (MvPolynomial (Fin s) k ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE
      ((Ideal.span_singleton_le_iff_mem P).mpr hfP))
  rw [hdq] at ihP
  have hh := dimensionFormula_height_quotient_add_one_le hf.ne_zero P hfP
  calc (s : WithBot ℕ∞) ≤ ((t + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hst
    _ = (t : WithBot ℕ∞) + 1 := by push_cast; rfl
    _ ≤ ((P'.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin s) k ⧸ P)) + 1 := by gcongr
    _ = (((P'.height + 1 : ℕ∞)) : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin s) k ⧸ P) := by
      rw [WithBot.coe_add]; push_cast; ring
    _ ≤ (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin s) k ⧸ P) := by
      gcongr

end Polynomial2

section Affine

variable {C : Type*} [CommRing C] [IsDomain C]

theorem dimensionFormula_height_add_ringKrullDim_quotient (k : Type*) [Field k] [Algebra k C]
    [Algebra.FiniteType k C] (Q : Ideal C) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (C ⧸ Q) = ringKrullDim C := by
  refine le_antisymm (height_add_ringKrullDim_quotient_le Q) ?_
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k C
  let alg : Algebra (MvPolynomial (Fin s) k) C := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin s) k) C := alg
  letI : SMul (MvPolynomial (Fin s) k) C := alg.toSMul
  letI : Module (MvPolynomial (Fin s) k) C := alg.toModule
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) C := ⟨fun x => hgint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) C :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin s) k) C).mpr hginj
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hdim : ringKrullDim C = s := by
    rw [← ringKrullDim_eq_of_isIntegral (A := MvPolynomial (Fin s) k) (B := C) hginj,
      dimensionFormula_ringKrullDim_mvPolynomial]
  rw [hdim, dimensionFormula_height_eq_under (R := MvPolynomial (Fin s) k) Q,
    dimensionFormula_ringKrullDim_quotient_under (R := MvPolynomial (Fin s) k) Q]
  exact dimensionFormula_mvPolynomial_le s _

theorem dimensionFormula_exists_ringKrullDim_eq (k : Type*) [Field k] [Algebra k C]
    [Algebra.FiniteType k C] : ∃ n : ℕ, ringKrullDim C = n := by
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k C
  let alg : Algebra (MvPolynomial (Fin s) k) C := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin s) k) C := alg
  letI : SMul (MvPolynomial (Fin s) k) C := alg.toSMul
  letI : Module (MvPolynomial (Fin s) k) C := alg.toModule
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) C := ⟨fun x => hgint x⟩
  exact ⟨s, by rw [← ringKrullDim_eq_of_isIntegral (A := MvPolynomial (Fin s) k) (B := C) hginj,
    dimensionFormula_ringKrullDim_mvPolynomial]⟩

end Affine

private lemma dimensionFormula_exists_nat {x : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ x)
    (h : x ≤ n) : ∃ m : ℕ, x = m ∧ m ≤ n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      rw [← WithBot.coe_natCast] at h
      have h' := WithBot.coe_le_coe.mp h
      simp at h'
    | coe m =>
      refine ⟨m, rfl, ?_⟩
      rw [← WithBot.coe_natCast] at h
      exact_mod_cast WithBot.coe_le_coe.mp h

section Local

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]

theorem dimensionFormula_local (k : Type*) [Field k] [Algebra k O] [Algebra.EssFiniteType k O]
    (c : Ideal O) [c.IsPrime] :
    (c.height : WithBot ℕ∞) + ringKrullDim (O ⧸ c) = ringKrullDim O := by
  classical
  set C := Algebra.EssFiniteType.subalgebra k O
  set M := Algebra.EssFiniteType.submonoid k O
  set Q := (maximalIdeal O).comap (algebraMap C O) with hQ
  set c' := c.comap (algebraMap C O) with hc'
  have hcQ : c' ≤ Q := Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
  have h1 : c.height = c'.height := (IsLocalization.height_under M c).symm
  have h2 : ringKrullDim O = Q.height := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← IsLocalization.height_under M (maximalIdeal O)]
  have hI : c'.map (algebraMap C O) = c := IsLocalization.map_under M O c
  have h3 : ringKrullDim (O ⧸ c) = (Q.map (Ideal.Quotient.mk c')).height := by
    rw [← hI]
    set I := c'.map (algebraMap C O)
    have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by rw [hI]; exact Ideal.IsPrime.ne_top ‹_›)
    have : IsLocalRing (O ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I) :=
      Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
    have hmem : ∀ z : O, Ideal.Quotient.mk I z ∈ maximalIdeal (O ⧸ I) ↔ z ∈ maximalIdeal O := by
      intro z
      rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
        isUnit_map_iff (Ideal.Quotient.mk I)]
    have hund : (maximalIdeal (O ⧸ I)).under (C ⧸ c') = Q.map (Ideal.Quotient.mk c') := by
      ext z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.mem_quotient_iff_mem hcQ, Ideal.under, Ideal.mem_comap,
        Ideal.Quotient.algebraMap_quotient_map_quotient, hmem]
      rfl
    rw [← maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalization.height_under (Algebra.algebraMapSubmonoid (C ⧸ c') M) (maximalIdeal (O ⧸ I)),
      hund]
  have : (Q.map (Ideal.Quotient.mk c')).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hcQ)
  have fQ := dimensionFormula_height_add_ringKrullDim_quotient k Q
  have fc := dimensionFormula_height_add_ringKrullDim_quotient k c'
  have fq := dimensionFormula_height_add_ringKrullDim_quotient k (Q.map (Ideal.Quotient.mk c'))
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hcQ)] at fq
  obtain ⟨D, hD⟩ := dimensionFormula_exists_ringKrullDim_eq (C := C) k
  obtain ⟨D', hD'⟩ := dimensionFormula_exists_ringKrullDim_eq (C := C ⧸ c') k
  have hD'le : D' ≤ D := by
    have := ringKrullDim_quotient_le (R := C) c'
    rw [hD, hD'] at this; exact_mod_cast this
  have : Nontrivial (C ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨a, ha, -⟩ := dimensionFormula_exists_nat (x := ringKrullDim (C ⧸ Q)) (n := D)
    ringKrullDim_nonneg_of_nontrivial (by rw [← hD]; exact ringKrullDim_quotient_le Q)
  obtain ⟨hq, hhq, -⟩ := dimensionFormula_exists_nat (x := (Q.height : WithBot ℕ∞)) (n := D)
    (by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ Q.height)) (by rw [← hD]; exact Ideal.height_le_ringKrullDim_of_isPrime)
  obtain ⟨hc, hhc, -⟩ := dimensionFormula_exists_nat (x := (c'.height : WithBot ℕ∞)) (n := D)
    (by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ c'.height)) (by rw [← hD]; exact Ideal.height_le_ringKrullDim_of_isPrime)
  obtain ⟨hm, hhm, -⟩ := dimensionFormula_exists_nat
    (x := ((Q.map (Ideal.Quotient.mk c')).height : WithBot ℕ∞)) (n := D')
    (by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ (Q.map (Ideal.Quotient.mk c')).height)) (by rw [← hD']; exact Ideal.height_le_ringKrullDim_of_isPrime)
  rw [ha, hhq, hD] at fQ
  rw [hhc, hD, hD'] at fc
  rw [hhm, ha, hD'] at fq
  have n1 : hq + a = D := by exact_mod_cast fQ
  have n2 : hc + D' = D := by exact_mod_cast fc
  have n3 : hm + a = D' := by exact_mod_cast fq
  rw [h1, h3, h2, hhc, hhm, hhq]
  have : hc + hm = hq := by omega
  rw [← this]
  push_cast
  rfl

end Local

end LargeCharacteristic

end

