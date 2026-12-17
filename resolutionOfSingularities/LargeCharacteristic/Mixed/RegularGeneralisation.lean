import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.Mixed.RegularMonomial
import LargeCharacteristic.Stage.RegularLocalCriteria
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.BlowUp.FlatLocal
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.Mixed.CohenStructure
import LargeCharacteristic.StatementExcellent

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open IsLocalRing

section Chain

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

private theorem regularGeneralisation_span_isPrime {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : Fin k → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) :
    (Ideal.span (Set.range x)).IsPrime := by
  have := (regularQuotient_of_independent x hx hind).1
  have := LargeCharacteristic.IsRegularLocalRing.isDomain (R ⧸ Ideal.span (Set.range x))
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

private theorem regularGeneralisation_init_independent {k : ℕ} (x : Fin (k + 1) → R)
    (hind : ∀ a : Fin (k + 1) → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 →
      ∀ i, a i ∈ maximalIdeal R) :
    ∀ a : Fin k → R, ∑ i, a i * Fin.init x i ∈ maximalIdeal R ^ 2 →
      ∀ i, a i ∈ maximalIdeal R := by
  intro a ha i
  have h := hind (Fin.snoc a 0) (by
    rw [Fin.sum_univ_castSucc]
    simpa [Fin.snoc_castSucc, Fin.snoc_last, Fin.init] using ha) i.castSucc
  simpa [Fin.snoc_castSucc] using h

private theorem regularGeneralisation_height_span :
    ∀ (k : ℕ) (x : Fin k → R), (∀ i, x i ∈ maximalIdeal R) →
      (∀ a : Fin k → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) →
      (k : ℕ∞) ≤ (Ideal.span (Set.range x)).height := by
  intro k
  induction k with
  | zero => intro x _ _; simp
  | succ k ih =>
    intro x hx hind
    have hind' := regularGeneralisation_init_independent x hind
    have hh' := ih (Fin.init x) (fun i => hx _) hind'
    have hP' := regularGeneralisation_span_isPrime (Fin.init x) (fun i => hx _) hind'
    have hP := regularGeneralisation_span_isPrime x hx hind
    have hlt : Ideal.span (Set.range (Fin.init x)) < Ideal.span (Set.range x) := by
      refine lt_of_le_of_ne (Ideal.span_mono ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, rfl⟩
      · intro heq
        have hmem : x (Fin.last k) ∈ Ideal.span (Set.range (Fin.init x)) :=
          heq ▸ Ideal.subset_span ⟨_, rfl⟩
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
        have h0 : ∑ i, (Fin.snoc (fun i => -c i) 1 : Fin (k + 1) → R) i * x i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, neg_mul, Finset.sum_neg_distrib]
          rw [← hc]
          simp [Fin.init, smul_eq_mul]
        have h1 := hind _ (h0 ▸ Ideal.zero_mem _) (Fin.last k)
        simp only [Fin.snoc_last] at h1
        exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal R).ne_top h1
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (Ideal.span (Set.range (Fin.init x))).height + 1 := by gcongr
      _ ≤ _ := hstep

end Chain

section Base

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

private theorem regularGeneralisation_base {n : ℕ} (z : Fin (n + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = (n + 1 : ℕ))
    (y : Ideal R) [y.IsPrime] (hy : ∀ j : Fin n, z j.castSucc ∈ y)
    (hlast : z (Fin.last n) ∉ y) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hind := (regularLocalCriteria_of_span_eq z hz (le_of_eq (by rw [hdim]; rfl))).2
  have hind' := regularGeneralisation_init_independent z hind
  obtain ⟨hregJ, hdimJ⟩ := regularQuotient_of_independent (Fin.init z) (fun i => hzm _) hind'
  set J := Ideal.span (Set.range (Fin.init z)) with hJ
  have hJprime : J.IsPrime := regularGeneralisation_span_isPrime _ (fun i => hzm _) hind'
  have hJy : J ≤ y := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hy j)

  have hle1 : ringKrullDim (R ⧸ J) ≤ 1 := by
    have h := hdimJ
    rw [hdim, Fintype.card_fin] at h
    cases hd : ringKrullDim (R ⧸ J) with
    | bot => exact bot_le
    | coe e =>
      rw [hd] at h
      cases e with
      | top =>
        exfalso
        have h' : (((⊤ : ℕ∞) + (n : ℕ∞) : ℕ∞) : WithBot ℕ∞) =
            ((((n + 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) := by
          convert h using 1
          exact WithBot.coe_add _ _
        rw [WithBot.coe_inj, top_add] at h'
        exact ENat.top_ne_natCast (n + 1) h'
      | coe k =>
        have h' : ((k + n : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
          rw [← h]; push_cast; rfl
        have h'' : k + n = n + 1 := by exact_mod_cast h'
        have hk : k ≤ 1 := by omega
        exact_mod_cast hk
  have hdom : IsDomain (R ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).mpr hJprime
  have hkd : Ring.KrullDimLE 1 (R ⧸ J) := Ring.krullDimLE_iff.mpr (by exact_mod_cast hle1)

  have hyJ : y ≤ J := by
    intro a ha
    by_contra haJ
    have hne : y.map (Ideal.Quotient.mk J) ≠ ⊥ := by
      intro h
      apply haJ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have : Ideal.Quotient.mk J a ∈ y.map (Ideal.Quotient.mk J) := Ideal.mem_map_of_mem _ ha
      rw [h] at this
      exact (Submodule.mem_bot _).mp this
    have hYprime : (y.map (Ideal.Quotient.mk J)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hJy)
    have hYmax : (y.map (Ideal.Quotient.mk J)).IsMaximal :=
      (Ring.krullDimLE_one_iff_of_isPrime_bot.mp hkd) _ hne hYprime
    have hymax : y.IsMaximal := by
      have h := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective (K := y.map (Ideal.Quotient.mk J))
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hJy] at h
    exact hlast ((IsLocalRing.eq_maximalIdeal hymax) ▸ hzm (Fin.last n))
  have hyeq : y = J := le_antisymm hyJ hJy
  have hht : (n : ℕ∞) ≤ y.height := by
    rw [hyeq]
    simpa using regularGeneralisation_height_span n (Fin.init z) (fun i => hzm _) hind'
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height y, ← Localization.AtPrime.map_eq_maximalIdeal]
  have hspan : y.map (algebraMap R (Localization.AtPrime y)) =
      Ideal.span (algebraMap R (Localization.AtPrime y) '' Set.range (Fin.init z)) := by
    rw [congrArg (fun I => Ideal.map (algebraMap R (Localization.AtPrime y)) I) hyeq, hJ,
      Ideal.map_span]
  have hcard : (algebraMap R (Localization.AtPrime y) '' Set.range (Fin.init z)).ncard ≤ n := by
    calc _ ≤ (Set.range (Fin.init z)).ncard := Set.ncard_image_le (Set.finite_range _)
      _ = ((Fin.init z) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfin : (y.map (algebraMap R (Localization.AtPrime y))).spanFinrank ≤ n := by
    rw [hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_range _).image _)).trans hcard
  calc ((y.map (algebraMap R (Localization.AtPrime y))).spanFinrank : WithBot ℕ∞)
      ≤ ((n : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hfin
    _ ≤ ((y.height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hht

end Base
section Chart

variable {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (z : Fin (n + 1) → R)

private def regularGeneralisationU (j : Fin n) : Localization.Away (z (Fin.last n)) :=
  algebraMap R _ (z j.castSucc) * IsLocalization.Away.invSelf (z (Fin.last n))

private def regularGeneralisationTheta :
    MvPolynomial (Fin n) R →ₐ[R] Localization.Away (z (Fin.last n)) :=
  MvPolynomial.aeval (regularGeneralisationU z)

private theorem regularGeneralisation_pow_mul_theta (F : MvPolynomial (Fin n) R) (N : ℕ)
    (hN : F.totalDegree ≤ N) :
    algebraMap R (Localization.Away (z (Fin.last n))) (z (Fin.last n)) ^ N *
        regularGeneralisationTheta z F =
      algebraMap R _ (∑ α ∈ F.support, F.coeff α *
        ((∏ j, z j.castSucc ^ α j) * z (Fin.last n) ^ (N - ∑ j, α j))) := by
  rw [regularGeneralisationTheta, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsum : (α.sum fun _ e => e) = ∑ j, α j := Finsupp.sum_fintype _ _ (fun _ => rfl)
  have hle : ∑ j, α j ≤ N := hsum ▸ (MvPolynomial.le_totalDegree hα).trans hN
  set x := algebraMap R (Localization.Away (z (Fin.last n))) (z (Fin.last n)) with hx
  have hxinv : x * IsLocalization.Away.invSelf (z (Fin.last n)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  have key : x ^ (∑ j, α j) * ∏ j, regularGeneralisationU z j ^ α j =
      ∏ j, algebraMap R _ (z j.castSucc) ^ α j := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [regularGeneralisationU, ← mul_pow, mul_left_comm, hxinv, mul_one]
  calc x ^ N * (algebraMap R _ (MvPolynomial.coeff α F) * ∏ j, regularGeneralisationU z j ^ α j)
      = algebraMap R _ (MvPolynomial.coeff α F) * x ^ (N - ∑ j, α j) *
          (x ^ (∑ j, α j) * ∏ j, regularGeneralisationU z j ^ α j) := by
        rw [← pow_sub_mul_pow x hle]
        ring
    _ = _ := by
        rw [key]
        simp only [map_mul, map_prod, map_pow, hx]
        ring

private theorem regularGeneralisation_pow_le (hz : Ideal.span (Set.range z) = maximalIdeal R) :
    ∀ k : ℕ, maximalIdeal R ^ k ≤ regularMonomialIdeal z (fun _ => (1 : ℝ)) k := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ k ih =>
    refine (pow_succ (maximalIdeal R) k ▸ Ideal.mul_mono ih hz.ge).trans ?_
    rw [regularMonomialIdeal, regularMonomialIdeal, Ideal.span_mul_span']
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨g, ⟨β, hβ, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨β + Pi.single i 1, ?_, ?_⟩
    · simp only [Pi.add_apply, Nat.cast_add, mul_one, Finset.sum_add_distrib] at hβ ⊢
      have h1 : ∑ j, ((Pi.single i 1 : Fin (n + 1) → ℕ) j : ℝ) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      push_cast
      linarith
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp

end Chart
section Chart2

variable {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (z : Fin (n + 1) → R)

private theorem regularGeneralisation_coeff_mem (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hdim : ringKrullDim R = (n + 1 : ℕ)) (hx0 : z (Fin.last n) ≠ 0)
    (F G : MvPolynomial (Fin n) R)
    (h : regularGeneralisationTheta z F =
      algebraMap R _ (z (Fin.last n)) * regularGeneralisationTheta z G) (α : Fin n →₀ ℕ) :
    F.coeff α ∈ maximalIdeal R := by
  have := LargeCharacteristic.IsRegularLocalRing.isDomain R
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  set N := max F.totalDegree G.totalDegree with hNdef
  set x := z (Fin.last n) with hxdef
  have hinj : Function.Injective (algebraMap R (Localization.Away x)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hdeg : ∀ (P : MvPolynomial (Fin n) R), P.totalDegree ≤ N → ∀ β ∈ P.support,
      ∑ j, β j ≤ N := by
    intro P hP β hβ
    have hsum : (β.sum fun _ e => e) = ∑ j, β j := Finsupp.sum_fintype _ _ (fun _ => rfl)
    exact hsum ▸ (MvPolynomial.le_totalDegree hβ).trans hP
  have hF := regularGeneralisation_pow_mul_theta z F N (le_max_left _ _)
  have hG := regularGeneralisation_pow_mul_theta z G N (le_max_right _ _)
  set EF := ∑ α ∈ F.support, F.coeff α * ((∏ j, z j.castSucc ^ α j) * x ^ (N - ∑ j, α j))
    with hEFdef
  set EG := ∑ α ∈ G.support, G.coeff α * ((∏ j, z j.castSucc ^ α j) * x ^ (N - ∑ j, α j))
    with hEGdef
  have hE : EF = x * EG := by
    apply hinj
    rw [← hF, map_mul, ← hG, h]
    ring
  have hEG : EG ∈ maximalIdeal R ^ N := by
    refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ ?_
    have hle := hdeg G (le_max_right _ _) β hβ
    have h1 : (∏ j, z j.castSucc ^ β j) ∈ maximalIdeal R ^ (∑ j, β j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hzm _) _
    have h2 : x ^ (N - ∑ j, β j) ∈ maximalIdeal R ^ (N - ∑ j, β j) :=
      Ideal.pow_mem_pow (hzm _) _
    have h3 := Ideal.mul_mem_mul h1 h2
    rwa [← pow_add, Nat.add_sub_cancel' hle] at h3
  have hGT : regularMonomialIdeal z (fun _ => (1 : ℝ)) ((N + 1 : ℕ) : ℝ) ≤
      regularMonomialIdealGT z (fun _ => (1 : ℝ)) N := by
    unfold regularMonomialIdeal regularMonomialIdealGT
    refine Ideal.span_mono ?_
    rintro _ ⟨β, hβ, rfl⟩
    refine ⟨β, ?_, rfl⟩
    push_cast at hβ
    linarith
  have hEF : EF ∈ regularMonomialIdealGT z (fun _ => (1 : ℝ)) N := by
    have h1 : EF ∈ maximalIdeal R ^ (N + 1) := by
      rw [hE, pow_succ']
      exact Ideal.mul_mem_mul (hzm _) hEG
    exact hGT (regularGeneralisation_pow_le z hz (N + 1) h1)
  let ext : (Fin n →₀ ℕ) → (Fin (n + 1) → ℕ) := fun α => Fin.snoc (fun j => α j) (N - ∑ j, α j)
  have hext : Set.InjOn ext F.support := by
    intro α _ α' _ hαα'
    have h1 := congrArg Fin.init hαα'
    simp only [ext, Fin.init_snoc] at h1
    exact Finsupp.ext (congrFun h1)
  let c : (Fin (n + 1) → ℕ) → R := fun β => F.coeff (Finsupp.equivFunOnFinite.symm (Fin.init β))
  have hc : ∀ α, c (ext α) = F.coeff α := by
    intro α
    simp only [c, ext, Fin.init_snoc]
    congr 1
    ext j
    simp
  have hprod : ∀ α : Fin n →₀ ℕ, ∏ i, z i ^ ext α i =
      (∏ j, z j.castSucc ^ α j) * x ^ (N - ∑ j, α j) := by
    intro α
    rw [Fin.prod_univ_castSucc]
    simp [ext, Fin.snoc_castSucc, Fin.snoc_last, hxdef]
  have hsumEq : ∑ β ∈ F.support.image ext, c β * ∏ i, z i ^ β i = EF := by
    rw [Finset.sum_image hext]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc, hprod]
  have hweight : ∀ β ∈ F.support.image ext, ∑ i, (β i : ℝ) * (fun _ => (1 : ℝ)) i = N := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    have hle := hdeg F (le_max_left _ _) α hα
    simp only [mul_one]
    rw [Fin.sum_univ_castSucc]
    simp only [ext, Fin.snoc_castSucc, Fin.snoc_last]
    have h1 : ((∑ j, α j : ℕ) : ℝ) + ((N - ∑ j, α j : ℕ) : ℝ) = N := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
    push_cast at h1 ⊢
    linarith
  have hmem := regularMonomial_coeff_mem_maximalIdeal z hz hdim (fun _ => 1) (fun _ => one_pos)
    N (F.support.image ext) hweight c (hsumEq ▸ hEF)
  by_cases hα : α ∈ F.support
  · rw [← hc]
    exact hmem _ (Finset.mem_image_of_mem _ hα)
  · have h0 : F.coeff α = 0 := by
      by_contra h0
      exact hα (MvPolynomial.mem_support_iff.mpr h0)
    rw [h0]
    exact zero_mem _

private abbrev regularGeneralisationChart := (regularGeneralisationTheta z).range

private abbrev regularGeneralisationPi :
    MvPolynomial (Fin n) R →+* regularGeneralisationChart z ⧸
      Ideal.span {algebraMap R (regularGeneralisationChart z) (z (Fin.last n))} :=
  (Ideal.Quotient.mk _).comp (regularGeneralisationTheta z).rangeRestrict.toRingHom

private theorem regularGeneralisation_mem_span_x (i : Fin (n + 1)) :
    algebraMap R (regularGeneralisationChart z) (z i) ∈
      Ideal.span {algebraMap R (regularGeneralisationChart z) (z (Fin.last n))} := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Ideal.subset_span rfl
  · rw [Ideal.mem_span_singleton']
    refine ⟨(regularGeneralisationTheta z).rangeRestrict (MvPolynomial.X j), ?_⟩
    apply Subtype.ext
    change regularGeneralisationTheta z (MvPolynomial.X j) *
      algebraMap R (Localization.Away (z (Fin.last n))) (z (Fin.last n)) =
      algebraMap R _ (z j.castSucc)
    rw [regularGeneralisationTheta, MvPolynomial.aeval_X, regularGeneralisationU, mul_assoc,
      mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one]

private theorem regularGeneralisation_ker (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hdim : ringKrullDim R = (n + 1 : ℕ)) (hx0 : z (Fin.last n) ≠ 0) :
    RingHom.ker (regularGeneralisationPi z) = (maximalIdeal R).map MvPolynomial.C := by
  apply le_antisymm
  · intro F hF
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton'] at hF
    obtain ⟨g, hg⟩ := hF
    obtain ⟨G, rfl⟩ := (regularGeneralisationTheta z).rangeRestrict_surjective g
    rw [MvPolynomial.mem_map_C_iff]
    intro α
    apply regularGeneralisation_coeff_mem z hz hdim hx0 F G
    have h1 := congrArg Subtype.val hg
    change regularGeneralisationTheta z G *
      algebraMap R (Localization.Away (z (Fin.last n))) (z (Fin.last n)) =
      regularGeneralisationTheta z F at h1
    rw [← h1, mul_comm]
  · rw [Ideal.map_le_iff_le_comap, ← hz, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    have h1 : (regularGeneralisationTheta z).rangeRestrict.toRingHom (MvPolynomial.C (z i)) =
        algebraMap R (regularGeneralisationChart z) (z i) := by
      have h2 := (regularGeneralisationTheta z).rangeRestrict.commutes (z i)
      rw [MvPolynomial.algebraMap_eq] at h2
      exact h2
    rw [h1]
    exact regularGeneralisation_mem_span_x z i

private theorem regularGeneralisation_isRegularRing_quotient
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = (n + 1 : ℕ))
    (hx0 : z (Fin.last n) ≠ 0) :
    IsRegularRing (regularGeneralisationChart z ⧸
      Ideal.span {algebraMap R (regularGeneralisationChart z) (z (Fin.last n))}) := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have hsurj : Function.Surjective (regularGeneralisationPi z) :=
    Ideal.Quotient.mk_surjective.comp (regularGeneralisationTheta z).rangeRestrict_surjective
  let e1 := RingHom.quotientKerEquivOfSurjective hsurj
  let e2 := Ideal.quotEquivOfEq (regularGeneralisation_ker z hz hdim hx0)
  let e3 := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n)
    (maximalIdeal R)).toRingEquiv
  exact IsRegularRing.of_ringEquiv ((e3.trans e2.symm).trans e1)

end Chart2

section QuotientLocalisation

private theorem regularGeneralisation_isRegularLocalRing_quotient {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] (I : Ideal A) (hI : I ≤ P) [IsRegularRing (A ⧸ I)] :
    IsRegularLocalRing
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
  have hP' : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmemP : ∀ a : A, Ideal.Quotient.mk I a ∈ P.map (Ideal.Quotient.mk I) ↔ a ∈ P := by
    intro a
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI]
  let f : A ⧸ I →+* Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P)) :=
    Ideal.quotientMap _ (algebraMap A _) Ideal.le_comap_map
  let _ : Algebra (A ⧸ I) (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) :=
    f.toAlgebra
  have hf : ∀ a : A, algebraMap (A ⧸ I) (Localization.AtPrime P ⧸
      I.map (algebraMap A (Localization.AtPrime P))) (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk _ (algebraMap A _ a) := fun a => Ideal.quotientMap_mk
  have hloc : IsLocalization (P.map (Ideal.Quotient.mk I)).primeCompl
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
      have ha : a ∈ P.primeCompl := fun h => hs ((hmemP a).mpr h)
      rw [hf]
      exact (IsLocalization.map_units (Localization.AtPrime P) ⟨a, ha⟩).map _
    · intro t
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
      obtain ⟨⟨a, s⟩, hb⟩ := IsLocalization.surj P.primeCompl b
      refine ⟨⟨Ideal.Quotient.mk I a, ⟨Ideal.Quotient.mk I s, fun h => s.2 ((hmemP s).mp h)⟩⟩, ?_⟩
      simp only [hf, ← map_mul, hb]
    · intro a' b' hab
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      rw [hf, hf, Ideal.Quotient.eq, ← map_sub,
        IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hab
      obtain ⟨⟨i, s⟩, his⟩ := hab
      rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at his
      obtain ⟨c, hc⟩ := his
      refine ⟨⟨Ideal.Quotient.mk I (c * s), fun h => ?_⟩, ?_⟩
      · exact (P.primeCompl.mul_mem c.2 s.2) ((hmemP _).mp h)
      · rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
        have h1 : (c : A) * ((a - b) * s) ∈ I := hc ▸ I.mul_mem_left _ i.2
        convert h1 using 1
        ring
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (P.map (Ideal.Quotient.mk I)).primeCompl
      (Localization.AtPrime (P.map (Ideal.Quotient.mk I)))
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P)))).toRingEquiv

end QuotientLocalisation
section Step

variable {Q K : Type*} [CommRing Q] [Field K] [Algebra Q K] (V : Subalgebra Q K)

private def regularGeneralisationImage {R : Type*} [CommRing R] (φ : R →+* K)
    (hQ : ∀ q, algebraMap Q K q ∈ φ.range) : Submodule Q V where
  carrier := {v | (v : K) ∈ φ.range}
  add_mem' {a b} ha hb := by
    change ((a + b : V) : K) ∈ φ.range
    rw [Subalgebra.coe_add]
    exact add_mem ha hb
  zero_mem' := by
    change ((0 : V) : K) ∈ φ.range
    rw [ZeroMemClass.coe_zero]
    exact zero_mem _
  smul_mem' q v hv := by
    change ((q • v : V) : K) ∈ φ.range
    rw [Subalgebra.coe_smul, Algebra.smul_def]
    exact mul_mem (hQ q) hv

private theorem regularGeneralisation_mem_image {R : Type*} [CommRing R] (φ : R →+* K)
    (hQ : ∀ q, algebraMap Q K q ∈ φ.range) (v : V) :
    v ∈ regularGeneralisationImage V φ hQ ↔ (v : K) ∈ φ.range := Iff.rfl

end Step

private theorem regularGeneralisation_exists_dvd {M : Type*} [CommMonoid M]
    (htot : ∀ a b : M, a ∣ b ∨ b ∣ a) : ∀ (k : ℕ) (v : Fin (k + 1) → M), ∃ i, ∀ j, v i ∣ v j := by
  intro k
  induction k with
  | zero =>
    intro v
    refine ⟨0, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    exact dvd_rfl
  | succ k ih =>
    intro v
    obtain ⟨i, hi⟩ := ih (Fin.init v)
    rcases htot (v i.castSucc) (v (Fin.last (k + 1))) with h | h
    · refine ⟨i.castSucc, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact h
      · exact hi j
    · refine ⟨Fin.last (k + 1), fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact dvd_rfl
      · exact h.trans (hi j)

private theorem regularGeneralisation_frac_trans {K A B C : Type*} [Field K] [CommRing A]
    [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) (φA : A →+* K) (φB : B →+* K)
    (hφ : ∀ a, φB (f a) = φA a) (hf : ∀ b, ∃ a s, φA s ≠ 0 ∧ b * f s = f a)
    (hg : ∀ c, ∃ b s, φB s ≠ 0 ∧ c * g s = g b) :
    ∀ c, ∃ a s, φA s ≠ 0 ∧ c * (g.comp f) s = (g.comp f) a := by
  intro c
  obtain ⟨b, s, hs0, hc⟩ := hg c
  obtain ⟨α, σ, hσ0, hα⟩ := hf s
  obtain ⟨β, τ, hτ0, hβ⟩ := hf b
  refine ⟨β * σ, α * τ, ?_, ?_⟩
  · rw [map_mul, ← hφ α, ← hα, map_mul, hφ σ]
    exact mul_ne_zero (mul_ne_zero hs0 hσ0) hτ0
  · simp only [RingHom.comp_apply]
    calc c * g (f (α * τ)) = (c * g s) * g (f σ) * g (f τ) := by
          rw [map_mul f, ← hα]; simp only [map_mul]; ring
      _ = g (b * f τ) * g (f σ) := by rw [hc, map_mul]; ring
      _ = g (f (β * σ)) := by rw [hβ, map_mul f, map_mul]

private theorem regularGeneralisation_of_isLocalization {R T : Type*} [CommRing R] [CommRing T]
    [IsRegularLocalRing T] (p : Ideal R) [p.IsPrime] (f : R →+* T)
    (hinj : Function.Injective f) (hunit : ∀ r ∉ p, IsUnit (f r))
    (hsurj : ∀ t, ∃ a, ∃ s ∉ p, t * f s = f a) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let _ : Algebra R T := f.toAlgebra
  have : IsLocalization p.primeCompl T := by
    refine ⟨fun s => hunit s s.2, fun t => ?_, fun {a b} h => ⟨1, by rw [hinj h]⟩⟩
    obtain ⟨a, s, hs, h⟩ := hsurj t
    exact ⟨(a, ⟨s, hs⟩), h⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl T (Localization.AtPrime p)).toRingEquiv
section Main

attribute [local instance] RingHom.ker_isPrime

variable {Q K : Type*} [CommRing Q] [Field K] [Algebra Q K] (V : Subalgebra Q K)

private theorem regularGeneralisation_main [IsNoetherianRing Q] [Module.Finite Q V]
    [IsLocalRing V] (htot : ∀ a b : V, a ∣ b ∨ b ∣ a) :
    ∀ (M : Submodule Q V) (R : Type u) [CommRing R] [IsRegularLocalRing R] (φ : R →+* K)
      (hV : ∀ r, φ r ∈ V) (hQ : ∀ q, algebraMap Q K q ∈ φ.range),
      (∀ r ∈ maximalIdeal R, (⟨φ r, hV r⟩ : V) ∈ maximalIdeal V) →
      (∃ r ∈ maximalIdeal R, φ r ≠ 0) → regularGeneralisationImage V φ hQ = M →
      IsRegularLocalRing (Localization.AtPrime (RingHom.ker φ)) := by
  intro M
  induction M using WellFoundedGT.induction with
  | _ M ih =>
  intro R _ _ φ hV hQ hm hne hM
  have hdomR := LargeCharacteristic.IsRegularLocalRing.isDomain R
  obtain ⟨e, z, hdimz, hz⟩ := LargeCharacteristic.IsRegularLocalRing.exists_span_eq_maximalIdeal R
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hsome : ∃ i, φ (z i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hr0⟩ := hne
    rw [← hz] at hr
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hr
    apply hr0
    simp [map_sum, smul_eq_mul, hcon]
  obtain ⟨i0, hi0'⟩ := hsome
  cases e with
  | zero => exact i0.elim0
  | succ n =>
  obtain ⟨i, hi⟩ := regularGeneralisation_exists_dvd htot n (fun j => (⟨φ (z j), hV _⟩ : V))
  have hi0 : φ (z i) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := hi i0
    apply hi0'
    have h1 := congrArg Subtype.val hw
    simp only [Subalgebra.coe_mul] at h1
    rw [h1, h0, zero_mul]
  set z' : Fin (n + 1) → R := z ∘ Equiv.swap i (Fin.last n) with hz'def
  have hz' : Ideal.span (Set.range z') = maximalIdeal R := by
    rw [hz'def, (Equiv.swap i (Fin.last n)).surjective.range_comp, hz]
  have hz'm : ∀ j, z' j ∈ maximalIdeal R := fun j => hzm _
  have hlast : z' (Fin.last n) = z i := by simp [hz'def, Equiv.swap_apply_right]
  have hdvd : ∀ j, ∃ w : V, φ (z' j) = φ (z' (Fin.last n)) * w := by
    intro j
    obtain ⟨w, hw⟩ := hi (Equiv.swap i (Fin.last n) j)
    refine ⟨w, ?_⟩
    rw [hlast]
    exact congrArg Subtype.val hw
  have hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := hdimz
  have hx0φ : φ (z' (Fin.last n)) ≠ 0 := hlast ▸ hi0
  have hx0 : z' (Fin.last n) ≠ 0 := fun h => hx0φ (by rw [h, map_zero])
  by_cases hbase : ∀ j : Fin n, ∃ r : R, φ (z' j.castSucc) = φ (z' (Fin.last n)) * φ r
  · choose r hr using hbase
    let z'' : Fin (n + 1) → R :=
      Fin.snoc (fun j => z' j.castSucc - z' (Fin.last n) * r j) (z' (Fin.last n))
    have hz''last : z'' (Fin.last n) = z' (Fin.last n) := Fin.snoc_last _ _
    have hz''cs : ∀ j : Fin n, z'' j.castSucc = z' j.castSucc - z' (Fin.last n) * r j :=
      fun j => Fin.snoc_castSucc _ _ _
    have hz'' : Ideal.span (Set.range z'') = maximalIdeal R := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [hz''last]; exact hz'm _
        · rw [hz''cs]; exact sub_mem (hz'm _) (Ideal.mul_mem_right _ _ (hz'm _))
      · rw [← hz', Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [← hz''last]; exact Ideal.subset_span ⟨_, rfl⟩
        · have h1 : z' j.castSucc = z'' j.castSucc + z'' (Fin.last n) * r j := by
            rw [hz''cs, hz''last]; ring
          rw [h1]
          exact add_mem (Ideal.subset_span ⟨_, rfl⟩)
            (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩))
    refine regularGeneralisation_base z'' hz'' hdim (RingHom.ker φ) (fun j => ?_) ?_
    · rw [RingHom.mem_ker, hz''cs, map_sub, map_mul, hr, sub_self]
    · rw [hz''last, RingHom.mem_ker]; exact hx0φ
  push Not at hbase
  obtain ⟨jb, hjb⟩ := hbase
  set x := z' (Fin.last n) with hxdef
  have hdomL : IsDomain (Localization.Away x) := Localization.Away.isDomain hx0
  have hinjL : Function.Injective (algebraMap R (Localization.Away x)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hφx : IsUnit (φ x) := isUnit_iff_ne_zero.mpr hx0φ
  let ψL : Localization.Away x →+* K := IsLocalization.Away.lift x hφx
  have hψLalg : ∀ r, ψL (algebraMap R _ r) = φ r := IsLocalization.Away.lift_eq x hφx
  have hψLinv : ψL (IsLocalization.Away.invSelf x) = (φ x)⁻¹ := by
    have h1 := congrArg ψL (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
    rw [map_mul, hψLalg, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hψLu : ∀ j, ψL (regularGeneralisationU z' j) ∈ V := by
    intro j
    obtain ⟨w, hw⟩ := hdvd j.castSucc
    rw [regularGeneralisationU, map_mul, hψLalg, hψLinv, hw, mul_comm (φ x), mul_assoc,
      mul_inv_cancel₀ hx0φ, mul_one]
    exact w.2
  have hψLΘ : ∀ F, ψL (regularGeneralisationTheta z' F) ∈ V := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      have h1 : regularGeneralisationTheta z' (MvPolynomial.C a) = algebraMap R _ a := by
        rw [← MvPolynomial.algebraMap_eq]
        exact (regularGeneralisationTheta z').commutes a
      rw [h1, hψLalg]
      exact hV a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      have hX : regularGeneralisationTheta z' (MvPolynomial.X j) = regularGeneralisationU z' j :=
        MvPolynomial.aeval_X _ _
      rw [map_mul, map_mul, hX]
      exact mul_mem hp (hψLu j)
  let R' := regularGeneralisationChart z'
  let ψ : R' →+* K := ψL.comp R'.val.toRingHom
  have hψV : ∀ a : R', ψ a ∈ V := by
    intro a
    obtain ⟨F, hF⟩ := a.2
    change ψL (a : Localization.Away x) ∈ V
    rw [← hF]
    exact hψLΘ F
  have hψalg : ∀ r, ψ (algebraMap R R' r) = φ r := fun r => hψLalg r
  let ψ' : R' →+* V := ψ.codRestrict V hψV
  let P : Ideal R' := (maximalIdeal V).comap ψ'
  have hPprime : P.IsPrime := Ideal.comap_isPrime _ _
  have hxP : algebraMap R R' x ∈ P := by
    change ψ' (algebraMap R R' x) ∈ maximalIdeal V
    have h1 : ψ' (algebraMap R R' x) = ⟨φ x, hV x⟩ := Subtype.ext (hψalg x)
    rw [h1]
    exact hm x (hz'm _)
  have hψunitV : ∀ s : P.primeCompl, IsUnit (ψ' s) := by
    intro s
    by_contra h
    exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  have hψunit : ∀ s : P.primeCompl, IsUnit (ψ s) := fun s => (hψunitV s).map V.val
  have hψ0 : ∀ s : P.primeCompl, ψ s ≠ 0 := fun s => (hψunit s).ne_zero
  let R₁ := Localization.AtPrime P
  let φ₁ : R₁ →+* K := IsLocalization.lift (M := P.primeCompl) (S := R₁) hψunit
  have hφ₁ : ∀ a : R', φ₁ (algebraMap R' R₁ a) = ψ a := IsLocalization.lift_eq hψunit
  have hφ₁mk : ∀ (a : R') (s : P.primeCompl), φ₁ (IsLocalization.mk' R₁ a s) * ψ s = ψ a := by
    intro a s
    rw [← hφ₁, ← hφ₁, ← map_mul, IsLocalization.mk'_spec]
  have hinvV : ∀ s : P.primeCompl, (ψ s)⁻¹ ∈ V := by
    intro s
    obtain ⟨w, hw⟩ := (hψunitV s).exists_right_inv
    have h1 : ψ s * (w : K) = 1 := congrArg Subtype.val hw
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact w.2
  have hφ₁eq : ∀ (a : R') (s : P.primeCompl),
      φ₁ (IsLocalization.mk' R₁ a s) = ψ a * (ψ s)⁻¹ := by
    intro a s
    rw [← hφ₁mk a s, mul_assoc, mul_inv_cancel₀ (hψ0 s), mul_one]
  have hV₁ : ∀ b : R₁, φ₁ b ∈ V := by
    intro b
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    rw [hφ₁eq]
    exact mul_mem (hψV a) (hinvV s)
  have hcomp : ∀ r, φ₁ (algebraMap R' R₁ (algebraMap R R' r)) = φ r := fun r => by
    rw [hφ₁, hψalg]
  have hQ₁ : ∀ q, algebraMap Q K q ∈ φ₁.range := by
    intro q
    obtain ⟨r, hr⟩ := hQ q
    exact ⟨_, (hcomp r).trans hr⟩
  have hm₁ : ∀ b ∈ maximalIdeal R₁, (⟨φ₁ b, hV₁ b⟩ : V) ∈ maximalIdeal V := by
    intro b hb
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    have ha : a ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff R₁ P a s).mp hb
    have h1 : (⟨φ₁ (IsLocalization.mk' R₁ a s), hV₁ _⟩ : V) = ψ' a * ⟨(ψ s)⁻¹, hinvV s⟩ :=
      Subtype.ext (by
        change φ₁ (IsLocalization.mk' R₁ a s) = ψ a * (ψ s)⁻¹
        exact hφ₁eq a s)
    rw [h1]
    exact Ideal.mul_mem_right _ _ ha

  have hnoethR' : IsNoetherianRing R' :=
    isNoetherianRing_of_surjective _ _ (regularGeneralisationTheta z').rangeRestrict.toRingHom
      (regularGeneralisationTheta z').rangeRestrict_surjective
  have hregq := regularGeneralisation_isRegularRing_quotient z' hz' hdim hx0
  have hspanP : Ideal.span {algebraMap R R' x} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hxP
  have hq := regularGeneralisation_isRegularLocalRing_quotient P _ hspanP
  rw [Ideal.map_span, Set.image_singleton] at hq
  have hxR₁ : algebraMap R' R₁ (algebraMap R R' x) ∈ maximalIdeal R₁ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R₁ P _).mpr hxP
  have hinjR' : Function.Injective (algebraMap R' R₁) :=
    IsLocalization.injective R₁ (Ideal.primeCompl_le_nonZeroDivisors P)
  have hx'0 : algebraMap R' R₁ (algebraMap R R' x) ≠ 0 := by
    intro h
    apply hx0
    apply hinjL
    have h1 := congrArg Subtype.val (hinjR' (h.trans (map_zero _).symm))
    rw [map_zero]
    exact h1
  have hregR₁ : IsRegularLocalRing R₁ :=
    (regularLocalCriteria_of_quotient (O := R₁) _ hxR₁ (mem_nonZeroDivisors_of_ne_zero hx'0)
      (s := 0) Fin.elim0 (fun i => i.elim0) (fun _ _ i => i.elim0)).1
  have hne₁ : ∃ r ∈ maximalIdeal R₁, φ₁ r ≠ 0 := ⟨_, hxR₁, by rw [hcomp]; exact hx0φ⟩

  have hlt : M < regularGeneralisationImage V φ₁ hQ₁ := by
    rw [← hM]
    refine lt_of_le_of_ne (fun v hv => ?_) (fun heq => ?_)
    · obtain ⟨r, hr⟩ := hv
      exact ⟨_, (hcomp r).trans hr⟩
    · have hmem : (⟨ψL (regularGeneralisationU z' jb), hψLu jb⟩ : V) ∈
          regularGeneralisationImage V φ₁ hQ₁ := by
        refine ⟨algebraMap R' R₁ ((regularGeneralisationTheta z').rangeRestrict
          (MvPolynomial.X jb)), ?_⟩
        rw [hφ₁]
        change ψL (regularGeneralisationTheta z' (MvPolynomial.X jb)) = _
        rw [regularGeneralisationTheta, MvPolynomial.aeval_X]
      rw [← heq] at hmem
      obtain ⟨r, hr⟩ := hmem
      change φ r = ψL (regularGeneralisationU z' jb) at hr
      apply hjb r
      rw [hr, regularGeneralisationU, map_mul, hψLalg, hψLinv, mul_left_comm,
        mul_inv_cancel₀ hx0φ, mul_one]
  have hreg₁ := ih _ hlt R₁ φ₁ hV₁ hQ₁ hm₁ hne₁ rfl

  let T := Localization.AtPrime (RingHom.ker φ₁)
  let g0 : R →+* R' := algebraMap R R'
  let g1 : R' →+* R₁ := algebraMap R' R₁
  let g2 : R₁ →+* T := algebraMap R₁ T
  have hinj0 : Function.Injective g0 := fun a b h => hinjL (congrArg Subtype.val h)
  have hinj2 : Function.Injective g2 :=
    IsLocalization.injective (M := (RingHom.ker φ₁).primeCompl) T
      (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker φ₁))
  have hfr0 : ∀ b : R', ∃ a s, φ s ≠ 0 ∧ b * g0 s = g0 a := by
    intro b
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers x) (b : Localization.Away x)
    obtain ⟨k, hk⟩ := s.2
    refine ⟨a, s, ?_, Subtype.ext h⟩
    rw [← hk, map_pow]
    exact pow_ne_zero _ hx0φ
  have hfr1 : ∀ c : R₁, ∃ b s, ψ s ≠ 0 ∧ c * g1 s = g1 b := by
    intro c
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj P.primeCompl c
    exact ⟨b, s, hψ0 s, h⟩
  have hfr2 : ∀ t : T, ∃ b s, φ₁ s ≠ 0 ∧ t * g2 s = g2 b := by
    intro t
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj (RingHom.ker φ₁).primeCompl t
    exact ⟨b, s, fun h0 => s.2 (RingHom.mem_ker.mpr h0), h⟩
  have hfr01 := regularGeneralisation_frac_trans g0 g1 φ ψ hψalg hfr0 hfr1
  have hfr := regularGeneralisation_frac_trans (g1.comp g0) g2 φ φ₁ (fun r => hcomp r) hfr01 hfr2
  refine regularGeneralisation_of_isLocalization (RingHom.ker φ) (g2.comp (g1.comp g0))
    (hinj2.comp (hinjR'.comp hinj0)) (fun r hr => ?_) (fun t => ?_)
  · have hr' : g1 (g0 r) ∈ (RingHom.ker φ₁).primeCompl := fun h =>
      hr (RingHom.mem_ker.mpr ((hcomp r).symm.trans (RingHom.mem_ker.mp h)))
    exact IsLocalization.map_units T (⟨g1 (g0 r), hr'⟩ : (RingHom.ker φ₁).primeCompl)
  · obtain ⟨a, s, hs, h⟩ := hfr t
    exact ⟨a, s, fun h0 => hs (RingHom.mem_ker.mp h0), h⟩

end Main
section Curve

attribute [local instance] RingHom.ker_isPrime

private theorem regularGeneralisation_congr {R : Type*} [CommRing R] (I J : Ideal R) [I.IsPrime]
    [J.IsPrime] (h : I = J) (hI : IsRegularLocalRing (Localization.AtPrime I)) :
    IsRegularLocalRing (Localization.AtPrime J) := by
  subst h
  exact hI

theorem regularGeneralisation_of_curve (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (y : Ideal R) [y.IsPrime] (hdim : ringKrullDim (R ⧸ y) = 1)
    (hfin : Module.Finite (R ⧸ y) (integralClosure (R ⧸ y) (FractionRing (R ⧸ y))))
    (hloc : IsLocalRing (integralClosure (R ⧸ y) (FractionRing (R ⧸ y)))) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  set Q := R ⧸ y
  set K := FractionRing Q
  set V := integralClosure Q K
  have hdomQ : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime y).mpr inferInstance
  have hlocQ : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk y)
    Ideal.Quotient.mk_surjective
  have hnoethV : IsNoetherianRing V :=
    isNoetherian_of_tower Q (isNoetherian_of_isNoetherianRing_of_finite Q V)
  have hintV : Algebra.IsIntegral Q V := Algebra.IsIntegral.of_finite Q V
  have hinjQK : Function.Injective (algebraMap Q K) := IsFractionRing.injective Q K
  have hinjQV : Function.Injective (algebraMap Q V) := by
    intro a b h
    exact hinjQK (congrArg Subtype.val h)

  have hkdQ : Ring.KrullDimLE 1 Q := Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
  have hdimQ : Ring.DimensionLEOne Q :=
    ⟨fun {p} hne hp => (Ring.krullDimLE_one_iff_of_isPrime_bot.mp hkdQ) p hne hp⟩
  have hdimV : Ring.DimensionLEOne V := Ring.DimensionLEOne.of_isIntegral Q V
  have hnfQ : ¬ IsField Q := by
    intro hf
    let _ := hf.toField
    have := ringKrullDim_eq_zero_of_field Q
    rw [hdim] at this
    exact one_ne_zero this
  have hnfV : ¬ IsField V := fun hf => hnfQ ((Algebra.IsIntegral.isField_iff_isField hinjQV).mpr hf)
  have hicV : IsIntegrallyClosed V := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hvalV : ValuationRing V := by
    have h := (IsDiscreteValuationRing.TFAE V hnfV).out 4 2
    refine h.mp ⟨hicV, ?_⟩
    refine ⟨maximalIdeal V, ⟨?_, inferInstance⟩, fun P ⟨hP, hPp⟩ => ?_⟩
    · intro h
      exact hnfV (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    · exact IsLocalRing.eq_maximalIdeal (hPp.isMaximal hP)
  have htot : ∀ a b : V, a ∣ b ∨ b ∣ a := fun a b => ValuationRing.dvd_total a b
  let φ : R →+* K := (algebraMap Q K).comp (Ideal.Quotient.mk y)
  have hker : RingHom.ker φ = y := by
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hinjQK,
      Ideal.Quotient.eq_zero_iff_mem]
  have hV : ∀ r, φ r ∈ V := fun r => (integralClosure Q K).algebraMap_mem _
  have hQ : ∀ q, algebraMap Q K q ∈ φ.range := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨r, rfl⟩
  obtain ⟨M', hM'max, hM'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := V)
    (maximalIdeal Q) (by
      intro a ha
      rw [RingHom.mem_ker, map_eq_zero_iff _ hinjQV] at ha
      rw [ha]
      exact zero_mem _)
  have hM'eq : M' = maximalIdeal V := IsLocalRing.eq_maximalIdeal hM'max
  have hm : ∀ r ∈ maximalIdeal R, (⟨φ r, hV r⟩ : V) ∈ maximalIdeal V := by
    intro r hr
    have hrQ : Ideal.Quotient.mk y r ∈ maximalIdeal Q := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨s, hs⟩ := hu.exists_right_inv
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [← map_mul, ← map_one (Ideal.Quotient.mk y), Ideal.Quotient.eq] at hs
      have h1 : r * s' - 1 ∈ maximalIdeal R := IsLocalRing.le_maximalIdeal
        (Ideal.IsPrime.ne_top inferInstance) hs
      have h2 : (1 : R) ∈ maximalIdeal R := by
        have := sub_mem (Ideal.mul_mem_right s' _ hr) h1
        rwa [sub_sub_cancel] at this
      exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal R).ne_top h2
    have h1 : algebraMap Q V (Ideal.Quotient.mk y r) ∈ M' := by
      change Ideal.Quotient.mk y r ∈ M'.under Q
      rwa [hM']
    rw [hM'eq] at h1
    exact h1
  have hne : ∃ r ∈ maximalIdeal R, φ r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnfQ
    have hym : maximalIdeal R ≤ y := by
      intro r hr
      rw [← hker, RingHom.mem_ker]
      exact hcon r hr
    have hymax : y.IsMaximal := by
      rw [le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hym]
      exact maximalIdeal.isMaximal R
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient y).mp hymax
  exact regularGeneralisation_congr _ _ hker
    (regularGeneralisation_main V htot _ R φ hV hQ hm hne rfl)

end Curve

section Fibre

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem regularGeneralisation_maximalIdeal_le_map (y : Ideal O) [y.IsPrime]
    (hG : IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) y.ResidueField))
    (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hy' : y' ∈ (y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes)
    (hc : y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y) :
    maximalIdeal (Localization.AtPrime y') ≤ y.map (algebraMap O (Localization.AtPrime y')) := by
  classical
  let S := Localization.AtPrime y'
  let I : Ideal S := y.map (algebraMap O S)
  have hIS : I = (y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).map
      (algebraMap (AdicCompletion (maximalIdeal O) O) S) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let ρ : AdicCompletion (maximalIdeal O) O →+* S ⧸ I :=
    (Ideal.Quotient.mk I).comp (algebraMap (AdicCompletion (maximalIdeal O) O) S)
  have hunit : ∀ t ∉ y', IsUnit (ρ t) := fun t ht =>
    (IsLocalization.map_units S (⟨t, ht⟩ : y'.primeCompl)).map (Ideal.Quotient.mk I)
  have hker : ∀ b, ρ b = 0 → ∃ t ∉ y',
      t * b ∈ y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hIS,
      IsLocalization.mem_map_algebraMap_iff y'.primeCompl] at hb
    obtain ⟨⟨i, s⟩, h⟩ := hb
    rw [← map_mul, IsLocalization.eq_iff_exists y'.primeCompl] at h
    obtain ⟨c, hc'⟩ := h
    refine ⟨c * s, y'.primeCompl.mul_mem c.2 s.2, ?_⟩
    have h1 : (c : AdicCompletion (maximalIdeal O) O) * i ∈
        y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := Ideal.mul_mem_left _ _ i.2
    rw [← hc'] at h1
    convert h1 using 1
    ring

  let κ := y.ResidueField
  have hred : IsReduced (TensorProduct O (AdicCompletion (maximalIdeal O) O) κ) := by
    refine isReduced_ofLocalizationMaximal _ (fun J _ => ?_)
    have := LargeCharacteristic.IsRegularLocalRing.isDomain (Localization.AtPrime J)
    infer_instance

  have hgl1 : y ≤ RingHom.ker (algebraMap O (S ⧸ I)) := by
    intro o ho
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I (algebraMap O S o) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ho
  have hgl2 : y.primeCompl ≤ (IsUnit.submonoid (S ⧸ I)).comap (algebraMap O (S ⧸ I)) := by
    intro o ho
    have ho' : algebraMap O (AdicCompletion (maximalIdeal O) O) o ∉ y' := by
      rw [← Ideal.mem_comap, hc]
      exact ho
    change IsUnit (Ideal.Quotient.mk I (algebraMap O S o))
    rw [IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) S]
    exact hunit _ ho'
  let g0 : κ →+* S ⧸ I := Ideal.ResidueField.lift y (algebraMap O (S ⧸ I)) hgl1 hgl2
  let g : κ →ₐ[O] S ⧸ I :=
    { g0 with commutes' := fun o => Ideal.ResidueField.lift_algebraMap y _ hgl1 hgl2 o }
  let f : AdicCompletion (maximalIdeal O) O →ₐ[O] S ⧸ I :=
    (Ideal.Quotient.mkₐ O I).comp (IsScalarTower.toAlgHom O (AdicCompletion (maximalIdeal O) O) S)
  let θ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hθ : ∀ b, θ (b ⊗ₜ[O] (1 : κ)) = ρ b := by
    intro b
    simp only [θ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hinc : ∀ c ∈ y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)),
      (c ⊗ₜ[O] (1 : κ) : TensorProduct O (AdicCompletion (maximalIdeal O) O) κ) = 0 := by
    intro c hcm
    have hle : y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤
        RingHom.ker (Algebra.TensorProduct.includeLeftRingHom (R := O)
          (A := AdicCompletion (maximalIdeal O) O) (B := κ)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, RingHom.mem_ker, Algebra.TensorProduct.includeLeftRingHom_apply,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
        Ideal.algebraMap_residueField_eq_zero.mpr ho, TensorProduct.tmul_zero]
    exact hle hcm

  have hredA : IsReduced (S ⧸ I) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective y'.primeCompl a'
    have hdec : Ideal.Quotient.mk I (IsLocalization.mk' S b s) * ρ s = ρ b := by
      simp only [ρ, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    obtain ⟨n, hn⟩ := ha
    rcases n with _ | n
    · rw [pow_zero] at hn
      rw [← mul_one (Ideal.Quotient.mk I _), hn, mul_zero]
    have hbn : ρ (b ^ (n + 1)) = 0 := by
      rw [map_pow, ← hdec, mul_pow, hn, zero_mul]
    obtain ⟨t, ht, htb⟩ := hker _ hbn
    have h1 : ((t * b) ⊗ₜ[O] (1 : κ) : TensorProduct O (AdicCompletion (maximalIdeal O) O) κ) ^
        (n + 1) = 0 := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow]
      have h2 : (t * b) ^ (n + 1) = t ^ n * (t * b ^ (n + 1)) := by ring
      rw [h2, ← mul_one (1 : κ), ← Algebra.TensorProduct.tmul_mul_tmul, hinc _ htb, mul_zero]
    have h3 := IsReduced.eq_zero _ ⟨_, h1⟩
    have h4 : ρ (t * b) = 0 := by rw [← hθ, h3, map_zero]
    rw [map_mul] at h4
    have h5 : ρ b = 0 := (hunit t ht).mul_right_eq_zero.mp h4
    rw [← hdec] at h5
    exact (hunit s s.2).mul_left_eq_zero.mp h5

  have hI_le : I ≤ maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro o ho
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) S]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff S y' _).mpr ?_
    rw [← Ideal.mem_comap, hc]
    exact ho
  have hprime : ∀ J : Ideal (S ⧸ I), J.IsPrime →
      (maximalIdeal S).map (Ideal.Quotient.mk I) ≤ J := by
    intro J hJ
    have hJs : (J.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
    have hIJ : I ≤ J.comap (Ideal.Quotient.mk I) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _
    set Q := (J.comap (Ideal.Quotient.mk I)).comap (algebraMap (AdicCompletion (maximalIdeal O) O) S)
      with hQdef
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    have hQ1 : y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ Q := by
      rw [hQdef, ← Ideal.map_le_iff_le_comap, ← hIS]
      exact hIJ
    have hQ2 : Q ≤ y' := by
      have h1 : J.comap (Ideal.Quotient.mk I) ≤ maximalIdeal S :=
        IsLocalRing.le_maximalIdeal hJs.ne_top
      have h2 := Ideal.comap_mono (f := algebraMap (AdicCompletion (maximalIdeal O) O) S) h1
      have h3 : (maximalIdeal S).comap (algebraMap (AdicCompletion (maximalIdeal O) O) S) = y' :=
        Localization.AtPrime.under_maximalIdeal (I := y')
      rwa [h3] at h2
    have hQ : Q = y' := le_antisymm hQ2 (hy'.2 ⟨hQp, hQ1⟩ hQ2)
    have hmax : maximalIdeal S ≤ J.comap (Ideal.Quotient.mk I) := by
      have h1 : maximalIdeal S = y'.map (algebraMap (AdicCompletion (maximalIdeal O) O) S) :=
        (Localization.AtPrime.map_eq_maximalIdeal (I := y')).symm
      rw [h1, congrArg (Ideal.map (algebraMap (AdicCompletion (maximalIdeal O) O) S)) hQ.symm, hQdef,
        IsLocalization.map_under y'.primeCompl S]
    rw [Ideal.map_le_iff_le_comap]
    exact hmax
  intro s hs
  have hnil : Ideal.Quotient.mk I s ∈ nilradical (S ⧸ I) := by
    rw [nilradical_eq_sInf, Submodule.mem_sInf]
    intro J hJ
    exact hprime J hJ (Ideal.mem_map_of_mem _ hs)
  rw [nilradical_eq_zero, Submodule.zero_eq_bot, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem] at hnil
  exact hnil

end Fibre
section Complete

theorem regularGeneralisation_isAdicComplete_of_finite (R M : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete (maximalIdeal R) M := by
  rw [← AdicCompletion.of_bijective_iff]
  refine ⟨AdicCompletion.of_injective _ _, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal R) M z
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r m =>
    obtain ⟨r₀, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R r
    refine ⟨r₀ • m, ?_⟩
    have h1 : AdicCompletion.of (maximalIdeal R) R r₀ =
        algebraMap R (AdicCompletion (maximalIdeal R) R) r₀ := by
      rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul, h1, algebraMap_smul]
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨x + w, by rw [map_add, map_add, hx, hw]⟩

theorem regularGeneralisation_isLocalRing_of_finite (V E : Type*) [CommRing V] [IsLocalRing V]
    [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V] [CommRing E] [IsDomain E]
    [Algebra V E] [Module.Finite V E] : IsLocalRing E := by
  classical
  have hbij := finiteAlgebra_bijective_pi_localization (V := V) (E := E)
  refine IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨M, hM⟩ := Ideal.exists_maximal E
  refine ⟨M, hM, fun M' hM' => ?_⟩
  by_contra hne
  let n1 : MaximalSpectrum E := ⟨M', hM'⟩
  let n2 : MaximalSpectrum E := ⟨M, hM⟩
  have hn : n1 ≠ n2 := fun h => hne (congrArg MaximalSpectrum.asIdeal h)
  obtain ⟨a, ha⟩ := hbij.2 (Pi.single n1 1)
  obtain ⟨b, hb⟩ := hbij.2 (Pi.single n2 1)
  have hab : a * b = 0 := by
    apply hbij.1
    rw [map_mul, ha, hb, map_zero]
    funext n
    by_cases h1 : n = n1
    · subst h1
      simp [hn]
    · simp [h1]
  rcases mul_eq_zero.mp hab with h | h
  · have h1 := congr_fun ha n1
    rw [h, map_zero] at h1
    simp at h1
  · have h1 := congr_fun hb n2
    rw [h, map_zero] at h1
    simp at h1

end Complete

section Normalisation

theorem regularGeneralisation_normalisation (p : ℕ) [Fact p.Prime] (D : Type u) [CommRing D]
    [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
    [CharP (ResidueField D) p] (hp : (p : D) ≠ 0) (hdim : ringKrullDim D = 1) :
    Module.Finite D (integralClosure D (FractionRing D)) ∧
      IsLocalRing (integralClosure D (FractionRing D)) := by
  obtain ⟨C, _, n, ψ, hC, hinj, hfin, hdimC⟩ := cohenStructure_exists_finite_of_isDomain p D hp
  have hn : n = 0 := by
    rw [hdim] at hdimC
    have h2 : 1 = n + 1 := by exact_mod_cast hdimC
    omega
  subst hn
  have := hC.isDomain
  have := hC.isLocalRing
  have hdvr := hC.isDiscreteValuationRing
  have hC0surj : Function.Surjective (MvPowerSeries.C (σ := Fin 0) (R := C)) := by
    intro f
    refine ⟨MvPowerSeries.constantCoeff f, ?_⟩
    ext m
    have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp
  have hC0inj : Function.Injective (MvPowerSeries.C (σ := Fin 0) (R := C)) := by
    intro a b h
    have := congrArg MvPowerSeries.constantCoeff h
    simpa using this
  let j : C →+* D := ψ.comp (MvPowerSeries.C (σ := Fin 0) (R := C))
  have hjfin : j.Finite := hfin.comp (RingHom.Finite.of_surjective _ hC0surj)
  have hjinj : Function.Injective j := hinj.comp hC0inj
  let _ : Algebra C D := j.toAlgebra
  have hCD : Module.Finite C D := hjfin

  have hchar : CharZero D := by
    rcases CharP.char_is_prime_or_zero D (ringChar D) with hl | hl
    · exfalso
      have hl0 : ((ringChar D : ℕ) : D) = 0 := CharP.cast_eq_zero D _
      have hlr : ((ringChar D : ℕ) : ResidueField D) = 0 := by
        rw [← map_natCast (residue D), hl0, map_zero]
      have hdvd : p ∣ ringChar D := (CharP.cast_eq_zero_iff (ResidueField D) p _).mp hlr
      have hpl : p = ringChar D := (Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp hdvd
      exact hp (hpl ▸ hl0)
    · exact (CharP.ringChar_zero_iff_CharZero D).mp hl

  let L := FractionRing D
  let K := FractionRing C
  have htowerCDL : IsScalarTower C D L := inferInstance
  have hinjCL : Function.Injective (algebraMap C L) := by
    rw [IsScalarTower.algebraMap_eq C D L]
    exact (IsFractionRing.injective D L).comp hjinj
  have : FaithfulSMul C L := (faithfulSMul_iff_algebraMap_injective C L).mpr hinjCL
  let _ : Algebra K L := FractionRing.liftAlgebra C L
  have : IsScalarTower C K L := FractionRing.isScalarTower_liftAlgebra C L
  have halg : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing C D K L
  have hfd : FiniteDimensional K L := by
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin (R := C) (M := D)
    let S : Set L := Set.range (fun i => algebraMap D L (f i))
    have hSint : ∀ x ∈ S, IsIntegral K x := by
      rintro _ ⟨i, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := C) (f i)).map
        (IsScalarTower.toAlgHom C D L)).tower_top
    have hfdS := IntermediateField.finiteDimensional_adjoin hSint
    have hD : ∀ d : D, algebraMap D L d ∈ IntermediateField.adjoin K S := by
      intro d
      have hd : d ∈ Submodule.span C (Set.range f) := by rw [hf]; exact Submodule.mem_top
      induction hd using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact IntermediateField.subset_adjoin K S ⟨i, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
      | smul c x _ hx =>
        rw [Algebra.smul_def, map_mul]
        refine mul_mem ?_ hx
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply C K L]
        exact IntermediateField.algebraMap_mem _ _
    have htop : IntermediateField.adjoin K S = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
      exact div_mem (hD a) (hD b)
    rw [htop] at hfdS
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective D L)
  have : CharZero K := (algebraMap K L).charZero
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsNoetherianRing C := inferInstance
  have hBn : IsNoetherian C (integralClosure C L) :=
    IsIntegralClosure.isNoetherian C K L (integralClosure C L)

  let V := integralClosure D L
  have hVle : ∀ v : V, IsIntegral C (v : L) := fun v => isIntegral_trans (R := C) _ v.2
  let ι : V →ₗ[C] integralClosure C L :=
    { toFun := fun v => ⟨v, hVle v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        apply Subtype.ext
        change ((c • v : V) : L) = c • (v : L)
        rfl }
  have hVn : IsNoetherian C V := isNoetherian_of_injective ι (fun a b h =>
    Subtype.ext (congrArg (fun w : integralClosure C L => (w : L)) h))
  have hVC : Module.Finite C V := inferInstance
  have hVD : Module.Finite D V := Module.Finite.of_restrictScalars_finite C D V
  refine ⟨hVD, ?_⟩
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    rw [IsLocalRing.mem_maximalIdeal, hC.mem_nonunits_iff]
  have : IsAdicComplete (maximalIdeal C) C := by
    rw [hmax]
    exact hC.isAdicComplete
  exact regularGeneralisation_isLocalRing_of_finite C V

end Normalisation
section OneStep

theorem regularGeneralisation_of_completion {O : Type u} [CommRing O] [IsRegularLocalRing O]
    (p : ℕ) [Fact p.Prime] (hpO : (p : O) ∈ maximalIdeal O) (y : Ideal O) [y.IsPrime]
    (hpy : (p : O) ∉ y) (hdim : ringKrullDim (O ⧸ y) = 1)
    (hG : IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) y.ResidueField)) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have hnO : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) :=
    Excellent.completionFacts_isNoetherianRing O
  have hregO : IsRegularLocalRing (AdicCompletion (maximalIdeal O) O) :=
    (Excellent.completionFacts_isRegularLocalRing_iff O).mpr inferInstance
  have hflat : Module.Flat O (AdicCompletion (maximalIdeal O) O) := inferInstance
  have hcm : (y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).comap
      (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y := flatLocal_comap_map_eq y
  obtain ⟨y', hy'min, hy'c⟩ := Ideal.exists_minimalPrimes_comap_eq
    (algebraMap O (AdicCompletion (maximalIdeal O) O)) y
    (by rw [hcm]; exact ⟨⟨inferInstance, le_rfl⟩, fun q hq _ => hq.2⟩)
  have hy'p : y'.IsPrime := hy'min.1.1

  have hfib := regularGeneralisation_maximalIdeal_le_map y hG y' hy'min hy'c

  have hyne : y' ≠ maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    intro h
    have h1 : y = maximalIdeal O := by
      rw [← hy'c, h]
      exact IsLocalRing.maximalIdeal_comap _
    have : IsField (O ⧸ y) := by
      rw [h1]
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal O)
    let _ := this.toField
    have h0 := ringKrullDim_eq_zero_of_field (O ⧸ y)
    rw [hdim] at h0
    exact one_ne_zero h0
  have hdomD : IsDomain (AdicCompletion (maximalIdeal O) O ⧸ y') :=
    (Ideal.Quotient.isDomain_iff_prime y').mpr hy'p
  have hlocD : IsLocalRing (AdicCompletion (maximalIdeal O) O ⧸ y') :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y') Ideal.Quotient.mk_surjective
  have hmaxD : (maximalIdeal (AdicCompletion (maximalIdeal O) O)).map (Ideal.Quotient.mk y') =
      maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y') :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hcompD : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y'))
      (AdicCompletion (maximalIdeal O) O ⧸ y') := by
    have h1 := regularGeneralisation_isAdicComplete_of_finite (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸ y')
    rw [← IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (maximalIdeal O) O ⧸ y')] at h1
    rw [← hmaxD]
    exact h1
  have hpD : ((p : ℕ) : AdicCompletion (maximalIdeal O) O ⧸ y') ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk y'), ← map_natCast (algebraMap O _), Ne,
      Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hy'c]
    exact hpy
  have hcharD : CharP (ResidueField (AdicCompletion (maximalIdeal O) O ⧸ y')) p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out)).mpr ?_
    rw [← map_natCast (residue _), residue_eq_zero_iff, ← hmaxD, ← map_natCast (Ideal.Quotient.mk y')]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← map_natCast (algebraMap O (AdicCompletion (maximalIdeal O) O))]
    exact map_nonunit _ _ hpO

  have hdimD : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y') = 1 := by
    apply le_antisymm
    · have hlocQ : IsLocalRing (O ⧸ y) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk y) Ideal.Quotient.mk_surjective
      obtain ⟨e, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y)
        Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y))
        (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
      have hker : (RingHom.ker (Ideal.Quotient.mk y)).map
          (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y' := by
        rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap, hy'c]
      calc ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y')
          ≤ ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ (RingHom.ker (Ideal.Quotient.mk y)).map
              (algebraMap O (AdicCompletion (maximalIdeal O) O))) :=
            ringKrullDim_le_of_surjective (Ideal.Quotient.factor hker)
              (Ideal.Quotient.factor_surjective hker)
        _ = ringKrullDim (AdicCompletion (maximalIdeal (O ⧸ y)) (O ⧸ y)) :=
            ringKrullDim_eq_of_ringEquiv e
        _ = ringKrullDim (O ⧸ y) := Excellent.completionFacts_ringKrullDim (O ⧸ y)
        _ = 1 := hdim
    · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      have hlt : (⊥ : Ideal (AdicCompletion (maximalIdeal O) O ⧸ y')) <
          maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y') := by
        refine lt_of_le_of_ne bot_le (fun h => ?_)
        have hf : IsField (AdicCompletion (maximalIdeal O) O ⧸ y') :=
          IsLocalRing.isField_iff_maximalIdeal_eq.mpr h.symm
        apply hyne
        exact IsLocalRing.eq_maximalIdeal
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient y').mpr hf)
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Ideal.height_bot, zero_add] at h1
      exact_mod_cast h1

  obtain ⟨hfinV, hlocV⟩ := regularGeneralisation_normalisation p
    (AdicCompletion (maximalIdeal O) O ⧸ y') hpD hdimD
  have hreg' : IsRegularLocalRing (Localization.AtPrime y') :=
    regularGeneralisation_of_curve (AdicCompletion (maximalIdeal O) O) y' hdimD hfinV hlocV

  let φ := Localization.localRingHom y y' (algebraMap O (AdicCompletion (maximalIdeal O) O))
    hy'c.symm
  have hφflat : φ.Flat :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr hflat) y' y hy'c.symm
  let _ : Algebra (Localization.AtPrime y) (Localization.AtPrime y') := φ.toAlgebra
  have : Module.Flat (Localization.AtPrime y) (Localization.AtPrime y') := hφflat
  have : IsLocalHom (algebraMap (Localization.AtPrime y) (Localization.AtPrime y')) :=
    Localization.isLocalHom_localRingHom y y' _ hy'c.symm
  have hφalg : ∀ o : O, φ (algebraMap O _ o) = algebraMap O (Localization.AtPrime y') o := by
    intro o
    rw [Localization.localRingHom_to_map,
      IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y')]
  have hm : (maximalIdeal (Localization.AtPrime y)).map
      (algebraMap (Localization.AtPrime y) (Localization.AtPrime y')) =
      maximalIdeal (Localization.AtPrime y') := by
    have h1 : (maximalIdeal (Localization.AtPrime y)).map
        (algebraMap (Localization.AtPrime y) (Localization.AtPrime y')) =
        y.map (algebraMap O (Localization.AtPrime y')) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
      congr 1
      ext o
      exact hφalg o
    rw [h1]
    refine le_antisymm ?_ hfib
    rw [Ideal.map_le_iff_le_comap]
    intro o ho
    rw [Ideal.mem_comap,
      IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y')]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y' _).mpr ?_
    rw [← Ideal.mem_comap, hy'c]
    exact ho
  exact (BlowUp.isRegularLocalRing_iff_of_flat_map_maximalIdeal hm).mpr hreg'

end OneStep
section Generalisation

private theorem regularGeneralisation_ringChar_eq_zero {B : Type*} [CommRing B] {p : ℕ}
    (hp : p.Prime) (q : Ideal B) [q.IsPrime] (hpq : (p : B) ∈ q) (z : Ideal B) [z.IsPrime]
    (hzq : z ≤ q) (hpz : (p : B) ∉ z) : ringChar z.ResidueField = 0 := by
  rcases CharP.char_is_prime_or_zero z.ResidueField (ringChar z.ResidueField) with hl | hl
  · exfalso
    have hlz : ((ringChar z.ResidueField : ℕ) : B) ∈ z := by
      rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast]
      exact ringChar.Nat.cast_ringChar
    by_cases hlp : ringChar z.ResidueField = p
    · exact hpz (hlp ▸ hlz)
    · have hcop : Nat.Coprime (ringChar z.ResidueField) p := (Nat.coprime_primes hl hp).mpr hlp
      have h1 := Nat.gcd_eq_gcd_ab (ringChar z.ResidueField) p
      rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
      have h2 : (1 : B) = ((ringChar z.ResidueField : ℕ) : B) *
          ((Nat.gcdA (ringChar z.ResidueField) p : ℤ) : B) +
          (p : B) * ((Nat.gcdB (ringChar z.ResidueField) p : ℤ) : B) := by
        have h3 := congrArg (Int.cast : ℤ → B) h1
        push_cast at h3
        exact h3
      have h3 : (1 : B) ∈ q := by
        rw [h2]
        exact add_mem (Ideal.mul_mem_right _ _ (hzq hlz)) (Ideal.mul_mem_right _ _ hpq)
      exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h3)
  · exact hl

theorem regularGeneralisation_of_le (B : Type u) [CommRing B] [IsNoetherianRing B]
    (hG : IsGRing B)
    (ha : ∀ (q : Ideal B) [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q) →
      ringChar q.ResidueField = 0 →
      ∃ g ∉ q, ∀ (z : Ideal B) [z.IsPrime], g ∉ z → IsRegularLocalRing (Localization.AtPrime z))
    (hb : ∀ (p : ℕ), p.Prime → ∀ (q : Ideal B) [q.IsPrime], (p : B) ∈ q →
      IsRegularLocalRing (Localization.AtPrime q) →
      ∃ g ∉ q, ∀ (z : Ideal B) [z.IsPrime], (p : B) ∈ z → g ∉ z →
        IsRegularLocalRing (Localization.AtPrime z))
    (q : Ideal B) [q.IsPrime] (hq : IsRegularLocalRing (Localization.AtPrime q))
    (y : Ideal B) [y.IsPrime] (hyq : y ≤ q) : IsRegularLocalRing (Localization.AtPrime y) := by
  by_cases h0 : ringChar q.ResidueField = 0
  · obtain ⟨g, hgq, hg⟩ := ha q hq h0
    exact hg y (fun h => hgq (hyq h))
  have hp : (ringChar q.ResidueField).Prime :=
    (CharP.char_is_prime_or_zero q.ResidueField _).resolve_right h0
  set p := ringChar q.ResidueField with hpdef
  have hpq : (p : B) ∈ q := by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hgq, hg⟩ := hb p hp q hpq hq
  suffices H : ∀ (y₀ : Ideal B) [y₀.IsPrime], y₀ ≤ q →
      IsRegularLocalRing (Localization.AtPrime y₀) from H y hyq
  intro y₀
  induction y₀ using WellFoundedGT.induction with
  | _ y₀ ih =>
  intro hy₀ hy₀q
  have _ : y₀.IsPrime := hy₀
  by_cases hpy : (p : B) ∈ y₀
  · exact hg y₀ hpy (fun h => hgq (hy₀q h))
  by_cases hyeq : y₀ = q
  · subst hyeq
    exact hq
  obtain ⟨a, haq, hay⟩ : ∃ a ∈ q, a ∉ y₀ := by
    by_contra hcon
    push Not at hcon
    exact hyeq (le_antisymm hy₀q hcon)
  obtain ⟨z, hzmin, hzq⟩ := Ideal.exists_minimalPrimes_le
    (show y₀ ⊔ Ideal.span {a} ≤ q from sup_le hy₀q ((Ideal.span_singleton_le_iff_mem _).mpr haq))
  have hzp : z.IsPrime := hzmin.1.1
  have hyz : y₀ ≤ z := le_sup_left.trans hzmin.1.2
  have haz : a ∈ z := hzmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  have hlt : y₀ < z := lt_of_le_of_ne hyz (fun h => hay (h ▸ haz))
  have hregz := ih z hlt hzq
  by_cases hpz : (p : B) ∉ z
  · have h0z := regularGeneralisation_ringChar_eq_zero hp q hpq z hzq hpz
    obtain ⟨g', hg'z, hg'⟩ := ha z hregz h0z
    exact hg' y₀ (fun h => hg'z (hyz h))
  push Not at hpz

  have hdisj : Disjoint (z.primeCompl : Set B) y₀ := by
    rw [Set.disjoint_left]
    intro b hb hby
    exact hb (hyz hby)
  have hyO : (y₀.map (algebraMap B (Localization.AtPrime z))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl _ y₀ hy₀ hdisj
  have hcomap : (y₀.map (algebraMap B (Localization.AtPrime z))).comap
      (algebraMap B (Localization.AtPrime z)) = y₀ :=
    IsLocalization.under_map_of_isPrime_disjoint z.primeCompl _ hy₀ hdisj
  have hpO : ((p : ℕ) : Localization.AtPrime z) ∈ maximalIdeal (Localization.AtPrime z) := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z))]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z _).mpr hpz
  have hpyO : ((p : ℕ) : Localization.AtPrime z) ∉ y₀.map (algebraMap B (Localization.AtPrime z)) := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z)), ← Ideal.mem_comap, hcomap]
    exact hpy
  have hnO : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl _ inferInstance
  have hdimO : ringKrullDim (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z)))
      = 1 := by
    have hdomA : IsDomain (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z))) :=
      (Ideal.Quotient.isDomain_iff_prime _).mpr hyO
    have hlocA : IsLocalRing (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z))) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hmaxA : (maximalIdeal (Localization.AtPrime z)).map
        (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z)))) =
        maximalIdeal (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z))) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have ha'm : Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z)))
        (algebraMap B (Localization.AtPrime z) a) ∈
        maximalIdeal (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z))) := by
      rw [← hmaxA]
      exact Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ z a).mpr haz)
    have ha'0 : Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z)))
        (algebraMap B (Localization.AtPrime z) a) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap]
      exact hay
    have hmin : maximalIdeal (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z)))
        ∈ (Ideal.span {(Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z)))
          (algebraMap B (Localization.AtPrime z) a))}).minimalPrimes := by
      refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr ha'm⟩, fun P hP _ => ?_⟩
      have hPp := hP.1
      have hP1 : (P.comap (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z))))).IsPrime :=
        Ideal.comap_isPrime _ _
      have hPBp : ((P.comap (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z))))).comap
          (algebraMap B (Localization.AtPrime z))).IsPrime := Ideal.comap_isPrime _ _
      have hyPB : y₀ ≤ (P.comap (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z))))).comap
          (algebraMap B (Localization.AtPrime z)) := by
        intro b hb
        rw [Ideal.mem_comap, Ideal.mem_comap,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)]
        exact zero_mem _
      have haPB : a ∈ (P.comap (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z))))).comap
          (algebraMap B (Localization.AtPrime z)) := hP.2 (Ideal.mem_span_singleton_self _)
      have hPBz : (P.comap (Ideal.Quotient.mk (y₀.map (algebraMap B (Localization.AtPrime z))))).comap
          (algebraMap B (Localization.AtPrime z)) ≤ z := by
        have h1 := Ideal.comap_mono (f := algebraMap B (Localization.AtPrime z))
          (IsLocalRing.le_maximalIdeal hP1.ne_top)
        have h2 : (maximalIdeal (Localization.AtPrime z)).comap (algebraMap B (Localization.AtPrime z))
            = z := Localization.AtPrime.under_maximalIdeal (I := z)
        rwa [h2] at h1
      have hzPB := hzmin.2 ⟨hPBp, sup_le hyPB ((Ideal.span_singleton_le_iff_mem _).mpr haPB)⟩ hPBz
      rw [← hmaxA, Ideal.map_le_iff_le_comap]
      have h3 : maximalIdeal (Localization.AtPrime z) = z.map (algebraMap B (Localization.AtPrime z)) :=
        (Localization.AtPrime.map_eq_maximalIdeal (I := z)).symm
      rw [h3, Ideal.map_le_iff_le_comap]
      exact hzPB
    apply le_antisymm
    · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
      exact_mod_cast h1
    · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      have hlt : (⊥ : Ideal (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z)))) <
          maximalIdeal (Localization.AtPrime z ⧸ y₀.map (algebraMap B (Localization.AtPrime z))) :=
        lt_of_le_of_ne bot_le (fun h => ha'0 (by rw [← Ideal.mem_bot, h]; exact ha'm))
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Ideal.height_bot, zero_add] at h1
      exact_mod_cast h1
  have hGO := hG z (y₀.map (algebraMap B (Localization.AtPrime z)))
    (y₀.map (algebraMap B (Localization.AtPrime z))).ResidueField
  have hregyO := regularGeneralisation_of_completion (O := Localization.AtPrime z) p hpO _ hpyO
    hdimO hGO
  have hloc := IsLocalization.isLocalization_atPrime_localization_atPrime z.primeCompl
    (y₀.map (algebraMap B (Localization.AtPrime z)))
  have h1 : IsRegularLocalRing (Localization.AtPrime ((y₀.map (algebraMap B
      (Localization.AtPrime z))).comap (algebraMap B (Localization.AtPrime z)))) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
      ((y₀.map (algebraMap B (Localization.AtPrime z))).comap
        (algebraMap B (Localization.AtPrime z))).primeCompl
      (Localization.AtPrime (y₀.map (algebraMap B (Localization.AtPrime z))))
      (Localization.AtPrime ((y₀.map (algebraMap B (Localization.AtPrime z))).comap
        (algebraMap B (Localization.AtPrime z))))).toRingEquiv
  exact regularGeneralisation_congr _ _ hcomap h1

end Generalisation

end LargeCharacteristic.Mixed

end
