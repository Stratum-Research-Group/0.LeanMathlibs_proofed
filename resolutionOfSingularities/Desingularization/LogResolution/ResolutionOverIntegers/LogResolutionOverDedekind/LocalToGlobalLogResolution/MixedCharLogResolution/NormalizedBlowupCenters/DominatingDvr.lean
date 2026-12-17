import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion
universe u
open IsLocalRing Submodule

theorem exists_pow_mul_eq_pow_succ_mul_add {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [CommRing B] [IsDomain B] (ι : A →+* B) (hι : Function.Injective ι)
    (hfr : ∀ b : B, ∃ c d : A, d ≠ 0 ∧ ι d * b = ι c) (a : A) (ha0 : a ≠ 0) (ha : a ∈ maximalIdeal A) :
    ∃ m : ℕ, ∀ b : B, ∃ (b' : B) (u : A), ι a ^ m * b = ι a ^ (m + 1) * b' + ι u := by
  have hart : IsArtinian A (A ⧸ Ideal.span {a}) := (isFiniteLength_iff_isNoetherian_isArtinian.1
    (isFiniteLength_quotient_span_singleton (R := A) (mem_nonZeroDivisors_of_ne_zero ha0))).2
  let J : ℕ → Ideal A := fun n => (Ideal.span {ι a ^ n}).comap ι
  have hJ : ∀ {n m}, n ≤ m → J m ≤ J n := fun h =>
    Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := A) (M := A ⧸ Ideal.span {a})
    ⟨fun n => OrderDual.toDual (Submodule.map (mkQ (Ideal.span {a})) (J n)), fun n k h => map_mono (hJ h)⟩
  have hm' : ∀ n, m ≤ n → ∀ u ∈ J n, ∃ u' ∈ J (n + 1), ∃ w, u = u' + w * a := by
    intro n hn u hu
    have e : (Submodule.map (mkQ (Ideal.span {a})) (J n)) = Submodule.map (mkQ (Ideal.span {a})) (J (n + 1)) :=
      (hm n hn).symm.trans (hm (n + 1) (by omega))
    obtain ⟨u', hu', e'⟩ := e.le (mem_map_of_mem hu)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq _).1 e'.symm)
    exact ⟨u', hu', w, by rw [hw]; ring⟩
  have hιa : ι a ≠ 0 := fun e => ha0 (hι (by simpa using e))
  refine ⟨m, fun b => ?_⟩
  have step : ∀ n, m ≤ n → (∃ (b' : B) (u : A), ι a ^ (n + 1) * b = ι a ^ (n + 1 + 1) * b' + ι u) →
      ∃ (b' : B) (u : A), ι a ^ n * b = ι a ^ (n + 1) * b' + ι u := by
    rintro n hn ⟨b', u, e⟩
    obtain ⟨u', hu', w, rfl⟩ := hm' (n + 1) (by omega) u
      (Ideal.mem_span_singleton'.2 ⟨b - ι a * b', by linear_combination e⟩)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hu'
    refine ⟨b' + z, w, mul_left_cancel₀ hιa ?_⟩
    rw [map_add, map_mul, ← hz] at e
    linear_combination e
  obtain ⟨c, d, hd, e⟩ := hfr b
  have hrad : a ∈ (Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨h1, h2⟩
    have : P ≠ ⊥ := fun e => hd (by simpa [e] using h1)
    rw [eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance P this h2)]
    exact ha
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hn
  have all : ∀ k, (∃ (b' : B) (u : A), ι a ^ (m + k) * b = ι a ^ (m + k + 1) * b' + ι u) →
      ∃ (b' : B) (u : A), ι a ^ m * b = ι a ^ (m + 1) * b' + ι u := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (step (m + k) (by omega) h)
  refine all n ⟨0, a ^ m * w * c, ?_⟩
  rw [pow_add, ← map_pow ι a n, ← hw]
  simp only [map_mul, map_pow, ← e]
  ring

theorem isNoetherianRing_of_krullDimLE_one {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] (ι : A →+* B) (hι : Function.Injective ι)
    (hfr : ∀ b : B, ∃ c d : A, d ≠ 0 ∧ ι d * b = ι c) (x : A) (hx0 : x ≠ 0) (hx : x ∈ maximalIdeal A) :
    IsNoetherianRing B := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact fg_bot
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c, d, hd, e⟩ := hfr y
  have inj : ∀ a : A, a ≠ 0 → ι a ≠ 0 := fun a ha e => ha (hι (by simpa using e))
  have hc : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (inj d hd) hy0 (by simpa using e)
  have haI : ι (c * x) ∈ I := by rw [map_mul, ← e]; exact I.mul_mem_right _ (I.mul_mem_left _ hy)
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_pow_succ_mul_add ι hι hfr (c * x) (mul_ne_zero hc hx0) (Ideal.mul_mem_left _ _ hx)
  have ha0 := inj _ (mul_ne_zero hc hx0)
  set a := ι (c * x)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian ((Ideal.span {a ^ m} * I).comap ι)
  have h1 : ∀ t ∈ (Ideal.span {a ^ m} * I).comap ι, ∃ z ∈ I, a ^ m * z = ι t := fun t ht =>
    Ideal.mem_span_singleton_mul.1 ht
  choose! σ hσ using h1
  refine ⟨insert a (T.image σ), le_antisymm ?_ fun z hz => ?_⟩
  · rw [Ideal.span_le]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hz
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact haI
    · exact (hσ t (hT ▸ subset_span ht)).1
  · set N := Ideal.span ((insert a (T.image σ) : Finset B) : Set B)
    obtain ⟨b', u, e⟩ := hm z
    have hu : u ∈ (Ideal.span {a ^ m} * I).comap ι := Ideal.mem_span_singleton_mul.2
      ⟨z - a * b', sub_mem hz (I.mul_mem_right _ haI), by linear_combination e⟩
    have h2 : (Ideal.span {a ^ m} * I).comap ι ≤ (Ideal.span {a ^ m} * N).comap ι := by
      conv_lhs => rw [← hT]
      rw [span_le]
      intro t ht
      exact Ideal.mem_span_singleton_mul.2 ⟨σ t, Ideal.subset_span (by
        simp only [Finset.coe_insert, Finset.coe_image]; exact Or.inr ⟨t, ht, rfl⟩), (hσ t (hT ▸ subset_span ht)).2⟩
    obtain ⟨z', hz', e'⟩ := Ideal.mem_span_singleton_mul.1 (h2 hu)
    have : z = b' * a + z' := mul_left_cancel₀ (pow_ne_zero m ha0) (by linear_combination e - e')
    rw [this]
    exact add_mem (N.mul_mem_left _ (Ideal.subset_span (by simp))) hz'

open IsLocalRing Submodule

def GeneratesFractionField {K : Type u} [Field K] (S : Subring K) : Prop := ∀ z : K, ∃ c ∈ S, ∃ d ∈ S, d ≠ 0 ∧ d * z = c

theorem GeneratesFractionField.mono {K : Type u} [Field K] {S T : Subring K} (h : S ≤ T) (H : GeneratesFractionField S) : GeneratesFractionField T := fun z =>
  let ⟨c, hc, d, hd, e⟩ := H z
  ⟨c, h hc, d, h hd, e⟩

theorem exists_dvr_valuation_lt_one_of_not_isUnit {K : Type u} [Field K] (S : Subring K) [IsNoetherianRing S] (hS : GeneratesFractionField S) (x : S)
    (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ S ≤ V.toSubring ∧ V.valuation (x : K) < 1 := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {x}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hPp : P.IsPrime := hP.isPrime
  let A := LocalSubring.ofPrime S P
  have hSA : S ≤ A.toSubring := LocalSubring.le_ofPrime S P
  have hN : IsNoetherianRing A.toSubring := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hD : Ring.KrullDimLE 1 A.toSubring := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height P]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  obtain ⟨V, hAV, hl⟩ := A.exists_le_valuationSubring
  have hxm : algebraMap S A.toSubring x ∈ maximalIdeal A.toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).2 (hP.1.2 (Ideal.mem_span_singleton_self x))
  have hx0' : algebraMap S A.toSubring x ≠ 0 := fun e =>
    have e' := congrArg Subtype.val e
    hx0 (Subtype.ext e')
  have hV : IsNoetherianRing V := isNoetherianRing_of_krullDimLE_one (A := A.toSubring) (B := V) (Subring.inclusion hAV)
    (Subring.inclusion_injective hAV) (fun b => by
      obtain ⟨c, hc, d, hd, h0, e⟩ := hS.mono hSA b
      exact ⟨⟨c, hc⟩, ⟨d, hd⟩, fun e => h0 (congrArg Subtype.val e), Subtype.ext e⟩) _ hx0' hxm
  have hm : (Subring.inclusion hAV (algebraMap S A.toSubring x) : V) ∈ maximalIdeal V :=
    fun hu => hxm (hl.1 _ hu)
  have hnf : ¬ IsField V := by
    rw [isField_iff_maximalIdeal_eq]
    intro e
    rw [e] at hm
    have e' := congrArg Subtype.val (Ideal.mem_bot.1 hm)
    exact hx0 (Subtype.ext e')
  exact ⟨V, ((IsDiscreteValuationRing.TFAE V hnf).out 2 1).1 (inferInstance : ValuationRing V), hSA.trans hAV,
    (V.valuation_lt_one_iff _).1 hm⟩

theorem exists_dvr_valuation_lt_one_of_finset {K : Type u} [Field K] (R : Subring K) [IsNoetherianRing R] (hR : GeneratesFractionField R)
    (V₀ : ValuationSubring K) (h : R ≤ V₀.toSubring) (T : Finset K) (hT : ∀ t ∈ T, V₀.valuation t < 1)
    (t₀ : K) (ht₀ : t₀ ∈ T) (h0 : t₀ ≠ 0) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧ ∀ t ∈ T, V.valuation t < 1 := by
  classical
  obtain ⟨x, hx, hmax⟩ := T.exists_max_image V₀.valuation ⟨t₀, ht₀⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hmax t₀ ht₀)
  let S : Subalgebra R K := Algebra.adjoin R (insert x (T.image (· / x)) : Finset K)
  have hN : IsNoetherianRing S.toSubring := isNoetherianRing_of_fg (S := S) ⟨_, rfl⟩
  have hRS : R ≤ S.toSubring := fun r hr => S.algebraMap_mem ⟨r, hr⟩
  have hSV : ∀ z ∈ S, z ∈ V₀ := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hz
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · exact (V₀.valuation_le_one_iff _).1 (hT _ hx).le
      · rw [← V₀.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax t ht) zero_le
    | algebraMap r => exact h r.2
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  have hxS : x ∈ S.toSubring := Algebra.subset_adjoin (by simp)
  obtain ⟨V, h1, h2, h3⟩ := exists_dvr_valuation_lt_one_of_not_isUnit S.toSubring (hR.mono hRS) ⟨x, hxS⟩
    (fun e => hx0 (congrArg Subtype.val e)) (fun hu => by
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have e : x * y = 1 := congrArg Subtype.val hy
      have := congrArg V₀.valuation e
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_lt_of_le (hT x hx) ((V₀.valuation_le_one_iff _).2 (hSV _ y.2))).ne this)
  refine ⟨V, h1, hRS.trans h2, fun t ht => ?_⟩
  have : t / x ∈ V := h2 (Algebra.subset_adjoin (by
    simp only [Finset.coe_insert, Finset.coe_image]; exact Or.inr ⟨t, ht, rfl⟩))
  rw [← div_mul_cancel₀ t hx0, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 this) zero_le h3

theorem exists_dvr_dominating_not_mem {K : Type u} [Field K] (R : Subring K) [IsLocalRing R] [IsNoetherianRing R] [IsFractionRing R K]
    [IsIntegrallyClosed R] (f : K) (hf : f ∉ R) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧
      (∀ x : R, x ∈ maximalIdeal R → V.valuation (x : K) < 1) ∧ f ∉ V := by
  classical
  have hR : GeneratesFractionField R := fun z => by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have : (d : K) ≠ 0 := fun e => nonZeroDivisors.ne_zero hd (Subtype.ext e)
    exact ⟨c, c.2, d, d.2, this, mul_div_cancel₀ _ this⟩
  have hf0 : f ≠ 0 := fun e => hf (e ▸ R.zero_mem)
  have hI : IsIntegrallyClosedIn (LocalSubring.mk R).toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := R) K).1 inferInstance
  obtain ⟨V₀, ⟨h1, hl⟩, h2⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := LocalSubring.mk R) hf
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal R)
  obtain ⟨V, a1, a2, a3⟩ := exists_dvr_valuation_lt_one_of_finset R hR V₀ h1 (insert f⁻¹ (T.image Subtype.val)) (fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨t, ht, rfl⟩
    · exact V₀.inv_mem_nonunits_iff.2 (Or.inr h2)
    · have : t ∈ maximalIdeal R := hT ▸ subset_span ht
      exact (V₀.valuation_lt_one_iff (Subring.inclusion h1 t)).1 fun hu => this (hl.1 _ hu))
    f⁻¹ (by simp) (inv_ne_zero hf0)
  refine ⟨V, a1, a2, fun x hx => ?_, (V.inv_mem_nonunits_iff.1 (a3 _ (by simp))).resolve_left hf0⟩
  have : maximalIdeal R ≤ (maximalIdeal V).comap (Subring.inclusion a2) := by
    conv_lhs => rw [← hT]
    rw [span_le]
    intro t ht
    exact (V.valuation_lt_one_iff (Subring.inclusion a2 t)).2
      (a3 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)))
  exact (V.valuation_lt_one_iff (Subring.inclusion a2 x)).1 (this hx)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion
