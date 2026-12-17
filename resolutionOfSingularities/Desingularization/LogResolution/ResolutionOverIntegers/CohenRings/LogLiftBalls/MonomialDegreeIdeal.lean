import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingLogCoordinateCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem prod_pow_extend {M : Type*} [CommMonoid M] {k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (g : Fin n → M) (a : Fin k → ℕ) :
    ∏ i, g i ^ (Function.extend e a 0 i) = ∏ q, g (e q) ^ a q := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)), Finset.prod_image]
  · refine Finset.prod_congr rfl fun q _ => ?_
    rw [he.extend_apply]
  · exact fun x _ y _ h => he h
  · intro i _ hi
    have : ¬ ∃ q, e q = i := fun ⟨q, hq⟩ => hi (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)
    rw [Function.extend_apply' _ _ _ this]
    simp

theorem extend_zero_injective {k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e) :
    Function.Injective (fun a : Fin k → ℕ => Function.extend e a (0 : Fin n → ℕ)) := by
  intro a b h
  have := congrArg (fun c : Fin n → ℕ => c ∘ e) h
  simpa [Function.extend_comp he] using this

theorem mk_mem_monomialDegreeIdeal_of_mem_vanishingLogCoordinateIdeal (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : IsLift V C j τ₀)
    (g : S) (hg : g ∈ vanishingLogCoordinateIdeal V C τ₀) :
    Ideal.Quotient.mk (Ideal.span {algebraMap S (Localization.AtPrime (centerIdeal V j)) (C.definingEquation p)})
        (algebraMap S (Localization.AtPrime (centerIdeal V j)) g) ∈
      monomialDegreeIdeal (fun q => Ideal.Quotient.mk (Ideal.span {algebraMap S (Localization.AtPrime (centerIdeal V j)) (C.definingEquation p)})
        (algebraMap S (Localization.AtPrime (centerIdeal V j)) (C.coord (enumVanishingLogCoordinates V C τ₀ q)))) Finset.univ 1 := by
  set L := Localization.AtPrime (centerIdeal V j)
  set mk := Ideal.Quotient.mk (Ideal.span {algebraMap S L (C.definingEquation p)})
  set x := fun q => mk (algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ q)))
  have hx : ∀ q, x q ∈ monomialDegreeIdeal x Finset.univ 1 := fun q => by
    rw [monomialDegreeIdeal_one]; exact Ideal.subset_span ⟨q, Finset.mem_coe.mpr (Finset.mem_univ q), rfl⟩
  suffices h : vanishingLogCoordinateIdeal V C τ₀ ≤ Ideal.comap (mk.comp (algebraMap S L)) (monomialDegreeIdeal x Finset.univ 1) from h hg
  rw [vanishingLogCoordinateIdeal, Ideal.span_le]
  intro g' hg'
  rw [Set.mem_insert_iff] at hg'
  rcases hg' with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨i0, hi0, hα⟩ := exists_mem_vanishingLogCoordinates_exponent_ne_zero V C j τ₀ hL
    obtain ⟨j0, rfl⟩ := exists_enumVanishingLogCoordinates_eq V C τ₀ hi0
    have e1 := definingEquation_eq_sub_coord_mul (p := p) C hα
    have e2 : (p : S) = C.definingEquation p + C.coord (enumVanishingLogCoordinates V C τ₀ j0) * (C.coord (enumVanishingLogCoordinates V C τ₀ j0) ^ (C.α (enumVanishingLogCoordinates V C τ₀ j0) - 1) *
        (∏ i ∈ Finset.univ.erase (enumVanishingLogCoordinates V C τ₀ j0), C.coord i ^ C.α i) * C.g) := by rw [e1]; ring
    rw [SetLike.mem_coe, Ideal.mem_comap, e2, RingHom.comp_apply, map_add, map_add, map_mul, map_mul]
    have h0 : mk (algebraMap S L (C.definingEquation p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h0, zero_add]
    exact Ideal.mul_mem_right _ _ (hx j0)
  · obtain ⟨q, rfl⟩ := exists_enumVanishingLogCoordinates_eq V C τ₀ hi
    exact hx q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem monomialExpansionModuloDivisor (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hR : LocalizationIsRegular p n S)
    (hI : CotangentLinearIndependentOfCoordsMem p n S) : MonomialExpansionModuloDivisor V n S := by
  classical
  intro C j τ₀ hL s hs
  set z := centerIdeal V j with hz
  set L := Localization.AtPrime z
  have hFF : C.definingEquation p ∈ z := by
    by_contra h
    exact hs (C.definingEquation p) ((mem_centerIdeal_iff V j _).not.mp h)
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have : IsRegularLocalRing L := isRegularLocalRing_localization hR C z
  obtain ⟨hf, hli⟩ := linearIndependent_toCotangent_definingEquation_coord V hI C j τ₀ hL hFF
  set F := algebraMap S L (C.definingEquation p) with hF
  set y : Fin (vanishingLogCoordinates V C τ₀).card → L := fun q => algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ q)) with hy
  set mk := Ideal.Quotient.mk (Ideal.span {F}) with hmk
  obtain ⟨T, c, hdec, hc⟩ := exists_monomial_expansion_mk_span_singleton F y hf hli (algebraMap S L s)
  choose c' hc' using fun a => Ideal.Quotient.mk_surjective (c a)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples z.primeCompl T c'
  choose! f0 hf0 using hb
  set P : (Fin (vanishingLogCoordinates V C τ₀).card → ℕ) → S := fun a => ∏ q, C.coord (enumVanishingLogCoordinates V C τ₀ q) ^ a q with hP
  have hmono : ∀ a, monomial (fun q => mk (y q)) a = mk (algebraMap S L (P a)) := by
    intro a
    simp [monomial, hP, map_prod, map_pow, hy]
  have hdiff : algebraMap S L s - ∑ a ∈ T, algebraMap S L (P a) * c' a ∈ Ideal.span {F} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hdec, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hc' a]
    exact congrArg (· * c a) (hmono a)
  obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton'.mp hdiff
  obtain ⟨⟨u0, d'⟩, hud⟩ := IsLocalization.mk'_surjective z.primeCompl (algebraMap S L (b : S) * u')
  have h1 : algebraMap S L ((b : S) * s - ∑ a ∈ T, P a * f0 a) = (algebraMap S L (b : S) * u') * F := by
    rw [mul_assoc, hu', map_sub, map_mul, map_sum, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, hf0 a ha, Algebra.smul_def]
    ring
  have hkey : algebraMap S L ((d' : S) * ((b : S) * s - ∑ a ∈ T, P a * f0 a)) =
      algebraMap S L (C.definingEquation p * u0) := by
    rw [map_mul, h1, ← hud, map_mul, ← IsLocalization.mk'_spec L u0 d']
    ring
  obtain ⟨d'', hd''⟩ := IsLocalization.exists_of_eq (M := z.primeCompl) hkey
  refine ⟨d'' * d' * b, T.image (fun a => Function.extend (enumVanishingLogCoordinates V C τ₀) a 0),
    fun a' => (d'' : S) * d' * f0 (a' ∘ enumVanishingLogCoordinates V C τ₀), d'' * u0, ?_, ?_, ?_, ?_⟩
  · rw [← mem_centerIdeal_iff]
    exact z.primeCompl.mul_mem (z.primeCompl.mul_mem d''.2 d'.2) b.2
  · rintro a' ha' i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ha'
    by_contra hns
    apply hi
    apply Function.extend_apply'
    rintro ⟨q, rfl⟩
    exact hns (enumVanishingLogCoordinates_mem V C τ₀ q)
  · rw [Finset.sum_image (fun a _ a2 _ h => extend_zero_injective _ (enumVanishingLogCoordinates_injective V C τ₀) h)]
    simp_rw [prod_pow_extend _ (enumVanishingLogCoordinates_injective V C τ₀), Function.extend_comp (enumVanishingLogCoordinates_injective V C τ₀)]
    have hs2 : ∑ a ∈ T, (∏ q, C.coord (enumVanishingLogCoordinates V C τ₀ q) ^ a q) * ((d'' : S) * d' * f0 a) =
        (d'' : S) * d' * ∑ a ∈ T, P a * f0 a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hP]
      ring
    rw [hs2]
    linear_combination hd''
  · intro a' ha' t ht hmem
    obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp ha'
    simp only [Function.extend_comp (enumVanishingLogCoordinates_injective V C τ₀)] at hmem
    have htz : t ∈ z.primeCompl := (mem_centerIdeal_iff V j t).not.mpr ht
    have hm := mk_mem_monomialDegreeIdeal_of_mem_vanishingLogCoordinateIdeal V C j τ₀ hL _ hmem
    apply hc a haT
    have hprod : t * d'' * d' * b ∈ z.primeCompl :=
      z.primeCompl.mul_mem (z.primeCompl.mul_mem (z.primeCompl.mul_mem htz d''.2) d'.2) b.2
    have hu : IsUnit (mk (algebraMap S L (t * d'' * d' * b))) :=
      (IsLocalization.map_units L (⟨_, hprod⟩ : z.primeCompl)).map mk
    have e : mk (algebraMap S L (t * ((d'' : S) * d' * f0 a))) =
        mk (algebraMap S L (t * d'' * d' * b)) * c a := by
      rw [← hc' a, ← map_mul, map_mul (algebraMap S L) t, map_mul (algebraMap S L) _ (f0 a), hf0 a haT,
        Algebra.smul_def]
      congr 1
      simp only [map_mul]
      ring
    rw [e] at hm
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have := Ideal.mul_mem_left _ v hm
    rwa [← mul_assoc, hv, one_mul] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
