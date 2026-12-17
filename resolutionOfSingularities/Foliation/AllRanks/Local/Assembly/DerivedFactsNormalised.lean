import Foliation.AllRanks.Local.Slicing.WeakDataRelationSubfield
import Foliation.AllRanks.Local.GradedData.KummerPrimesAndCoefficients
import Foliation.AllRanks.Local.TowerCharts.HomogeneousUnitsInBaseField

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open IsLocalRing Statement.CompleteModels Statement.RationalCharts Slicing Curves.LocalToGlobal GradedData

section GB

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem normalised_of_homogeneousUnits {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L} {Ot : Subalgebra k L}
    {M : Ideal Ot} (hS : KummerRootData y m G n ζ Ot) (hW : PartOfRegularParametersAt n Ot M)
    (hback : ∀ (c : K) (a : Fin r → ℤ), c ≠ 0 → algebraMap K L c * kummerMonomial n a ∈ normalisationInKummerField y n →
      algebraMap K L c⁻¹ * kummerMonomial n (-a) ∈ normalisationInKummerField y n → IsInBaseField (K := K) (kummerMonomial n a)) :
    ∀ a : Fin r → ℤ, IsInBaseField (K := K) (GradedData.laurentMonomial n a) ↔ a ∈ inertiaInvariantExponents (K := K) n Ot M := by
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  intro a
  constructor
  · rintro ⟨c, hc⟩ σ _
    have h1 : σ (kummerMonomial n a) = kummerMonomial n a := by
      show σ (GradedData.laurentMonomial n a) = GradedData.laurentMonomial n a
      rw [← hc]; exact σ.commutes c
    rw [map_kummerMonomial hn0] at h1
    have hne : kummerMonomial n a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hn0 i)
    have h2 : Curves.LocalToGlobal.kummerCharacter n σ a = 1 := mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
    exact h2
  · intro ha
    obtain ⟨f, hf0, hf1, hf2, -⟩ := monomialCoefficientsPrincipal k K L y r m G n ζ (normalizationInExtension (L := L) y) M hS hW a ha
    have hmn : GradedData.laurentMonomial n (-a) = (kummerMonomial n a)⁻¹ := GradedData.laurentMonomial_neg hn0 a
    have e1 : algebraMap K L f⁻¹ * kummerMonomial n a = (algebraMap K L f / GradedData.laurentMonomial n a)⁻¹ := by
      rw [map_inv₀, inv_div]; show _ = kummerMonomial n a / _; rw [div_eq_mul_inv, mul_comm]
    have e2 : algebraMap K L f⁻¹⁻¹ * kummerMonomial n (-a) = algebraMap K L f / GradedData.laurentMonomial n a := by
      rw [inv_inv]; show _ * GradedData.laurentMonomial n (-a) = _; rw [hmn, div_eq_mul_inv]; rfl
    have hx : algebraMap K L f⁻¹ * kummerMonomial n a ∈ normalisationInKummerField y n :=
      (mul_laurentMonomial_mem_normalisationInKummerField_iff hS hW f⁻¹ a).2 (by rw [e1]; exact hf2)
    have hx' : algebraMap K L f⁻¹⁻¹ * kummerMonomial n (-a) ∈ normalisationInKummerField y n :=
      (mul_laurentMonomial_mem_normalisationInKummerField_iff hS hW f⁻¹⁻¹ (-a)).2 (by rw [e2]; exact hf1)
    exact hback f⁻¹ a (inv_ne_zero hf0) hx hx'

theorem essentiallyEtale_of_ringEquiv {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra A B]
    [Algebra A' B'] (eA : A ≃+* A') (eB : B ≃+* B') (hc : ∀ a, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (h : Algebra.EssentiallyEtale A B) : Algebra.EssentiallyEtale A' B' := by
  obtain ⟨X, iX, aX, hEt, q, hq, ⟨g⟩⟩ := h
  letI : Algebra A' A := eA.symm.toRingHom.toAlgebra
  letI : Algebra A' X := ((algebraMap A X).comp eA.symm.toRingHom).toAlgebra
  haveI : IsScalarTower A' A X := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale A' A :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := eA.symm) (fun _ => rfl) : A' ≃ₐ[A'] A)
  haveI : Algebra.Etale A' X := Algebra.Etale.comp A' A X
  refine ⟨X, iX, inferInstance, inferInstance, q, hq, ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv.trans eB) ?_⟩⟩
  intro a'
  have h1 : algebraMap A' (Localization.AtPrime q) a' = algebraMap A (Localization.AtPrime q) (eA.symm a') := by
    rw [IsScalarTower.algebraMap_apply A' X, IsScalarTower.algebraMap_apply A X (Localization.AtPrime q)]; rfl
  show eB (g (algebraMap A' (Localization.AtPrime q) a')) = _
  rw [h1, g.commutes, hc, RingEquiv.apply_symm_apply]

end GB

section Main

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem regularSystemOfParameters_of_isValidWithoutGoodOrDensity [CharZero k] {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    (∃ _ : IsRegularLocalRing D.boundaryNormalization, ∃ nb : Fin D.numBoundary → D.boundaryNormalization, (∀ i, (nb i : E) = D.n i) ∧
      ∃ (e : ℕ) (nl : Fin e → D.boundaryNormalization), (∀ l, D.IsHomogeneous (nl l)) ∧
        Ideal.span (Set.range nb ∪ Set.range nl) = maximalIdeal D.boundaryNormalization ∧
        (((D.numBoundary + e : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim D.boundaryNormalization) ∧
    ∃ (M : Ideal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)), M.IsMaximal ∧ ∃ hle : D.boundaryNormalization ≤ Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M,
      @Algebra.EssentiallyEtale D.boundaryNormalization (Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  haveI := hV.isAlgClosed
  set K := D.K with hKdef
  set A := D.A
  set q := D.supportPrime
  set r := D.numBoundary
  set m := D.rootOrder
  set G := D.G
  set n := D.n with hndef
  have hAK := hV.A_subset_K
  have hfg := hV.A_fg
  have hic := hV.A_isIntegrallyClosed
  have hfrac := hV.K_eq_fractions
  have hq := hV.supportPrime_isPrime
  have hW : IsWeakKummerData K (Statement.RationalCharts.localizationAt A q) G n m := hV.isWeakKummerData
  set O := Statement.RationalCharts.localizationAt A q with hOdef
  have hOK : ∀ x ∈ O, x ∈ K := mem_of_mem_localizationAt_of_subset K A q hAK
  haveI : IsLocalRing O := Slicing.isLocalRing_localizationAt A q hq
  haveI : IsNoetherianRing O := Slicing.isNoetherianRing_localizationAt A q hq hfg
  haveI : IsIntegrallyClosed O := Slicing.isIntegrallyClosed_localizationAt A q hq hic
  have hAO : ∀ a : A, (a : E) ∈ O := fun a => mem_localizationAt_of_mem A hq a
  have hfracO : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, hAO ⟨a, ha⟩, b, hAO ⟨b, hb⟩, hb0, rfl⟩
  obtain ⟨hm, hG, hn, hM⟩ := hW
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  have hS := setup_kummerField K O hOK hfracO hm hζ G n hG hn
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization K O n m)
  have hOP : ∀ z, z ∈ Slicing.kummerNormalization K O n m ↔ algebraMap (kummerField K n m) E z ∈ Statement.RationalCharts.kummerNormalization K O n m := fun _ => Iff.rfl
  have hsurj : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n m, ∃ z, algebraMap (kummerField K n m) E z = p := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  have hWk : PartOfRegularParametersAt (Slicing.kummerGenerators K n m) (Slicing.kummerNormalization K O n m)
      (M.comap (equivOfEmbedding (algebraMap (kummerField K n m) E) (Slicing.kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj)) :=
    (partOfRegularParametersAt_iff_isPartOfRegularSystem _ _ _ hOP hsurj M (Slicing.kummerGenerators K n m)).2 (hM M hMmax)
  set M1 := M.comap (equivOfEmbedding (algebraMap (kummerField K n m) E) (Slicing.kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj) with hM1def

  have hadj : ∀ z : kummerField K n m, z ∈ IntermediateField.adjoin K (Set.range (Slicing.kummerGenerators K n m)) ↔
      (z : E) ∈ IntermediateField.adjoin K (Set.range n) := by
    intro z
    have h1 : (IntermediateField.adjoin K (Set.range (Slicing.kummerGenerators K n m))).map (kummerField K n m).val =
        IntermediateField.adjoin K (Set.range n) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← h1, IntermediateField.mem_map]
    constructor
    · intro hz; exact ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      rw [← this]; exact hw
  have hOP1 : ∀ z, z ∈ normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m) ↔ algebraMap (kummerField K n m) E z ∈ D.boundaryNormalization := by
    intro z
    unfold normalisationInKummerField
    rw [mem_kummerIntegralClosure]
    show _ ↔ (z : E) ∈ (integralClosure O E).restrictScalars k ∧
      (z : E) ∈ IntermediateField.adjoin K (Set.range n)
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, hadj, isIntegral_iff_isIntegralOverSubalgebra_baseSubalgebra K O hOK,
      ← isIntegralOverSubalgebra_coe_iff, ← mem_normalizationInExtension_iff]
    have : IsIntegral (baseRingInExtension (baseSubalgebra K O)) z ↔ z ∈ normalizationInExtension (L := kummerField K n m) (baseSubalgebra K O) :=
      ⟨mem_otv_of_isIntegral, isIntegral_of_mem_otv⟩
    rw [this, and_comm]
  have hsurj1 : ∀ p ∈ D.boundaryNormalization, ∃ z, algebraMap (kummerField K n m) E z = p := by
    intro p hp
    have hle : IntermediateField.adjoin K (Set.range n) ≤ kummerField K n m := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact (Slicing.kummerGenerators K n m i).2
    exact ⟨⟨p, hle hp.2⟩, rfl⟩
  set e1 := equivOfEmbedding (algebraMap (kummerField K n m) E) _ D.boundaryNormalization hOP1 hsurj1 with he1
  have hmon : ∀ a, ((GradedData.laurentMonomial (Slicing.kummerGenerators K n m) a : kummerField K n m) : E) = Slicing.laurentMonomial n a := fun a =>
    coe_laurentMonomial K _ (Slicing.kummerGenerators K n m) a

  have hnorm := normalised_of_homogeneousUnits (M := M1) hS hWk (fun c a hc0 hx hx' => by
    have hxE := (hOP1 _).1 hx
    have hx'E := (hOP1 _).1 hx'
    have e0 : algebraMap (kummerField K n m) E (algebraMap K (kummerField K n m) c * kummerMonomial (Slicing.kummerGenerators K n m) a) =
        (c : E) * ∏ i, D.n i ^ a i := by
      show ((algebraMap K (kummerField K n m) c * GradedData.laurentMonomial (Slicing.kummerGenerators K n m) a : kummerField K n m) : E) = _
      rw [IntermediateField.coe_mul, coe_algebraMap_tower_intermediateField, hmon]; rfl
    have e0' : algebraMap (kummerField K n m) E (algebraMap K (kummerField K n m) c⁻¹ * kummerMonomial (Slicing.kummerGenerators K n m) (-a)) *
        ((c : E) * ∏ i, D.n i ^ a i) = 1 := by
      rw [← e0, ← map_mul]
      have hn0 := root_ne_zero_of_partOfRegularParametersAt hWk
      have hmn := GradedData.laurentMonomial_neg hn0 a
      have : algebraMap K (kummerField K n m) c⁻¹ * kummerMonomial (Slicing.kummerGenerators K n m) (-a) *
          (algebraMap K (kummerField K n m) c * kummerMonomial (Slicing.kummerGenerators K n m) a) = 1 := by
        have hne : kummerMonomial (Slicing.kummerGenerators K n m) a ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hn0 i)
        have hc' : algebraMap K (kummerField K n m) c ≠ 0 := (map_ne_zero _).2 hc0
        show algebraMap K (kummerField K n m) c⁻¹ * GradedData.laurentMonomial (Slicing.kummerGenerators K n m) (-a) * _ = 1
        rw [hmn, map_inv₀]; field_simp
      rw [this, map_one]
    rw [e0] at hxE
    have hunit : IsUnit (⟨_, hxE⟩ : D.boundaryNormalization) :=
      IsUnit.of_mul_eq_one (⟨_, hx'E⟩ : D.boundaryNormalization) (Subtype.ext (by rw [mul_comm]; exact e0'))
    have hK := TowerCharts.mem_K_of_isHomogeneous_of_isUnit_boundaryNormalization hV c.2 a hxE hunit
    rw [elem_mem_iff]
    show ((GradedData.laurentMonomial (Slicing.kummerGenerators K n m) a : kummerField K n m) : E) ∈ K
    rw [hmon]
    have hcE : (c : E) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have : Slicing.laurentMonomial n a = (c : E)⁻¹ * ((c : E) * ∏ i, D.n i ^ a i) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcE, one_mul]; rfl
    rw [this]
    exact K.mul_mem (K.inv_mem c.2) hK)
  have H5 : IsNormalisedKummerData (baseSubalgebra K O) m (kummerRadicands K O hOK G hG) (Slicing.kummerGenerators K n m) (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Slicing.kummerNormalization K O n m) M1 :=
    ⟨hS, hWk, hnorm⟩
  have L53 := kummerNormalisationLocal k K (kummerField K n m) (baseSubalgebra K O) r m _ (Slicing.kummerGenerators K n m)
    (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Slicing.kummerNormalization K O n m) M1 H5
  have L54 := kummerNormalisationRegularEssEtale k K (kummerField K n m) (baseSubalgebra K O) r m _ (Slicing.kummerGenerators K n m)
    (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Slicing.kummerNormalization K O n m) M1 H5
  have L55 := kummerNormalisationRegularParameters k K (kummerField K n m) (baseSubalgebra K O) r m _ (Slicing.kummerGenerators K n m)
    (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Slicing.kummerNormalization K O n m) M1 H5
  haveI : IsLocalRing (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) := L53.1
  haveI : IsLocalRing D.boundaryNormalization := IsLocalRing.of_surjective' e1.toRingHom e1.surjective
  haveI hregO : IsRegularLocalRing (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) := L54.2.1
  haveI : IsRegularLocalRing D.boundaryNormalization := IsRegularLocalRing.of_ringEquiv e1
  set e := (maximalIdeal (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m))).spanFinrank with he
  have hdimO : ringKrullDim (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) = e :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m))).symm
  have hdimy : ringKrullDim (baseSubalgebra K O) = e := by rw [← L54.2.2.1, hdimO]
  obtain ⟨hr, N, hNn, hNh, hNspan⟩ := L55 e hdimy
  have hnO : ∀ i, n i ∈ D.boundaryNormalization := fun i => (hOP1 (Slicing.kummerGenerators K n m i)).1 (L54.2.2.2.1 i).1
  have hNO : ∀ l, (N l : E) ∈ D.boundaryNormalization := fun l => (hOP1 (N l)).1 (hNh l).1
  let fb : Fin r → D.boundaryNormalization := fun i => ⟨n i, hnO i⟩
  let nl : Fin (e - r) → D.boundaryNormalization := fun l => ⟨(N ⟨r + l, by omega⟩ : E), hNO _⟩
  refine ⟨⟨inferInstance, fb, fun i => rfl, e - r, nl, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    obtain ⟨c, a, hc⟩ := (hNh ⟨r + l, by omega⟩).2
    refine ⟨(c : E), c.2, a, ?_⟩
    show (N ⟨r + l, _⟩ : E) = _
    rw [hc, IntermediateField.coe_mul, coe_algebraMap_tower_intermediateField]
    congr 1
    exact hmon a
  · let S0 : Set (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) := {z | ∃ l, (z : kummerField K n m) = N l}
    have hS0 : Set.range fb ∪ Set.range nl = e1 '' S0 := by
      ext w
      constructor
      · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
        · exact ⟨⟨Slicing.kummerGenerators K n m i, (L54.2.2.2.1 i).1⟩, ⟨Fin.castLE hr i, (hNn i).symm⟩, Subtype.ext rfl⟩
        · exact ⟨⟨N ⟨r + l, by omega⟩, (hNh _).1⟩, ⟨_, rfl⟩, Subtype.ext rfl⟩
      · rintro ⟨z, ⟨l, hl⟩, rfl⟩
        by_cases hlr : (l : ℕ) < r
        · left
          refine ⟨⟨l, hlr⟩, Subtype.ext ?_⟩
          show ((Slicing.kummerGenerators K n m ⟨l, hlr⟩ : kummerField K n m) : E) = ((z : kummerField K n m) : E)
          rw [hl, ← hNn ⟨l, hlr⟩]
          rfl
        · right
          refine ⟨⟨l - r, by omega⟩, Subtype.ext ?_⟩
          show (N ⟨r + (l - r), _⟩ : E) = ((z : kummerField K n m) : E)
          rw [hl]
          congr 2
          ext
          simp only
          omega
    ext x
    rw [hS0, ← Ideal.map_span, Ideal.mem_map_of_equiv, ← Slicing.isNonunitIn_iff_mem_maximalIdeal]
    constructor
    · rintro ⟨x0, hx0, rfl⟩
      exact (isNonunitIn_iff_of_embedding _ _ D.boundaryNormalization hOP1 hsurj1 _).1 ((hNspan x0).1 hx0)
    · intro hx
      refine ⟨e1.symm x, (hNspan _).2 ?_, e1.apply_symm_apply x⟩
      rw [isNonunitIn_iff_of_embedding _ _ D.boundaryNormalization hOP1 hsurj1]
      have : ((e1 (e1.symm x) : D.boundaryNormalization) : E) =
          algebraMap (kummerField K n m) E ((e1.symm x : normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) : kummerField K n m) := rfl
      rw [← this, e1.apply_symm_apply]
      exact hx
  · rw [Nat.add_sub_cancel' hr, ← ringKrullDim_eq_of_ringEquiv e1, hdimO]
    rfl
  ·
    obtain ⟨hleL, hEtL⟩ := L54.1
    haveI := hMmax
    have hl := mem_localizationAt_transport_iff (algebraMap (kummerField K n m) E) (Slicing.kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj M
    have hs := localizationAt_transport_surjective (algebraMap (kummerField K n m) E) (Slicing.kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj M
    let eB := equivOfEmbedding (algebraMap (kummerField K n m) E) (Desingularization.LogRegularModels.localizationAt (Slicing.kummerNormalization K O n m) M1) (Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization K O n m) M) hl hs
    have hleE : D.boundaryNormalization ≤ Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization K O n m) M := by
      intro x hx
      obtain ⟨z, rfl⟩ := hsurj1 x hx
      have hz : z ∈ normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m) := (hOP1 z).2 hx
      exact (hl z).1 (hleL hz)
    refine ⟨M, hMmax, hleE, ?_⟩
    letI : Algebra (normalisationInKummerField (baseSubalgebra K O) (Slicing.kummerGenerators K n m)) (Desingularization.LogRegularModels.localizationAt (Slicing.kummerNormalization K O n m) M1) :=
      (Subalgebra.inclusion hleL).toRingHom.toAlgebra
    letI : Algebra D.boundaryNormalization (Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization K O n m) M) := (Subalgebra.inclusion hleE).toRingHom.toAlgebra
    exact @essentiallyEtale_of_ringEquiv _ _ _ _ _ _ _ _ _ (Subalgebra.inclusion hleE).toRingHom.toAlgebra e1 eB
      (fun a => Subtype.ext rfl) hEtL

end Main

end Foliation.AllRanks.Local.Assembly
