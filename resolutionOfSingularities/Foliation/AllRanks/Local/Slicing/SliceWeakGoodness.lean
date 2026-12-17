import Foliation.AllRanks.Local.Slicing.BoundaryIndEtale
import Foliation.AllRanks.Local.Slicing.SliceSaturation
import Foliation.AllRanks.Local.Slicing.SlicePrimeIdeals
import Foliation.AllRanks.Local.Slicing.ResidueAlgebraicRationalChart
import Foliation.AllRanks.Local.Slicing.SliceUnitsAtCentre
import Foliation.AllRanks.Local.Slicing.AffineChartModel
import Foliation.AllRanks.Local.Slicing.SliceDataFromParts
import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem eps_boundaryParameter_eq_zero {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {C : RationalChart D} (hC : C.IsOfRationalType) (i : Fin D.numBoundary) :
    C.toAmbient (C.boundaryParam i) = 0 := by
  have hA := hC.2.1
  obtain ⟨hm, hGO, hn, hW⟩ := hv.isWeakKummerData
  have hOK := mem_functionField_of_mem_valuationRing hv
  obtain ⟨a, b, hb, hG⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).1 (hGO i)
  have hb0 := coe_ne_zero_of_not_mem_prime D.A D.supportPrime hv.supportPrime_isPrime hb
  have ha : a ∈ D.supportPrime := by
    by_contra ha
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)
    obtain ⟨_, nb, hnb, e, nl, hsp, -⟩ := hW M hM
    have hmem : nb i ∈ maximalIdeal _ := hsp ▸ Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    have hGi : (D.G i)⁻¹ ∈ D.localRing := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).2 ⟨b, a, ha, by rw [hG, inv_div]⟩
    have hG0 : D.G i ≠ 0 := by rw [hG]; exact div_ne_zero (coe_ne_zero_of_not_mem_prime D.A D.supportPrime hv.supportPrime_isPrime ha) hb0
    have hin : (D.G i)⁻¹ ∈ localizationAt (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M :=
      le_localizationAt _ _ hM.isPrime (mem_normalizationIn_of_mem D.K D.localRing hOK (kummerField D.K D.n D.rootOrder) hGi)
    refine hmem ((isUnit_pow_iff hm.ne').1 (IsUnit.of_mul_eq_one ⟨_, hin⟩ (Subtype.ext ?_)))
    push_cast
    rw [hnb, hn, mul_inv_cancel₀ hG0]
  have hnR := hC.1.n_mem i
  have h1 : C.toAmbient ⟨D.n i, hnR⟩ = 0 := by
    have e : (⟨b, hC.1.A_subset_R b⟩ : C.R) * ⟨D.n i, hnR⟩ ^ D.rootOrder = ⟨a, hC.1.A_subset_R a⟩ := Subtype.ext (by
      push_cast; rw [hn, hG, mul_div_cancel₀ _ hb0])
    have e2 := congrArg C.toAmbient e
    rw [map_mul, map_pow, hC.1.toAmbient_A a, hC.1.toAmbient_A b, (show D.ρ a = 0 by rw [← RingHom.mem_ker, hv.ker_ρ]; exact ha)] at e2
    exact pow_eq_zero_iff hm.ne' |>.1 ((mul_eq_zero.1 e2).resolve_left fun h =>
      hb (by rw [← hv.ker_ρ]; exact h))
  have e0 := hA.2.2.2.2.2.2.2.2.2 i
  have e1 : (C.boundaryParam i : E) * C.monomial (fun j => (C.boundaryExponent i j).toNat) = D.n i * C.monomial (fun j => (-C.boundaryExponent i j).toNat) := by
    rw [e0, mul_assoc, laurentMonomial_mul_monomial_neg hA]
  have e2 := congrArg C.epsExtended e1
  rw [epsExtended_mul C (C.boundaryParam i).2 (monomial_mem C _), epsExtended_mul C hnR (monomial_mem C _), epsExtended_of_mem C hnR, h1,
    zero_mul, epsExtended_of_mem C (C.boundaryParam i).2] at e2
  exact (mul_eq_zero.1 e2).resolve_right (epsExtended_monomial_ne_zero hA _)

variable (P : SliceChoices D) {n ρ : ℕ} {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem exists_dual_derivations_slice (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : ∃ d : Fin D.numBoundary → Derivation k EH EH,
    (∀ j, ∀ w ∈ P.sliceScaledNormalization jH, d j w ∈ P.sliceScaledNormalization jH) ∧ ∀ j i, d j (P.sliceScaledBoundary jH (.inr i)) = if i = j then 1 else 0 := by
  classical
  haveI := hj.2.2
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  obtain ⟨hreg, fb, hfb, e, nl, -, hspan, hdim⟩ := hP.2.2.2.2.2.2.2.2.2.1
  have hu0 := ut_ne_zero' P hP
  have hf0 : (fb none : E) = P.sliceElement := hfb none
  have hf1 : ∀ b, (fb (some b) : E) = scaledBoundary P.chart P.boundaryScale b := fun b => hfb (some b)
  obtain ⟨dd, hdd⟩ := exists_dual_derivations (k := k) (Sum.elim fb nl) (by rw [Set.Sum.elim_range]; exact hspan)
    (by rw [← hdim, Fintype.card_sum, Fintype.card_fin]; rfl)
  have h0 : sharpSliceProjection P jH hP (fb none) = 0 := (sharpSliceProjection_eq_zero_iff P jH hP hj _).2 (by rw [hf0, inv_mul_cancel₀ hu0]; exact one_mem _)
  have hk : ∀ j x, sharpSliceProjection P jH hP x = 0 → sharpSliceProjection P jH hP (dd (.inl (some (.inr j))) x) = 0 := by
    intro j x hx
    have e1 : x = fb none * ⟨_, (sharpSliceProjection_eq_zero_iff P jH hP hj x).1 hx⟩ := Subtype.ext (by
      push_cast; rw [hf0, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul])
    have e2 : dd (.inl (some (.inr j))) (fb none) = 0 := by simpa using hdd (.inl (some (.inr j))) (.inl none)
    rw [e1, Derivation.leibniz, e2, smul_zero, add_zero, smul_eq_mul, map_mul, h0, zero_mul]
  have hfr : ∀ x ∈ P.sliceField jH, ∃ a ∈ P.sliceScaledNormalization jH, ∃ b ∈ P.sliceScaledNormalization jH, b ≠ 0 ∧ x = a / b := by
    have : P.sliceField jH ≤ fractionIntermediateField (P.sliceScaledNormalization jH) := IntermediateField.adjoin_le_iff.2 fun z hz =>
      ⟨z, (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hz).1, 1, one_mem _, one_ne_zero, by simp⟩
    exact fun x hx => this hx
  choose d hd using fun j => exists_derivation_extend_of_subalgebra_algebraic (P.sliceScaledNormalization jH) (P.sliceField jH) hfr
    (Derivation.liftOfSurjective (sharpSliceProjection_surjective P jH hP) (hk j))
  refine ⟨d, fun j w hw => by rw [hd j ⟨w, hw⟩]; exact SetLike.coe_mem _, fun j i => ?_⟩
  have e1 : P.sliceScaledBoundary jH (.inr i) = (sharpSliceProjection P jH hP (fb (some (.inr i))) : EH) := by rw [sharpSliceProjection_coe, hf1]; rfl
  have e2 : dd (.inl (some (.inr j))) (fb (some (.inr i))) = if i = j then 1 else 0 := by
    simpa using hdd (.inl (some (.inr j))) (.inl (some (.inr i)))
  rw [e1, hd, Derivation.liftOfSurjective_apply, e2]
  split_ifs <;> simp

theorem derivation_mapsTo_localizationAt' {A : Subalgebra k EH} {q : Ideal A} (hq : q.IsPrime) (d : Derivation k EH EH)
    (hd : ∀ w ∈ A, d w ∈ A) : ∀ w ∈ localizationAt A q, d w ∈ localizationAt A q := by
  intro w hw
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A q hq _).1 hw
  have hb0 := coe_ne_zero_of_not_mem_prime A q hq hb
  refine (mem_localizationAt_iff A q hq _).2 ⟨b * ⟨_, hd a a.2⟩ - a * ⟨_, hd b b.2⟩, b * b,
    fun h => (hq.mem_or_mem h).elim hb hb, ?_⟩
  rw [Derivation.leibniz_div]
  push_cast
  simp only [smul_eq_mul]
  field_simp

theorem isIntegral_of_mem_sliceScaledNormalization {w : EH} (hw : w ∈ P.sliceScaledNormalization jH) : IsIntegral (P.sliceBaseRing jH) w := by
  obtain ⟨z, hz, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
  have hle : chartIntersectBase P.chart ≤ P.chart.R := fun _ h => h.1
  letI : Algebra (chartIntersectBase P.chart) P.chart.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (chartIntersectBase P.chart) P.chart.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral (chartIntersectBase P.chart) z :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (chartIntersectBase P.chart) P.chart.R E) Subtype.val_injective).1 hz.1
  let φ : chartIntersectBase P.chart →+* P.sliceBaseRing jH := (jH.toRingHom.comp (Subalgebra.inclusion hle).toRingHom).codRestrict _
    fun x => (mem_sliceBaseRing_iff P jH).2 ⟨⟨x, hle x.2⟩, x.2, rfl⟩
  exact IsIntegral.map_of_comp_eq φ jH.toRingHom (RingHom.ext fun _ => rfl) h1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem sliceWeakGoodness_of_sliceFoliation (h6 : SliceProperties k Ω) : SliceLocalizationIsWeaklyVeryGood k Ω := by
  classical
  intro n ρ E _ _ D P EH _ _ jH cmp Vh uth epsh qA ρH ⟨hP, hGG', hj, hcmp, hVh, huth, heps⟩ ⟨hq, hqA, _⟩
  obtain ⟨⟨⟨hreg⟩, -, -, -, -, -, -, -, -, hadj, hAfg, hAn, ⟨M, hMp, hMiff, hOH⟩, -, -⟩, -, -, h36⟩ :=
    (h6 n ρ E D P hP hGG').2 EH jH hj
  obtain ⟨-, Q, hQ, hQm, -, sb, hsb, hGG⟩ := (h36 cmp hcmp Vh hVh uth huth).2 epsh heps
  haveI := hj.1
  haveI := hj.2.2
  have hAO : P.sliceAffineRing jH ≤ P.sliceBaseRing jH := by rw [hOH]; exact le_localizationAt _ _ hMp
  have hOS : P.sliceBaseRing jH ≤ P.sliceScaledNormalization jH := fun z hz => (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hz).1
  have hAS := hAO.trans hOS
  have hqQ : ∀ a : P.sliceAffineRing jH, a ∈ qA ↔ (⟨a, hAS a.2⟩ : P.sliceScaledNormalization jH) ∈ Q := fun a => (hqA a).trans (hQm ⟨a, hAS a.2⟩).symm
  have hbelow : primeBelow hAS Q = qA := Ideal.ext fun a => (hqQ a).symm
  have hMQ : ∀ b : P.sliceAffineRing jH, b ∉ M → (⟨b, hAS b.2⟩ : P.sliceScaledNormalization jH) ∉ Q := by
    intro b hb hbQ
    have hu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).2 ⟨hAO b.2, h⟩)
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hbQ (isUnit_of_inv_mem (A := P.sliceScaledNormalization jH) _ hu.2.1 (hOS hu.2.2)))
  let O := localizationAt (P.sliceAffineRing jH) qA
  let B0 := localizationAt (P.sliceScaledNormalization jH) Q
  have hAK : (P.sliceAffineRing jH : Set EH) ⊆ P.sliceField jH := fun _ h => h.2
  have hOK : ∀ x ∈ O, x ∈ P.sliceField jH := mem_of_mem_localizationAt_of_subset (P.sliceField jH) _ qA hAK
  have hOHO : P.sliceBaseRing jH ≤ O := by rw [hOH]; exact localizationAt_mono _ fun b hb h => hMQ b hb ((hqQ b).1 h)
  have hfr : ∀ x ∈ P.sliceField jH, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
    have : P.sliceField jH ≤ fractionIntermediateField O := IntermediateField.adjoin_le_iff.2 fun z hz =>
      ⟨z, hOHO hz, 1, one_mem _, one_ne_zero, by simp⟩
    exact fun x hx => this hx
  haveI : IsLocalRing O := isLocalRing_localizationAt _ qA hq
  haveI : IsNoetherianRing O := isNoetherianRing_localizationAt _ qA hq hAfg
  haveI : IsIntegrallyClosed O := isIntegrallyClosed_localizationAt _ qA hq hAn
  haveI : Algebra.EssFiniteType k O := essFiniteType_localizationAt_of_fg _ qA hq hAfg
  haveI hregB : IsRegularLocalRing B0 := isRegularLocalRing_localizationAt _ Q hQ
  have hSB : P.sliceScaledNormalization jH ≤ B0 := le_localizationAt _ _ hQ
  have hOB : O ≤ B0 := localizationAt_le_localizationAt_of_not_mem hAS Q hQ hq fun a ha h => ha ((hqQ a).2 h)
  have hR1 := hP.2.2.1
  have hzS : ∀ b, P.sliceScaledBoundary jH b ∈ P.sliceScaledNormalization jH := fun b =>
    (mem_sliceScaledNormalization_iff P jH).2 ⟨⟨_, zs_mem_R P hP b⟩, zs_mem_scaledBoundaryNormalization P hP b, (sliceMapExtendByZero_apply_of_mem_R P jH _).symm⟩
  have hzpow : ∀ b, P.sliceScaledBoundary jH b ^ P.gradingExponent ∈ O := by
    intro b
    refine hOHO ((mem_sliceBaseRing_iff P jH).2 ⟨⟨scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent, pow_mem (zs_mem_R P hP b) _⟩, ?_, ?_⟩)
    · refine (hR1.2.2.2.2.2.2.2.2.1 _).1 ⟨pow_mem (zs_mem_scaledBoundaryNormalization P hP b) _, ?_⟩
      show scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ D.K
      rw [← laurentMonomial_nsmul_single]
      exact (hR1.2.2.2.2.1 _).2 (hR1.2.1 _)
    · rw [← sliceMapExtendByZero_apply_of_mem_R P jH, sliceMapExtendByZero_pow P jH (zs_mem_R P hP b)]; rfl
  have hF0 : IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH)) = IntermediateField.adjoin (P.sliceField jH)
      (Set.range (fun i => P.sliceScaledBoundary jH (.inl i)) ∪ Set.range fun i => P.sliceScaledBoundary jH (.inr i)) := by
    congr 1
    ext z
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
  have hSO1 : P.sliceScaledNormalization jH ≤ normalizationIn (P.sliceField jH) O (IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH))) := by
    intro w hw
    refine (mem_normalizationIn_iff _ _ _).2 ⟨?_, hadj w hw⟩
    letI : Algebra (P.sliceBaseRing jH) O := (Subalgebra.inclusion hOHO).toRingHom.toAlgebra
    haveI : IsScalarTower (P.sliceBaseRing jH) O EH := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (isIntegral_of_mem_sliceScaledNormalization P jH hw).tower_top
  have ha : normalizationIn (P.sliceField jH) O (IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH))) ≤ B0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := (mem_normalizationIn_iff _ _ _).1 hy
    obtain ⟨_, hufd⟩ := Algebra.uniqueFactorization_of_isRegularLocalRing B0
    haveI : UniqueFactorizationMonoid B0 := hufd
    have hK : ∀ x : P.sliceField jH, algebraMap (P.sliceField jH) EH x ∈ (fractionIntermediateField B0).toSubfield := fun x => by
      obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr x x.2
      exact ⟨a, hOB ha, b, hOB hb, hb0, he⟩
    have hle : IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH)) ≤
        (fractionIntermediateField B0).toSubfield.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      exact ⟨_, hSB (hzS b), 1, one_mem _, one_ne_zero, by simp⟩
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hle h2
    refine TowerCharts.mem_of_isIntegral_of_mul_eq (A := B0) ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hb0 (congrArg Subtype.val h))
      (by rw [he]; exact div_mul_cancel₀ _ hb0) ?_
    letI : Algebra O B0 := (Subalgebra.inclusion hOB).toRingHom.toAlgebra
    haveI : IsScalarTower O B0 EH := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h1.tower_top
  have hmaxB : ∀ w : P.sliceScaledNormalization jH, w ∈ Q → (⟨w, hSB w.2⟩ : B0) ∈ maximalIdeal B0 := fun w hw => by
    letI := (Subalgebra.inclusion hSB).toRingHom.toAlgebra
    haveI := hQ
    haveI := isLocalization_localizationAt _ Q hQ
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B0 Q w).2 hw
  have hbd : CodimOne.Local.Statement.IsPartOfRegularSystem sb := by
    obtain ⟨d, hdS, hdz⟩ := exists_dual_derivations_slice P jH hP hj
    have hsm : ∀ i, sb i ∈ maximalIdeal B0 := by
      intro i
      have e : sb i = ⟨_, hSB (hzS (.inr i))⟩ := Subtype.ext (hsb i)
      rw [e]
      refine hmaxB ⟨_, hzS _⟩ ((hQm _).2 ⟨⟨_, zs_mem_R P hP (.inr i)⟩, (sliceMapExtendByZero_apply_of_mem_R P jH _).symm, ?_⟩)
      have hsplit : (⟨scaledBoundary P.chart P.boundaryScale (.inr i), zs_mem_R P hP _⟩ : P.chart.R) = ⟨P.boundaryScale (.inr i), hP.2.2.2.1.1 _⟩ * P.chart.boundaryParam i := rfl
      obtain ⟨-, hmul, -, -, hΦ⟩ := completionFlow_respects_ring_structure P hP hcmp hVh huth
      obtain ⟨w, -, -, hw⟩ := hΦ (.inr (.inl i)) (Or.inr ⟨i, rfl⟩)
      have hX : cmp (P.chart.boundaryParam i) = MvPowerSeries.X (.inr (.inl i)) := hcmp.2 (.inr (.inl i))
      rw [hsplit, map_mul, hmul, map_mul, hX, hw, map_mul, ← hX, heps.1,
        eps_boundaryParameter_eq_zero hP.1.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity hP.1.isOfRationalType i, mul_zero, mul_zero]
    rw [isPartOfRegularSystem_iff]
    refine ⟨hsm, fun c hc j => ?_⟩
    have hdB := derivation_mapsTo_localizationAt' hQ (d j) (hdS j)
    have hsq : ∀ z ∈ maximalIdeal B0 ^ 2, (⟨d j z, hdB _ z.2⟩ : B0) ∈ maximalIdeal B0 := by
      intro z hz
      rw [pow_two] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ha hb => ?_
      · have e : (⟨d j (a * b : B0), hdB _ (a * b).2⟩ : B0) = a * ⟨_, hdB _ b.2⟩ + b * ⟨_, hdB _ a.2⟩ :=
          Subtype.ext (by push_cast; rw [Derivation.leibniz]; rfl)
        rw [e]; exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
      · have e : (⟨d j (a + b : B0), hdB _ (a + b).2⟩ : B0) = ⟨_, hdB _ a.2⟩ + ⟨_, hdB _ b.2⟩ :=
          Subtype.ext (by push_cast; rw [map_add])
        rw [e]; exact add_mem ha hb
    have h1 := hsq _ hc
    have e : (⟨d j (∑ i, c i * sb i : B0), hdB _ (∑ i, c i * sb i).2⟩ : B0) =
        c j + ∑ i, sb i * ⟨_, hdB _ (c i).2⟩ := Subtype.ext (by
      push_cast
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hsb, hdz, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true])
    rw [e] at h1
    exact (Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hsm i))).1 h1
  have key := isFreeStronglyGoodAt_kummerNormalization_of_regular_cover (P.sliceField jH) (P.sliceFoliation jH) O hOK hfr hR1.1 (fun i => P.sliceScaledBoundary jH (.inl i)) (fun i => P.sliceScaledBoundary jH (.inr i))
    (fun i => sliceKummerCoordinatesUnitsAtCentre n ρ E D P hP hGG' EH jH hj cmp hcmp Vh hVh uth huth epsh heps qA hq hqA i)
    (fun i => hzpow _) _ hF0 B0 ha
    (fun z hz => by
      obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff _ Q hQ _).1 hz
      exact ⟨a, hSO1 a.2, b, hSO1 b.2, coe_ne_zero_of_not_mem_prime _ Q hQ hb,
        (mem_localizationAt_iff _ Q hQ _).2 ⟨1, b, hb, by simp⟩, rfl⟩)
    (fun z hz hi => by
      have := inv_mem_localizationAt_primeBelow hAS Q hQ (x := z) (by rw [hbelow]; exact hz) hi
      rwa [hbelow] at this)
    sb hsb hbd hGG
  exact ⟨fun M hM => (key M hM).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩,
    fun M hM => by obtain ⟨_, nb, h1, -, h2⟩ := key M hM; exact ⟨nb, h1, h2⟩⟩

theorem sliceData_of_sliceFoliation (h6 : SliceProperties k Ω) : ThirdGradingLowerRankData k Ω :=
  sliceData_of_weakGoodness_of_stronglyGoodRenaming (derivationAndFlowOnCompletion_holds k Ω) h6 (sliceWeakGoodness_of_sliceFoliation h6) stronglyGoodRenaming

end Foliation.AllRanks.Local.Slicing
