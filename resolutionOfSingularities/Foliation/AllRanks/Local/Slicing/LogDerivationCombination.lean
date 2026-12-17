import Foliation.AllRanks.Local.Slicing.TransportSpanOfLogDerivations

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable def chartToFractionField : Q.sliceChart.R →+* IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) where
  toFun s := ⟨s, IntermediateField.subset_adjoin k _ s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem chartToFractionField_coe (s : Q.sliceChart.R) : ((chartToFractionField Q s : IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient)) : Q.sliceAmbient) = s := rfl

theorem chartToFractionField_injective : Function.Injective (chartToFractionField Q) := fun a b h =>
  Subtype.ext (congrArg (fun x : IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) => (x : Q.sliceAmbient)) h)

set_option maxHeartbeats 2000000 in
theorem exists_fractionField_lift_chartToCompletionFraction {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) :
    ∃ lam : IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) →+* Q.ExtendedFractionField, ∀ s : Q.sliceChart.R, lam (chartToFractionField Q s) = chartToCompletionFraction Q s := by
  set L := IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient)
  set e1 : FractionRing Q.sliceChart.R →+* L := IsFractionRing.lift (chartToFractionField_injective Q)
  have hsurj : Function.Surjective e1 := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_den_of_mem_adjoin Q.sliceChart.R x.2
    have hbnz : (⟨b, hb⟩ : Q.sliceChart.R) ∈ nonZeroDivisors Q.sliceChart.R :=
      mem_nonZeroDivisors_of_ne_zero (fun e => hb0 (congrArg Subtype.val e))
    refine ⟨IsLocalization.mk' (FractionRing Q.sliceChart.R) (⟨a, ha⟩ : Q.sliceChart.R) ⟨⟨b, hb⟩, hbnz⟩, ?_⟩
    rw [IsFractionRing.lift_mk']
    apply Subtype.ext
    have hbL : ((chartToFractionField Q ⟨b, hb⟩ : L) : Q.sliceAmbient) ≠ 0 := hb0
    show ((chartToFractionField Q ⟨a, ha⟩ / chartToFractionField Q ⟨b, hb⟩ : L) : Q.sliceAmbient) = x
    rw [IntermediateField.coe_div, chartToFractionField_coe, chartToFractionField_coe]
    rw [div_eq_iff hb0, hab]
  set e := RingEquiv.ofBijective e1 ⟨e1.injective, hsurj⟩
  refine ⟨(IsFractionRing.lift (chartToCompletionFraction_injective Q hQ)).comp (e.symm : L →+* FractionRing Q.sliceChart.R), fun s => ?_⟩
  have h1 : e.symm (chartToFractionField Q s) = algebraMap Q.sliceChart.R (FractionRing Q.sliceChart.R) s := by
    rw [RingEquiv.symm_apply_eq]
    show chartToFractionField Q s = e1 (algebraMap Q.sliceChart.R (FractionRing Q.sliceChart.R) s)
    rw [IsFractionRing.lift_algebraMap]
  rw [RingHom.comp_apply, RingHom.coe_coe, h1, IsFractionRing.lift_algebraMap]

set_option maxHeartbeats 8000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem logDerivationTransport_eq_sum_restrictedFieldTransport {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (thj : Derivation k Q.sliceChart.R Q.sliceChart.R)
    (hthj : thj ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) (thuj : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hthuj : Q.IsMeromorphicContinuous thuj ∧ thuj (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ z : Q.sliceChart.R, thuj (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (thj z)))) :
    ∃ (N : ℕ) (c : Fin N → Q.ExtendedFractionField) (θi : Fin N → Derivation k E E) (δi : Fin N → Derivation k Q.sliceAmbient Q.sliceAmbient)
      (Ybu : Fin N → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField),
      (∀ i, θi i ∈ P.sliceTangentDerivations ∧ P.RestrictsToSlice Q.sliceMap (θi i) (δi i) ∧
        (Q.IsMeromorphicContinuous (Ybu i) ∧ Ybu i (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δi i (Q.galoisTwist.symm z))) x → Ybu i (Q.completionInclusion (Q.sliceCompletionMap z)) = x)) ∧
      thuj = ∑ i, c i • Ybu i := by
  classical
  obtain ⟨θ', hθ'F, hθ'⟩ := (Submodule.mem_inf.mp hthj).2
  obtain ⟨N, e, gη, hsum⟩ := Submodule.mem_span_set'.mp (extendedFoliation_le_span_conjDerivation Q hQ hθ'F)
  choose θi hθi δi hδi hη using fun i => (gη i).2
  choose Ybu hYbu using fun i => restrictedFieldTransportExists k Ω n ρ E D P Q hQ (θi i) (hθi i) (δi i) (hδi i)
  set L := IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) with hL
  obtain ⟨lam, hlam⟩ := exists_fractionField_lift_chartToCompletionFraction Q hQ
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Q.sliceAmbient)
    (LinearMap.ker_eq_bot.mpr (algebraMap L Q.sliceAmbient).injective)
  have hπL : ∀ ℓ : L, π (ℓ : Q.sliceAmbient) = ℓ := fun ℓ => LinearMap.congr_fun hπ ℓ
  have hπmul : ∀ (x : Q.sliceAmbient) (ℓ : L), π (x * ℓ) = ℓ * π x := by
    intro x ℓ
    rw [mul_comm, show (ℓ : Q.sliceAmbient) * x = ℓ • x from (Algebra.smul_def ℓ x).symm, LinearMap.map_smul, smul_eq_mul]
  have hηL : ∀ i, ∀ z : Q.sliceChart.R, conjDerivation Q.galoisTwist (δi i) z ∈ L := fun i z =>
    conjDerivation_mem_chartFractionField Q hQ (θi i) (hθi i) (δi i) (hδi i) z (IntermediateField.subset_adjoin k _ z.2)
  have hYv : ∀ i (z : Q.sliceChart.R), Ybu i (Q.completionInclusion (Q.sliceCompletionMap z)) = lam ⟨_, hηL i z⟩ := by
    intro i z
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_den_of_mem_adjoin Q.sliceChart.R (hηL i z)
    apply (hYbu i).2.2 z
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, ?_, ?_⟩
    · show conjDerivation Q.galoisTwist (δi i) z = a / b
      rw [eq_div_iff hb0]; exact hab
    · have e' : chartToFractionField Q ⟨a, ha⟩ = chartToFractionField Q ⟨b, hb⟩ * ⟨_, hηL i z⟩ :=
        Subtype.ext (by show a = b * conjDerivation Q.galoisTwist (δi i) z; rw [← hab]; ring)
      rw [← chartToCompletionFraction_apply, ← chartToCompletionFraction_apply, ← hlam, ← hlam, e', map_mul]
  refine ⟨N, fun i => lam (π (e i)), θi, δi, Ybu, fun i => ⟨hθi i, hδi i, hYbu i⟩, ?_⟩
  refine meromorphicDerivation_ext_of_chart_uth Q hQ thuj _ (hasCommonDenominator_of_isMeromorphicContinuous Q hthuj.1)
    (hasCommonDenominator_sum Finset.univ _ (fun i _ => (hasCommonDenominator_of_isMeromorphicContinuous Q (hYbu i).1).smul _)) (fun z => ?_) ?_
  · have hθz : θ' z = ∑ i, e i * conjDerivation Q.galoisTwist (δi i) z := by
      rw [← hsum, derivation_sum_apply]
      exact Finset.sum_congr rfl (fun i _ => by rw [Derivation.smul_apply, smul_eq_mul, hη i])
    have key : chartToFractionField Q (thj z) = ∑ i, π (e i) * ⟨_, hηL i z⟩ := by
      rw [← hπL (chartToFractionField Q (thj z)), chartToFractionField_coe, ← hθ' z, hθz, map_sum]
      exact Finset.sum_congr rfl (fun i _ => (hπmul (e i) ⟨_, hηL i z⟩).trans (mul_comm _ _))
    rw [hthuj.2.2 z, derivation_sum_apply, ← chartToCompletionFraction_apply, ← hlam, key, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Derivation.smul_apply, smul_eq_mul, hYv i z, map_mul])
  · rw [hthuj.2.1, derivation_sum_apply]
    exact (Finset.sum_eq_zero (fun i _ => by rw [Derivation.smul_apply, (hYbu i).2.1, smul_zero])).symm

set_option maxHeartbeats 8000000 in

theorem restrictedFieldTransport_mem_of_generators {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (h6 : SliceProperties k Ω)
    (Sp : Submodule Q.ExtendedFractionField (Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField))
    (hgen : ∀ θ ∈ P.sliceTangentDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart Q.completionMap θ θh → IsTransportedAlongCompletionIn Q Sp θh)
    (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations) (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ)
    (Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hYbu : Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x) : Ybu ∈ Sp := by
  obtain ⟨hP, hSl, hcmp, hVh, huth, -⟩ := postHolds_components Q hQ
  obtain ⟨-, h6'⟩ := h6 n ρ E D P hP hQ.2.1
  obtain ⟨-, -, -, h3all⟩ := h6' Q.sliceAmbient Q.sliceMap hSl
  obtain ⟨⟨-, h3a, -, -, -⟩, -⟩ := h3all Q.completionMap hcmp Q.completedDerivation hVh Q.completedSliceElement huth
  obtain ⟨Y, ⟨hYV, hYΦ⟩, -⟩ := h3a θs hθs
  obtain ⟨Z, hZS, hZm, hZe⟩ := isTransportedAlongCompletionIn_of_mem_span Q Sp _ (by rintro Y' ⟨θ', hθ', hY'⟩; exact hgen θ' hθ' Y' hY') Y hYV.1
  have hf := restrictedFieldTransport_apply_transport Q hQ θs hθs Y hYV hYΦ δ hδ Ybu hYbu
  have e := meromorphicDerivation_eq_zero_of_transport Q hQ (Ybu - Z) ((hasCommonDenominator_of_isMeromorphicContinuous Q hYbu.1).sub (hasCommonDenominator_of_isMeromorphicContinuous Q hZm))
    (fun f => by rw [Derivation.sub_apply, hf, hZe, sub_self])
  rw [sub_eq_zero.mp e]; exact hZS

end Foliation.AllRanks.Local.Slicing
