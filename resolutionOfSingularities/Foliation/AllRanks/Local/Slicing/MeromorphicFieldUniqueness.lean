import Foliation.AllRanks.Local.Slicing.FieldTransportExists
import Foliation.AllRanks.Local.Slicing.SliceEquationLemmas
import Foliation.AllRanks.Local.Slicing.FirstGrading

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Poly

variable {k EH : Type u} [Field k] [Field EH] [Algebra k EH]

theorem exists_polynomial_coeffs_mem_of_isAlgebraic (K0 : IntermediateField k EH) (O0 R : Subalgebra k EH) (hOR : O0 ≤ R) (z : R)
    (hz : IsAlgebraic K0 (z : EH))
    (hden : ∀ p : Polynomial K0, ∃ d ∈ O0, d ≠ 0 ∧ ∀ i, d * (p.coeff i : EH) ∈ O0) :
    ∃ q : Polynomial R, q ≠ 0 ∧ q.eval z = 0 ∧ ∀ i, ((q.coeff i : R) : EH) ∈ O0 := by
  classical
  have hint : IsIntegral K0 (z : EH) := hz.isIntegral
  set p := minpoly K0 (z : EH) with hp
  have hpz : Polynomial.aeval (z : EH) p = 0 := minpoly.aeval _ _
  have hmon : p.Monic := minpoly.monic hint
  obtain ⟨d, hdO, hd0, hcO⟩ := hden p
  set N := p.natDegree
  let c : ℕ → R := fun i => ⟨d * (p.coeff i : EH), hOR (hcO i)⟩
  set q : Polynomial R := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (c i) with hq
  have hcE : ∀ i, ((c i : R) : EH) = d * (p.coeff i : EH) := fun i => rfl
  have hqc : ∀ i, q.coeff i = c i := by
    intro i
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)
      apply Subtype.ext
      rw [hcE, this]
      simp
  have hmap : q.map (R.val : R →+* EH) = Polynomial.C d * p.map (algebraMap K0 EH) := by
    ext i
    rw [Polynomial.coeff_map, hqc, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    exact hcE i
  refine ⟨q, fun h0 => ?_, ?_, fun i => ?_⟩
  · have h1 := congrArg (fun q : Polynomial R => q.map (R.val : R →+* EH)) h0
    simp only [Polynomial.map_zero] at h1
    rw [hmap] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hd0 (Polynomial.C_eq_zero.mp h2)
    · exact hmon.ne_zero (Polynomial.map_eq_zero_iff (algebraMap K0 EH).injective |>.mp h2)
  · apply Subtype.ext
    have e1 : ((q.eval z : R) : EH) = (q.map (R.val : R →+* EH)).eval (z : EH) := by
      rw [Polynomial.eval_map]; exact (Polynomial.eval₂_hom (R.val : R →+* EH) z).symm
    have e2 : (p.map (algebraMap K0 EH)).eval (z : EH) = 0 := by
      rw [Polynomial.eval_map_algebraMap]; exact hpz
    rw [e1, hmap, Polynomial.eval_mul, Polynomial.eval_C, e2, MulZeroClass.mul_zero]
    rfl
  · rw [hqc, hcE]; exact hcO i

end Poly

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable def chartToCompletionFraction : Q.sliceChart.R →+* Q.ExtendedFractionField := (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (Q.completionInclusion.comp Q.sliceCompletionMap)

theorem chartToCompletionFraction_apply (z : Q.sliceChart.R) : chartToCompletionFraction Q z = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap z)) := rfl

theorem chartToCompletionFraction_injective {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) : Function.Injective (chartToCompletionFraction Q) := by
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  exact (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp
      ((injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH))

set_option maxHeartbeats 2000000 in

theorem meromorphicDerivation_eq_zero_of_chart_uth {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (Dd : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hD : HasCommonDenominator Dd)
    (h1 : ∀ z : Q.sliceChart.R, Dd (Q.completionInclusion (Q.sliceCompletionMap z)) = 0) (h2 : Dd (Q.βb Q.completedSliceElement) = 0) : Dd = 0 := by
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, hβu⟩ := postHolds_components Q hQ
  have hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R := hRat.1.isHenselizationAtOrigin.1
  have hinj : Function.Injective (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hC : ∀ a : Q.sliceChart.κ, Dd (MvPowerSeries.C a) = 0 := by
    intro a
    have e : (MvPowerSeries.C a : SliceCompletionWithVariable Q.sliceChart) = Q.completionInclusion (Q.sliceCompletionMap ⟨(a : Q.sliceAmbient), hk _ a.2⟩) := by
      rw [hcmpH.1 a (hk _ a.2), hincl.2.1]
    rw [e]; exact h1 _
  have hXs : ∀ v, Dd (MvPowerSeries.X (some v)) = 0 := by
    intro v
    rw [← hincl.1 v, ← hcmpH.2 v]; exact h1 _
  have hXn : Dd (MvPowerSeries.X none) = 0 := by
    have hm0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))) ≠ 0 := fun h =>
      incl_sliceScaleMonomial_ne_zero Q hcmpH hincl (hinj (by rw [h, map_zero]))
    rw [hβu, Derivation.leibniz, h1, smul_zero, add_zero, Algebra.smul_def] at h2
    exact (mul_eq_zero.mp h2).resolve_left hm0
  obtain ⟨G, hG, hGD⟩ := hD
  refine mvPowerSeries_derivation_eq_zero_of_dense Dd G hG hGD
    (Set.range (fun p : MvPolynomial (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ => (p : MvPowerSeries (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)))
    ?_ ?_
  · intro f M
    refine ⟨(truncTotal M f : MvPowerSeries (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ), ⟨_, rfl⟩, ?_⟩
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow M f
    rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => dsimp only; rw [MvPolynomial.coe_C]; exact hC a
    | add p q hp hq => dsimp only at hp hq ⊢; rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p v hp =>
      dsimp only at hp ⊢
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, hp]
      cases v with
      | none => rw [hXn, smul_zero, smul_zero, add_zero]
      | some v => rw [hXs v, smul_zero, smul_zero, add_zero]

theorem meromorphicDerivation_ext_of_chart_uth {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (D1 D2 : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (h1 : HasCommonDenominator D1)
    (h2 : HasCommonDenominator D2) (hz : ∀ z : Q.sliceChart.R, D1 (Q.completionInclusion (Q.sliceCompletionMap z)) = D2 (Q.completionInclusion (Q.sliceCompletionMap z)))
    (hu : D1 (Q.βb Q.completedSliceElement) = D2 (Q.βb Q.completedSliceElement)) : D1 = D2 :=
  sub_eq_zero.mp (meromorphicDerivation_eq_zero_of_chart_uth Q hQ (D1 - D2) (h1.sub h2)
    (fun z => by rw [Derivation.sub_apply, hz z, sub_self]) (by rw [Derivation.sub_apply, hu, sub_self]))

set_option maxHeartbeats 2000000 in

theorem meromorphicDerivation_eq_zero_of_transport {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (Dd : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hD : HasCommonDenominator Dd)
    (hβ : ∀ f, Dd (Q.βb f) = 0) : Dd = 0 := by
  obtain ⟨-, hSl, -, -, -, hPsi, -, -, -, -, hβΦ, -⟩ := postHolds_components Q hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := id hQ
  have hgK : ∀ x ∈ P.sliceField Q.sliceMap, Q.galoisTwist x = x := fun x hx => Q.galoisTwist.commutes ⟨x, hx⟩
  have hOK : ∀ x ∈ P.sliceBaseRing Q.sliceMap, x ∈ P.sliceField Q.sliceMap := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hOR : P.sliceBaseRing Q.sliceMap ≤ Q.sliceChart.R := fun x hx => by
    have := (h17 x (sliceLocalRing_le_sliceStrictLocalRing P Q.sliceMap hx)).1
    rwa [hgK x (hOK x hx)] at this
  have hO : ∀ w : Q.sliceChart.R, (w : Q.sliceAmbient) ∈ P.sliceBaseRing Q.sliceMap → Dd (Q.completionInclusion (Q.sliceCompletionMap w)) = 0 := by
    intro w hw
    obtain ⟨z, -, hzw⟩ := Subalgebra.mem_map.mp hw
    have hw' : Q.sliceMap z ∈ P.sliceBaseRing Q.sliceMap := by rw [hzw]; exact hw
    have hmem : Q.sliceMap z ∈ P.sliceScaledNormalization Q.sliceMap := sliceLocalRing_le_sliceStrictLocalRing P Q.sliceMap hw'
    have e1 : (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ : Q.sliceAmbient) = Q.galoisTwist (Q.sliceMap z) := hPsi.2.1 _ hmem
    have e2 : Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ = w :=
      Subtype.ext (by rw [e1, hgK _ (hOK _ hw'), hzw])
    rw [← e2, ← hβΦ z]; exact hβ _
  have hRD : IsDomain Q.sliceChart.R := inferInstance
  have hRC : CharZero Q.sliceChart.R := charZero_of_injective_algebraMap (algebraMap k Q.sliceChart.R).injective
  have hT : IsTwistedDerivation (chartToCompletionFraction Q) (fun w => Dd (Q.completionInclusion (Q.sliceCompletionMap w))) :=
    ⟨fun x y => by simp only [map_add],
     fun x y => by simp only [map_mul, Derivation.leibniz, Algebra.smul_def, chartToCompletionFraction_apply]⟩
  have hT0 : IsTwistedDerivation (chartToCompletionFraction Q) (fun _ : Q.sliceChart.R => (0 : Q.ExtendedFractionField)) := ⟨fun x y => by simp, fun x y => by simp⟩
  have h1 : ∀ w : Q.sliceChart.R, Dd (Q.completionInclusion (Q.sliceCompletionMap w)) = 0 := by
    intro w
    obtain ⟨q, hq0, hqw, hqc⟩ := exists_polynomial_coeffs_mem_of_isAlgebraic (P.sliceField Q.sliceMap) (P.sliceBaseRing Q.sliceMap) Q.sliceChart.R hOR w (hSl.2.2.isAlgebraic _)
      (exists_den_polynomial_sliceField P Q.sliceMap)
    exact twistedDerivation_eq_of_isAlgebraic (chartToCompletionFraction_injective Q hQ) hT hT0 w q hq0 hqw (fun i => hO _ (hqc i))
  exact meromorphicDerivation_eq_zero_of_chart_uth Q hQ Dd hD h1 (hβ _)

end Foliation.AllRanks.Local.Slicing
