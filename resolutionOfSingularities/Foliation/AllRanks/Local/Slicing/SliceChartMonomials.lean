import Foliation.AllRanks.Local.Slicing.SliceChartSmallness
import Foliation.AllRanks.Local.Slicing.EnlargeWithRoots

universe u

open IsLocalRing MvPowerSeries Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Mon

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {C : RationalChart D}

theorem norm_eps_of_isUnit' (hC : C.IsChart) {w : C.R} (hw : IsUnit w) : ‖C.toAmbient w‖ = 1 :=
  le_antisymm (hC.norm_toAmbient_le_one w) (not_lt.mp (fun h => ((hC.not_isUnit_iff_norm_toAmbient_lt_one w).mpr h) hw))

theorem xp_ne_zero'' (hA : C.MonomialCondition) (j : Fin C.r) : ((C.monomialParam j : C.R) : E) ≠ 0 := by
  intro h0
  apply hA.2.2.2.1 j
  have : C.monomialParam j = 0 := Subtype.ext h0
  rw [this, map_zero]

theorem negLogNorm_mul {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  unfold addValReal; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]; ring

theorem negLogNorm_pow {a : Ω} (n : ℕ) : addValReal (a ^ n) = n * addValReal a := by
  unfold addValReal; rw [norm_pow, Real.log_pow]; ring

theorem negLogNorm_eq_zero_of_norm_eq_one {a : Ω} (ha : ‖a‖ = 1) : addValReal a = 0 := by
  unfold addValReal; rw [ha, Real.log_one, neg_zero]

theorem negLogNorm_eps_unit_mul_monomial (hC : C.IsChart) (hA : C.MonomialCondition) {z : E} (hz : z ∈ C.R) (w : C.R) (hw : IsUnit w)
    (β : Fin C.r → ℕ) (hzw : z = (w : E) * C.monomial β) : addValReal (C.toAmbient ⟨z, hz⟩) = ∑ j, (β j : ℝ) * C.valuationXPrime j := by
  have e : (⟨z, hz⟩ : C.R) = w * ∏ j, C.monomialParam j ^ β j := by
    apply Subtype.ext
    show z = _
    rw [hzw, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    simp [RationalChart.monomial]
  have hw0 : C.toAmbient w ≠ 0 := by
    intro h0; have := norm_eps_of_isUnit' hC hw; rw [h0, norm_zero] at this; exact zero_ne_one this
  rw [e, map_mul, map_prod]
  simp only [map_pow]
  rw [negLogNorm_mul hw0 (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hA.2.2.2.1 j))),
    negLogNorm_eq_zero_of_norm_eq_one (norm_eps_of_isUnit' hC hw), zero_add, negLogNorm_prod_pow _ (fun j => hA.2.2.2.1 j)]
  rfl

theorem valuationXPrime_sum_injective (hA : C.MonomialCondition) (d d' : Fin C.r → ℤ)
    (h : ∑ j, (d j : ℝ) * C.valuationXPrime j = ∑ j, (d' j : ℝ) * C.valuationXPrime j) : d = d' := by
  have hli := hA.2.2.2.2.2.1
  have h0 : ∑ j, (d j - d' j) • C.valuationXPrime j = 0 := by
    simp only [zsmul_eq_mul, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]; rw [h, sub_self]
  funext j
  have := Fintype.linearIndependent_iff.mp hli (fun j => d j - d' j) h0 j
  omega

theorem laurentMonomial_natCast (β : Fin C.r → ℕ) : C.laurentMonomial (fun j => (β j : ℤ)) = C.monomial β := by
  unfold RationalChart.laurentMonomial RationalChart.monomial
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [zpow_natCast]

theorem laurentMonomial_sub_eq_div (hA : C.MonomialCondition) (a b : Fin C.r → ℤ) : C.laurentMonomial (a - b) = C.laurentMonomial a / C.laurentMonomial b := by
  unfold RationalChart.laurentMonomial
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Pi.sub_apply, zpow_sub₀ (xp_ne_zero'' hA j)]

theorem laurentMonomial_pow' (c : Fin C.r → ℤ) (N : ℕ) : C.laurentMonomial c ^ N = C.laurentMonomial (fun j => (N : ℤ) * c j) := by
  unfold RationalChart.laurentMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem laurentMonomial_ne_zero_of_monomialCondition (hA : C.MonomialCondition) (c : Fin C.r → ℤ) : C.laurentMonomial c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (xp_ne_zero'' hA j))

theorem exists_unit_laurentMonomial_of_pow_eq_div (hC : C.IsChart) (hA : C.MonomialCondition) {z : E} {N : ℕ} {a b : E} (ha : a ∈ C.R) (hb : b ∈ C.R)
    (hUa : C.IsUnitMulMonomial a) (hUb : C.IsUnitMulMonomial b) (hz : z ^ N = a / b) (c : Fin C.r → ℤ)
    (hv : addValReal (C.toAmbient ⟨a, ha⟩) - addValReal (C.toAmbient ⟨b, hb⟩) = N * ∑ j, (c j : ℝ) * C.valuationXPrime j) :
    ∃ w : E, IsUnitIn C.R w ∧ z ^ N = w * C.laurentMonomial c ^ N := by
  obtain ⟨wa, hwa, βa, rfl⟩ := hUa
  obtain ⟨wb, hwb, βb, rfl⟩ := hUb
  rw [negLogNorm_eps_unit_mul_monomial hC hA ha wa hwa βa rfl, negLogNorm_eps_unit_mul_monomial hC hA hb wb hwb βb rfl] at hv
  have hd : (fun j => (βa j : ℤ) - βb j) = fun j => (N : ℤ) * c j := by
    apply valuationXPrime_sum_injective hA
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, _root_.mul_assoc, ← Finset.mul_sum]
    exact hv
  have hwb0 : (wb : E) ≠ 0 := by
    intro h0; have : wb = 0 := Subtype.ext h0; rw [this] at hwb; exact not_isUnit_zero hwb
  have hwa0 : (wa : E) ≠ 0 := by
    intro h0; have : wa = 0 := Subtype.ext h0; rw [this] at hwa; exact not_isUnit_zero hwa
  refine ⟨(wa : E) / wb, ⟨?_, div_ne_zero hwa0 hwb0, ?_⟩, ?_⟩
  · rw [div_eq_mul_inv]
    have : ((wb : E))⁻¹ = ((↑hwb.unit⁻¹ : C.R) : E) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hwb0, ← Subalgebra.coe_mul, hwb.val_inv_mul]; rfl
    rw [this]; exact C.R.mul_mem wa.2 (↑hwb.unit⁻¹ : C.R).2
  · rw [inv_div, div_eq_mul_inv]
    have : ((wa : E))⁻¹ = ((↑hwa.unit⁻¹ : C.R) : E) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hwa0, ← Subalgebra.coe_mul, hwa.val_inv_mul]; rfl
    rw [this]; exact C.R.mul_mem wb.2 (↑hwa.unit⁻¹ : C.R).2
  · rw [hz, laurentMonomial_pow', ← hd, ← laurentMonomial_natCast, ← laurentMonomial_natCast, show (fun j => (βa j : ℤ) - βb j) =
      (fun j => (βa j : ℤ)) - (fun j => (βb j : ℤ)) from rfl, laurentMonomial_sub_eq_div hA]
    field_simp

end Mon

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceChartMonomialClause : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH.IsOfRationalType → CH.IsFreeStronglyGood →
    ∃ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅),
      IsFiniteResidueEnlargement CH CH₂ ∧ CH₂.IsOfRationalType ∧ CH₂.IsFreeStronglyGood ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₂.monomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, ups i = (w : EH) * CH₂.laurentMonomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₂.laurentMonomial b * CH₂.boundaryParam i)

theorem sliceChartMonomialClause_of_isFiniteResidueEnlargement {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (qA : Ideal (P.sliceAffineRing jH)) (G n' : Fin D.numBoundary → EH) (ρH : P.sliceAffineRing jH →ₐ[k] Ω)
    (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (Div : Finset (P.sliceAffineRing jH)) (ups : Fin D.numBoundary → EH)
    (CH₂ CH₃ : RationalChart (P.sliceData jH qA G n' ρH MonH PosH Div))
    (hE : IsFiniteResidueEnlargement CH₂ CH₃)
    (h1 : (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₂.monomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, ups i = (w : EH) * CH₂.laurentMonomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₂.laurentMonomial b * CH₂.boundaryParam i)) :
    (∀ i, ∃ w : CH₃.R, IsUnit w ∧ ∃ b : Fin CH₃.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₃.monomial b) ∧
      (∀ i, ∃ w : CH₃.R, IsUnit w ∧ ∃ b : Fin CH₃.r → ℤ, ups i = (w : EH) * CH₃.laurentMonomial b) ∧
      (∀ i, ∃ w : CH₃.R, IsUnit w ∧ ∃ b : Fin CH₃.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₃.laurentMonomial b * CH₃.boundaryParam i) := by
  obtain ⟨κ₃, R₃, hR, eps₃, rfl, -, -⟩ := hE
  obtain ⟨ha, hb, hc⟩ := h1
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨w, hw, b, hb1, hz⟩ := ha i
    exact ⟨Subalgebra.inclusion hR w, hw.map _, b, hb1, hz⟩
  · obtain ⟨w, hw, b, hz⟩ := hb i
    exact ⟨Subalgebra.inclusion hR w, hw.map _, b, hz⟩
  · obtain ⟨w, hw, b, hz⟩ := hc i
    exact ⟨Subalgebra.inclusion hR w, hw.map _, b, hz⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
open Slicing in

theorem sliceChartMonomialClause_of_enlargeWithRoots (hEnl : ExistsEnlargementWithRoots k Ω) : SliceChartMonomialClause k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal
    hConv CH hRat hGGH
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have hCH : CH.IsChart := hRat.1
  have hACH : CH.MonomialCondition := hRat.2.1
  have hN1 : 0 < P.gradingExponent := hR1.1
  have hchar : CharZero P.chart.κ := charZero_coefficientField
  have he0 : 0 < e := hMP.2.2.2.2.2.2.2.2.1
  have hρ0 : ∀ b ∈ MonH, ρH b ≠ 0 := fun b hb h0 => hMP.1 b hb ((hHO.2.1 b).mpr (h0 ▸ hHO.2.2.1 b))
  have hval : ∀ a : P.sliceAffineRing jH, CH.toAmbient ⟨a, hCH.A_subset_R a⟩ = ρH a := fun a => hCH.toAmbient_A a _

  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨-, h4⟩ := h5.2.2.2 cmp hcmp
  obtain ⟨⟨hΦadd, hΦmul, hΦone, -, -, -, -, hΦzero, -, -⟩, -, hlog, -⟩ := h4 Vh hVh uth huth
  have hΦpowN : ∀ (f : ChartCompletion P.chart) (m : ℕ), completionFlow Vh uth (f ^ m) = completionFlow Vh uth f ^ m := by
    intro f m
    induction m with
    | zero => rw [pow_zero, pow_zero, hΦone]
    | succ m ih => rw [pow_succ, hΦmul, ih, pow_succ]
  obtain ⟨hk, hHL, hy, hspan, -⟩ := hS.isOfRationalType.1.isHenselizationAtOrigin
  haveI := hHL
  obtain ⟨w, ⟨hwR, -, -⟩, hw⟩ := hSlE.2.2.1
  have hutR : P.sliceElement ∈ P.chart.R := by
    rw [show P.sliceElement = w * ((P.chart.u P.sliceCoordinate : P.chart.R) : E) from hw]; exact P.chart.R.mul_mem hwR (P.chart.u P.sliceCoordinate).2
  obtain ⟨hut', huthe⟩ := huth
  have huthe' : cmp ⟨P.sliceElement, hutR⟩ = uth := huthe

  have hepsh1 : ∀ f, ‖epsh f‖ ≤ 1 := by
    intro f
    obtain ⟨N, hN⟩ := hepsh.2 1 one_pos
    have hm : f - cmp (truncationEval P.chart hk N f) ∈ chartCompletionMaxIdeal P.chart ^ N := by
      rw [isCompletionMap_map_truncationEval hcmp hk]
      have := CodimOne.PowerSeries.sub_truncTotal_mem_pow N f
      rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
    have h1 := hN _ hm
    have h2 : ‖epsh (cmp (truncationEval P.chart hk N f))‖ ≤ 1 := by rw [hepsh.1]; exact hS.isOfRationalType.1.norm_toAmbient_le_one _
    calc ‖epsh f‖ = ‖epsh (f - cmp (truncationEval P.chart hk N f)) + epsh (cmp (truncationEval P.chart hk N f))‖ := by
          rw [← map_add, sub_add_cancel]
      _ ≤ max ‖epsh (f - cmp (truncationEval P.chart hk N f))‖ ‖epsh (cmp (truncationEval P.chart hk N f))‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le h1.le h2
  have hu1 : ‖epsh uth‖ < 1 :=
    lt_of_lt_of_le hMP.2.2.2.2.2.2.2.2.2.1 (Real.exp_le_one_iff.mpr (by linarith))
  have hunit1 : ∀ U : ChartCompletion P.chart, IsUnit U → ‖epsh U‖ = 1 := by
    intro U hU
    obtain ⟨V, hV⟩ := hU.exists_right_inv
    have h3 := congrArg (fun x => ‖epsh x‖) hV
    simp only [map_mul, map_one, norm_mul, norm_one] at h3
    have h1 := hepsh1 U; have h2 := hepsh1 V
    nlinarith [norm_nonneg (epsh U), norm_nonneg (epsh V)]
  have hAC : P.chart.MonomialCondition := hS.isOfRationalType.2.1

  have V1 : ∀ (i : Fin P.chart.r) (a b : P.sliceAffineRing jH), a ∈ MonH → b ∈ MonH → (b : EH) ≠ 0 →
      P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent = (a : EH) / b → addValReal (ρH a) - addValReal (ρH b) = P.gradingExponent * P.chart.valuationXPrime i := by
    intro i a b ha hb hb0 hab
    have hx : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ P.chart.R := P.chart.R.mul_mem (hR1R.1 _) (P.chart.monomialParam i).2
    have hzb : P.sliceScaledBoundary jH (.inl i) = jH ⟨_, hx⟩ := by unfold SliceChoices.sliceScaledBoundary SliceChoices.sliceMapExtendByZero; rw [dif_pos hx]
    obtain ⟨za, hza, hρa⟩ := hHO.2.2.1 a
    obtain ⟨zb', hzb', hρb⟩ := hHO.2.2.1 b
    have hj : jH (za - ⟨_, hx⟩ ^ P.gradingExponent * zb') = 0 := by
      rw [map_sub, map_mul, map_pow, hza, hzb', ← hzb, hab]; field_simp; ring
    obtain ⟨w', hw'R, hw'⟩ := (hSl.2.1 _).mp hj
    have e1 : za = ⟨_, hx⟩ ^ P.gradingExponent * zb' + ⟨P.sliceElement, hutR⟩ * ⟨w', hw'R⟩ := by
      apply Subtype.ext
      have := hw'
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at this
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      linear_combination this
    have hΦa : completionFlow Vh uth (cmp za) = completionFlow Vh uth (cmp ⟨_, hx⟩) ^ P.gradingExponent * completionFlow Vh uth (cmp zb') := by
      have e2 : cmp za = cmp ⟨_, hx⟩ ^ P.gradingExponent * cmp zb' + uth * cmp ⟨w', hw'R⟩ := by
        rw [e1, map_add, map_mul, map_pow, map_mul, huthe']
      rw [e2, hΦadd, hΦmul, hΦmul, hΦpowN, (hΦzero uth).mpr (Ideal.mem_span_singleton_self _), MulZeroClass.zero_mul, add_zero]
    have hρ : ρH a = epsh (completionFlow Vh uth (cmp ⟨_, hx⟩)) ^ P.gradingExponent * ρH b := by
      rw [← hρa, ← hρb, hΦa, map_mul, map_pow]
    have hE0 : epsh (completionFlow Vh uth (cmp ⟨_, hx⟩)) ≠ 0 := by
      intro h0; rw [h0, zero_pow hN1.ne', MulZeroClass.zero_mul] at hρ; exact hρ0 a ha hρ
    have hvE : addValReal (epsh (completionFlow Vh uth (cmp ⟨_, hx⟩))) = P.chart.valuationXPrime i := by

      have hepR : P.boundaryScale (.inl i) ∈ P.chart.R := hR1R.1 _
      obtain ⟨hepO, hep0, hepinv⟩ := hR1.2.2.2.1 (.inl i)
      have hmp : 0 < P.chart.chartRootOrder := hAC.2.1
      have hne : P.boundaryScale (.inl i) ≠ 0 := by intro h0; rw [h0, zero_pow hmp.ne'] at hep0; exact hep0 rfl
      have hinvR : (P.boundaryScale (.inl i))⁻¹ ∈ P.chart.R := by
        have h1 : (P.boundaryScale (.inl i))⁻¹ = P.boundaryScale (.inl i) ^ (P.chart.chartRootOrder - 1) * (P.boundaryScale (.inl i) ^ P.chart.chartRootOrder)⁻¹ := by
          rw [← pow_sub_one_mul hmp.ne', mul_inv, ← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), _root_.one_mul]
        rw [h1]
        exact P.chart.R.mul_mem (P.chart.R.pow_mem hepR _) ((mem_chartRing_inf_field_iff.mp hepinv).1)
      have hepU : IsUnit (⟨_, hepR⟩ : P.chart.R) := by
        refine IsUnit.of_mul_eq_one (⟨_, hinvR⟩ : P.chart.R) (Subtype.ext ?_)
        show P.boundaryScale (.inl i) * (P.boundaryScale (.inl i))⁻¹ = 1
        exact mul_inv_cancel₀ hne
      have hΦU : IsUnit (completionFlow Vh uth (cmp ⟨_, hepR⟩)) := by
        obtain ⟨V', hV'⟩ := (hepU.map cmp).exists_right_inv
        exact IsUnit.of_mul_eq_one (completionFlow Vh uth V') (by rw [← hΦmul, hV', hΦone])
      have hxe : (⟨_, hx⟩ : P.chart.R) = ⟨_, hepR⟩ * P.chart.monomialParam i := Subtype.ext rfl
      obtain ⟨w0, hw0U, hw01, hΦX⟩ := hlog (.inl i) (Or.inl rfl)
      have hcx : cmp (P.chart.monomialParam i) = X (.inl i) := hcmp.2 (.inl i)
      have hEe : epsh (completionFlow Vh uth (cmp ⟨_, hx⟩)) =
          epsh (completionFlow Vh uth (cmp ⟨_, hepR⟩)) * epsh w0 * P.chart.toAmbient (P.chart.monomialParam i) := by
        rw [hxe, map_mul, hΦmul, hcx, hΦX, map_mul, map_mul, ← hcx, hepsh.1]; ring
      have hw0n : ‖epsh w0‖ = 1 := by
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hw01
        have e2 : w0 = 1 + t * uth := by rw [ht]; ring
        have hlt : ‖epsh (t * uth)‖ < 1 := by
          rw [map_mul, norm_mul]
          calc ‖epsh t‖ * ‖epsh uth‖ ≤ 1 * ‖epsh uth‖ := mul_le_mul_of_nonneg_right (hepsh1 t) (norm_nonneg _)
            _ < 1 := by rw [_root_.one_mul]; exact hu1
        rw [e2, map_add, map_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_one]; exact hlt.ne'), norm_one]
        exact max_eq_left hlt.le
      have hU1 := hunit1 _ hΦU
      have hne1 : epsh (completionFlow Vh uth (cmp ⟨_, hepR⟩)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hU1; exact zero_ne_one hU1
      have hne2 : epsh w0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hw0n; exact zero_ne_one hw0n
      rw [hEe, negLogNorm_mul (mul_ne_zero hne1 hne2) (hAC.2.2.2.1 i), negLogNorm_mul hne1 hne2, negLogNorm_eq_zero_of_norm_eq_one hU1,
        negLogNorm_eq_zero_of_norm_eq_one hw0n, zero_add, zero_add]
      rfl
    rw [hρ, negLogNorm_mul (pow_ne_zero _ hE0) (hρ0 b hb), negLogNorm_pow, hvE]; ring

  have F1 : ∀ i, ∃ w : EH, IsUnitIn CH.R w ∧ ∃ c : Fin CH.r → ℕ, (∀ j, 1 ≤ c j) ∧
      P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent = w * CH.monomial c ^ P.gradingExponent := by
    intro i
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hMP.2.2.1 i
    obtain ⟨c, hc1, hc⟩ := hACH.2.2.2.2.2.2.1 _ (hMP.2.2.2.2.1 i)
    obtain ⟨w, hwU, hw⟩ := exists_unit_laurentMonomial_of_pow_eq_div hCH hACH (hCH.A_subset_R a) (hCH.A_subset_R b) (hACH.2.2.2.2.2.2.2.1 a ha)
      (hACH.2.2.2.2.2.2.2.1 b hb) hab c (by rw [hval, hval, V1 i a b ha hb hb0 hab, hc])
    refine ⟨w, hwU, fun j => (c j).toNat, fun j => by show 1 ≤ (c j).toNat; have := hc1 j; omega, ?_⟩
    have hcc : (fun j => (((c j).toNat : ℕ) : ℤ)) = c :=
      funext (fun j => Int.toNat_of_nonneg (by have := hc1 j; omega))
    rw [hw, ← laurentMonomial_natCast, hcc]

  have F2 : ∀ i, ∃ w : EH, IsUnitIn CH.R w ∧ ∃ b : Fin CH.r → ℤ, ups i ^ P.gradingExponent = w * CH.laurentMonomial b ^ P.gradingExponent := by
    intro i
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hMP.2.1 i
    have hv : ∃ c : Fin CH.r → ℤ, addValReal (ρH a) - addValReal (ρH b) = P.gradingExponent * ∑ j, (c j : ℝ) * CH.valuationXPrime j := by
      by_cases h0 : addValReal (ρH a) - addValReal (ρH b) = 0
      · exact ⟨0, by simp [h0]⟩
      · have hpos := hMP.2.2.2.2.2.1 i a ha b hb hb0 hab h0
        obtain ⟨c, -, hc⟩ := hACH.2.2.2.2.2.2.1 _ hpos
        have hN : (P.gradingExponent : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN1.ne'
        have habs : |addValReal (ρH a) - addValReal (ρH b)| = P.gradingExponent * ∑ j, (c j : ℝ) * CH.valuationXPrime j := by
          rw [← hc]; field_simp
        rcases abs_cases (addValReal (ρH a) - addValReal (ρH b)) with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨c, by rw [← habs, h1]⟩
        · refine ⟨-c, ?_⟩
          have : addValReal (ρH a) - addValReal (ρH b) = -|addValReal (ρH a) - addValReal (ρH b)| := by rw [h1]; ring
          rw [this, habs]
          simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    obtain ⟨c, hc⟩ := hv
    obtain ⟨w, hwU, hw⟩ := exists_unit_laurentMonomial_of_pow_eq_div hCH hACH (hCH.A_subset_R a) (hCH.A_subset_R b) (hACH.2.2.2.2.2.2.2.1 a ha)
      (hACH.2.2.2.2.2.2.2.1 b hb) hab c (by rw [hval, hval, hc])
    exact ⟨w, hwU, c, hw⟩

  choose wA hwA cA hcA1 hcA using F1
  choose wB hwB bB hbB using F2
  classical
  let s : Finset EH := Finset.univ.image wA ∪ Finset.univ.image wB
  have hs : ∀ x ∈ s, IsUnitIn CH.R x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h; exact hwA i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h; exact hwB i
  obtain ⟨CH₂, hE, hRat₂, hGG₂, hroots⟩ := hEnl EH _ (n - 1) (ρ - 1) hVal hConv CH hRat hGGH P.gradingExponent hN1 s hs
  refine ⟨CH₂, hE, hRat₂, hGG₂, ?_⟩
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, -, -⟩ := hE
  have hroot : ∀ x ∈ s, ∀ (z Xm : EH), Xm ≠ 0 → z ^ P.gradingExponent = x * Xm ^ P.gradingExponent →
      ∃ t : R₂, IsUnit t ∧ z = (t : EH) * Xm := by
    intro x hx z Xm hX hz
    have hxR := hs x hx
    have hmem : z / Xm ∈ R₂ := hroots x hx (z / Xm) (by rw [div_pow, hz]; field_simp)
    refine ⟨⟨z / Xm, hmem⟩, ?_, by show z = z / Xm * Xm; field_simp⟩
    rw [← isUnit_pow_iff hN1.ne']
    have hxU : IsUnit (⟨x, hR hxR.1⟩ : R₂) := by
      refine IsUnit.of_mul_eq_one (⟨x⁻¹, hR hxR.2.2⟩ : R₂) (Subtype.ext ?_)
      show x * x⁻¹ = 1
      exact mul_inv_cancel₀ hxR.2.1
    have e1 : (⟨z / Xm, hmem⟩ : R₂) ^ P.gradingExponent = ⟨x, hR hxR.1⟩ := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show (z / Xm) ^ P.gradingExponent = x
      rw [div_pow, hz]; field_simp
    rw [e1]; exact hxU
  have hups : ∀ i, ∃ t : R₂, IsUnit t ∧ ups i = (t : EH) * CH.laurentMonomial (bB i) := fun i =>
    hroot (wB i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) _ _
      (laurentMonomial_ne_zero_of_monomialCondition hACH _) (hbB i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨t, ht, hz⟩ := hroot (wA i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) _ _
      (by rw [← laurentMonomial_natCast]; exact laurentMonomial_ne_zero_of_monomialCondition hACH _) (hcA i)
    exact ⟨t, ht, cA i, hcA1 i, hz⟩
  · obtain ⟨t, ht, hz⟩ := hups i
    exact ⟨t, ht, bB i, hz⟩
  · obtain ⟨t, ht, hz⟩ := hups i
    have ht0 : (t : EH) ≠ 0 := by
      intro h0; have : t = 0 := Subtype.ext h0; rw [this] at ht; exact not_isUnit_zero ht
    have hups0 : ups i ≠ 0 := by rw [hz]; exact mul_ne_zero ht0 (laurentMonomial_ne_zero_of_monomialCondition hACH _)
    have hti : ((↑ht.unit⁻¹ : R₂) : EH) = (t : EH)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Subalgebra.coe_mul, ht.val_inv_mul]; rfl
    refine ⟨((ht.unit⁻¹ : R₂ˣ) : R₂), ht.unit⁻¹.isUnit, CH.boundaryExponent i - bB i, ?_⟩
    have hn := hHO.2.2.2.1 i
    have hnC : n' i = ((CH.boundaryParam i : CH.R) : EH) * CH.laurentMonomial (CH.boundaryExponent i) := hACH.2.2.2.2.2.2.2.2.2 i
    rw [hti]
    show P.sliceScaledBoundary jH (.inr i) = (t : EH)⁻¹ * CH.laurentMonomial (CH.boundaryExponent i - bB i) * ((CH.boundaryParam i : CH.R) : EH)
    rw [laurentMonomial_sub_eq_div hACH]
    have : P.sliceScaledBoundary jH (.inr i) = n' i / ups i := by rw [hn]; field_simp
    rw [this, hnC, hz]
    field_simp [laurentMonomial_ne_zero_of_monomialCondition hACH (bB i)]

end Foliation.AllRanks.Local.Slicing
