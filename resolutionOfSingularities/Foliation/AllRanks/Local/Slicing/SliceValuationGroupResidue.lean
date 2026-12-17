import Foliation.AllRanks.Local.Slicing.ResidueFieldImage

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (hyx : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx]; exact hyx.ne'), hx,
    max_eq_left (by rw [← hx] at hyx ⊢; exact hyx.le)]

theorem sliceValuation_of_sliceFlow_of_sliceFoliation (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) : SliceValuationNontrivial k Ω := by
  intro n ρ E _ _ D P EH _ _ jH cmp Vh uth epsh qA ρH hC hQ
  classical
  obtain ⟨hP, hGG', hS, hcmp, hVh, huth, heps⟩ := hC
  obtain ⟨hqp, hq, hrel⟩ := hQ
  have hP' := hP
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, -, -, hsub, hfix, -, hker, -⟩, -, hiii, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c := by
    intro c
    have e0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) = 0 := P.normalizedDerivation.map_algebraMap c
    have h0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) ∈ P.chart.R := e0 ▸ P.chart.R.zero_mem
    have hV0 : Vh (cmp (algebraMap k P.chart.R c)) = 0 := by
      rw [hVh _ h0]
      have : (⟨P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E), h0⟩ : P.chart.R) = 0 := Subtype.ext e0
      rw [this, _root_.map_zero]
    rw [hfix _ hV0, heps.1]
    exact P.chart.toAmbient.commutes c
  let f := twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk
  have hfapp : ∀ z, f z = epsh (completionFlow Vh uth (cmp z)) := fun z => rfl
  have hf : ∀ z, jH z = 0 → f z = 0 := by
    intro z hz
    rw [hfapp, (hker z).mpr ((hS.2.1 z).mp hz), _root_.map_zero]
  have hρf : ∀ (a : P.sliceAffineRing jH) (z : P.chart.R), jH z = a → ρH a = f z := by
    intro a z hz
    obtain ⟨z0, hz0, he⟩ := hrel a
    have h1 := hf (z - z0) (by rw [_root_.map_sub, hz, hz0, sub_self])
    rw [_root_.map_sub, sub_eq_zero] at h1
    rw [← he, ← hfapp, h1]
  have hch := hSH.isOfRationalType.1
  have hfle : ∀ z, ‖f z‖ ≤ 1 := fun z => norm_epsh_le_one P hch cmp hcmp epsh heps _

  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨M, hMp, hMiff, hOH⟩, -, -⟩, -⟩ :=
    (h6 n ρ E D P hP' hGG').2 EH jH hS
  have hAO : ∀ a : P.sliceAffineRing jH, (a : EH) ∈ P.sliceBaseRing jH := fun a => by rw [hOH]; exact mem_localizationAt_of_mem _ hMp a
  have hOR : ∀ w ∈ P.sliceBaseRing jH, w ∈ jH.range := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Subalgebra.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hAR : ∀ a : P.sliceAffineRing jH, ∃ z, jH z = (a : EH) := fun a => hOR _ (hAO a)
  have hqM : ∀ b : P.sliceAffineRing jH, b ∉ M → ρH b ≠ 0 := by
    intro b hb hbq
    have hu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).mpr ⟨hAO b, h⟩)
    obtain ⟨-, hb0, hbinv⟩ := hu
    obtain ⟨z, hz⟩ := (hOR _ hbinv)
    obtain ⟨z0, hz0⟩ := hAR b
    replace hz : jH z = (b : EH)⁻¹ := hz
    have h1 : jH (z0 * z - 1) = 0 := by rw [_root_.map_sub, _root_.map_mul, hz0, hz, mul_inv_cancel₀ hb0, _root_.map_one, sub_self]
    have h2 := hf _ h1
    rw [_root_.map_sub, _root_.map_one, sub_eq_zero, _root_.map_mul, ← hρf b z0 hz0, hbq, zero_mul] at h2
    exact zero_ne_one h2
  set KTH : IntermediateField k Ω := IntermediateField.adjoin k (Set.range ρH) with hKTH
  have hρK : ∀ a, ρH a ∈ KTH := fun a => IntermediateField.subset_adjoin k _ ⟨a, rfl⟩

  have kfrac : ∀ z : P.chart.R, jH z ∈ P.sliceBaseRing jH → f z ∈ KTH := by
    intro z hz
    rw [hOH] at hz
    obtain ⟨a, b, hb, hzab⟩ := (mem_localizationAt_iff _ M hMp _).mp hz
    obtain ⟨za, hza⟩ := hAR a
    obtain ⟨zb, hzb⟩ := hAR b
    have hb0 : (b : EH) ≠ 0 := coe_ne_zero_of_not_mem_prime _ M hMp hb
    have h1 : jH (z * zb - za) = 0 := by
      rw [_root_.map_sub, _root_.map_mul, hzab, hza, hzb, div_mul_cancel₀ _ hb0, sub_self]
    have h2 := hf _ h1
    rw [_root_.map_sub, _root_.map_mul, sub_eq_zero, ← hρf a za hza, ← hρf b zb hzb] at h2
    have : f z = ρH a / ρH b := by rw [← h2, mul_div_cancel_right₀ _ (hqM b hb)]
    rw [this]; exact div_mem (hρK a) (hρK b)

  have hvD : D.IsValidWithoutDensity n ρ := hSH.satisfiesConditionsWithoutDensity
  have hOK : ∀ x ∈ D.localRing, x ∈ D.K := by
    intro x hx
    have : D.localRing ≤ D.K.toSubalgebra := Algebra.adjoin_le (by
      rintro _ ⟨a, b, -, rfl⟩; exact D.K.div_mem (hvD.A_subset_K a.2) (hvD.A_subset_K b.2))
    exact this hx
  have hH : IsRationalChartData P.chart :=
    { isRational := hSH.isOfRationalType
      eq_div_of_mem_chartIntersectBase := hP1.2.2.2.2.2.2.2
      pow_mem_K := fun i => by rw [hvD.isWeakKummerData.2.2.1 i]; exact hOK _ (hvD.isWeakKummerData.2.1 i)
      m_pos := hvD.isWeakKummerData.1
      a_mem_K := fun a => hvD.A_subset_K a.2
      isAlgClosed := hvD.isAlgClosed }
  haveI : IsAlgClosed Ω := hvD.algClosedΩ
  haveI : CompleteSpace Ω := hvD.completeSpace

  obtain ⟨hutR, hutcmp⟩ := huth
  have hut1 : ‖epsh uth‖ < 1 := by
    rw [← hutcmp, heps.1]
    apply (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp
    intro hu
    obtain ⟨-, -, ⟨w, hw, hwe⟩, -, -⟩ := hSl
    obtain ⟨-, hHL, hy, -, -⟩ := hch.isHenselizationAtOrigin
    haveI := hHL
    have hup : P.chart.u P.sliceCoordinate ∈ maximalIdeal P.chart.R := hy (.inr (.inr P.sliceCoordinate))
    apply (mem_maximalIdeal _).mp hup
    obtain ⟨hwR, hw0, hwi⟩ := hw
    have e : P.chart.u P.sliceCoordinate = (⟨w⁻¹, hwi⟩ : P.chart.R) * ⟨P.sliceElement, hutR⟩ := by
      apply Subtype.ext
      show ((P.chart.u P.sliceCoordinate : P.chart.R) : E) = w⁻¹ * P.sliceElement
      rw [show P.sliceElement = P.sliceCoefficient * laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent from rfl, hwe, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    rw [e]
    have hwu : IsUnit (⟨w⁻¹, hwi⟩ : P.chart.R) :=
      ⟨⟨⟨w⁻¹, hwi⟩, ⟨w, hwR⟩, Subtype.ext (inv_mul_cancel₀ hw0), Subtype.ext (mul_inv_cancel₀ hw0)⟩, rfl⟩
    exact hwu.mul hu

  have hclose : ∀ g : ChartCompletion P.chart, ‖epsh (completionFlow Vh uth g) - epsh g‖ < 1 := by
    intro g
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hsub g)
    rw [← _root_.map_sub, ← ha, _root_.map_mul, norm_mul]
    calc ‖epsh a‖ * ‖epsh uth‖ ≤ 1 * ‖epsh uth‖ :=
          mul_le_mul_of_nonneg_right (norm_epsh_le_one P hch cmp hcmp epsh heps a) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hut1

  have hpoly : ∀ p : MvPolynomial (ChartVars P.chart) P.chart.κ, ∃ z : P.chart.R, cmp z = (p : ChartCompletion P.chart) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨⟨a, hch.isHenselizationAtOrigin.1 a a.2⟩, by rw [hcmp.1]; simp⟩
    | add p q hp hq =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := hq
      exact ⟨z + w, by rw [_root_.map_add, hz, hw, MvPolynomial.coe_add]⟩
    | mul_X p v hp =>
      obtain ⟨z, hz⟩ := hp
      exact ⟨z * P.chart.vars v, by rw [_root_.map_mul, hz, hcmp.2, MvPolynomial.coe_mul, MvPolynomial.coe_X]⟩
  have hcl : ∀ g : ChartCompletion P.chart, epsh g ∈ topologicalClosureField (relAlgClosure D.residueField) := by
    intro g
    refine mem_intermediateFieldClosure_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := heps.2 ε hε
    have h1 := CodimOne.PowerSeries.sub_truncTotal_mem_pow N g
    rw [← CodimOne.Local.varsIdeal_eq_maximalIdeal] at h1
    have h2 : ‖epsh (g - (MvPowerSeries.truncTotal N g : ChartCompletion P.chart))‖ < ε := hN _ h1
    obtain ⟨z, hz⟩ := hpoly (MvPowerSeries.truncTotal N g)
    refine ⟨P.chart.toAmbient z, eps_mem_relAlgClosure hH z, ?_⟩
    rw [← heps.1, hz, ← _root_.map_sub]; exact h2
  have hKTHcl : KTH ≤ topologicalClosureField (relAlgClosure D.residueField) := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨z0, -, he⟩ := hrel a
    rw [← he]; exact hcl _)
  have hle1 : divisibleValueGroup KTH ≤ divisibleValueGroup D.residueField := by
    rw [divisibleValueGroup, Submodule.span_le]
    rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩
    exact negLogNorm_mem_rationalValueGroup_of_mem_closure D.residueField (hKTHcl ha) ha0

  have hA := hSH.isOfRationalType.2.1
  have hlat : ∀ i, P.chart.valuationXPrime i ∈ divisibleValueGroup KTH := by
    intro i
    obtain ⟨hN1, hNM, -, hepU, hKiff, -, -, hRSP, hOsh, -⟩ := hR1
    obtain ⟨-, fb, hfb, -⟩ := hRSP
    obtain ⟨hle, -⟩ := hR1R.2.2.1
    have hzO : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hfb (.inl i) ▸ (fb (.inl i)).2
    have hzR : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ P.chart.R := hle hzO
    have hpow : scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent ∈ chartIntersectBase P.chart := by
      apply (hOsh _).mp
      refine ⟨pow_mem hzO _, ?_⟩
      rw [← laurentMonomial_nsmul_single]
      exact (hKiff _).mpr (hNM _)
    have hjO : jH ⟨scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent, pow_mem hzR _⟩ ∈ P.sliceBaseRing jH :=
      Subalgebra.mem_map.mpr ⟨_, hpow, rfl⟩
    have hK1 := kfrac _ hjO
    have hepR : P.boundaryScale (.inl i) ∈ P.chart.R := hR1R.1 (.inl i)
    have ezs : (⟨scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent, pow_mem hzR _⟩ : P.chart.R) =
        (⟨P.boundaryScale (.inl i), hepR⟩ * P.chart.monomialParam i) ^ P.gradingExponent := Subtype.ext rfl
    have hep1 : ‖f ⟨P.boundaryScale (.inl i), hepR⟩‖ = 1 := by
      obtain ⟨-, -, hu2⟩ := hepU (.inl i)
      have hinvR : (P.boundaryScale (.inl i) ^ P.chart.chartRootOrder)⁻¹ ∈ P.chart.R := hu2.1
      have hu0 : P.boundaryScale (.inl i) ^ P.chart.chartRootOrder ≠ 0 := (hepU (.inl i)).2.1
      have e1 : f ⟨P.boundaryScale (.inl i), hepR⟩ ^ P.chart.chartRootOrder * f ⟨_, hinvR⟩ = 1 := by
        rw [← _root_.map_pow, ← _root_.map_mul]
        have : (⟨P.boundaryScale (.inl i), hepR⟩ : P.chart.R) ^ P.chart.chartRootOrder * ⟨_, hinvR⟩ = 1 :=
          Subtype.ext (mul_inv_cancel₀ hu0)
        rw [this, _root_.map_one]
      by_contra hne
      have hlt : ‖f ⟨P.boundaryScale (.inl i), hepR⟩‖ < 1 := lt_of_le_of_ne (hfle _) hne
      have h1 : ‖f ⟨P.boundaryScale (.inl i), hepR⟩ ^ P.chart.chartRootOrder * f ⟨_, hinvR⟩‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖f ⟨P.boundaryScale (.inl i), hepR⟩‖ ^ P.chart.chartRootOrder * ‖f ⟨_, hinvR⟩‖ ≤ ‖f ⟨P.boundaryScale (.inl i), hepR⟩‖ ^ P.chart.chartRootOrder * 1 :=
              mul_le_mul_of_nonneg_left (hfle _) (pow_nonneg (norm_nonneg _) _)
          _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hlt hA.2.1.ne'
      rw [e1, norm_one] at h1
      exact lt_irrefl _ h1
    have hxp1 : ‖f (P.chart.monomialParam i)‖ = ‖P.chart.toAmbient (P.chart.monomialParam i)‖ := by
      obtain ⟨w, -, hw1, hw⟩ := hiii (.inl i) (Or.inl rfl)
      have e : f (P.chart.monomialParam i) = epsh w * P.chart.toAmbient (P.chart.monomialParam i) := by
        rw [hfapp, show P.chart.monomialParam i = P.chart.vars (.inl i) from rfl, hcmp.2, hw, _root_.map_mul, ← hcmp.2, heps.1]
      have hw1' : ‖epsh w‖ = 1 := by
        apply norm_eq_one_of_norm_sub_lt_one norm_one
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hw1
        rw [← _root_.map_one epsh, ← _root_.map_sub, ← ha, _root_.map_mul, norm_mul]
        calc ‖epsh a‖ * ‖epsh uth‖ ≤ 1 * ‖epsh uth‖ :=
              mul_le_mul_of_nonneg_right (norm_epsh_le_one P hch cmp hcmp epsh heps a) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hut1
      rw [e, norm_mul, hw1', one_mul]
    set x := f ⟨scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent, pow_mem hzR _⟩ with hxdef
    have hx : ‖x‖ = ‖P.chart.toAmbient (P.chart.monomialParam i)‖ ^ P.gradingExponent := by
      rw [hxdef, ezs, _root_.map_pow, _root_.map_mul, norm_pow, norm_mul, hep1, one_mul, hxp1]
    have hxp0 : ‖P.chart.toAmbient (P.chart.monomialParam i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hA.2.2.2.1 i)
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hx
      exact hxp0 (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hN1) |>.mp hx.symm)
    have hv : addValReal x = (P.gradingExponent : ℝ) * P.chart.valuationXPrime i := by
      show -Real.log ‖x‖ = (P.gradingExponent : ℝ) * (-Real.log ‖P.chart.toAmbient (P.chart.monomialParam i)‖)
      rw [hx, Real.log_pow]; ring
    have hmem : addValReal x ∈ divisibleValueGroup KTH := Submodule.subset_span ⟨x, ⟨hK1, hx0⟩, rfl⟩
    have hN1' : (P.gradingExponent : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1)
    have e3 : P.chart.valuationXPrime i = ((P.gradingExponent : ℚ)⁻¹) • addValReal x := by
      rw [hv, Rat.smul_def]; push_cast; field_simp
    rw [e3]; exact Submodule.smul_mem _ _ hmem
  haveI hfd : FiniteDimensional ℚ (divisibleValueGroup D.residueField) := finiteDimensional_rationalValueGroup_of_fg D.residueField (Statement.Restated.kT_fg D hvD.A_fg) hvD.norm_algebraMap_eq_one
  have hGam : divisibleValueGroup KTH = divisibleValueGroup D.residueField := by
    apply le_antisymm hle1
    intro γ hγ
    let lat' : Fin P.chart.r → divisibleValueGroup D.residueField := fun i => ⟨P.chart.valuationXPrime i, hA.2.2.2.2.1 i⟩
    have hliQ : LinearIndependent ℚ P.chart.valuationXPrime := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hA.2.2.2.2.2.1
    have hli' : LinearIndependent ℚ lat' := LinearIndependent.of_comp (divisibleValueGroup D.residueField).subtype hliQ
    have htop := hli'.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; exact hch.r_eq_finrank_divisibleValueGroup)
    have hmem : (⟨γ, hγ⟩ : divisibleValueGroup D.residueField) ∈ Submodule.span ℚ (Set.range lat') := by rw [htop]; trivial
    have key : ∀ y : divisibleValueGroup D.residueField, y ∈ Submodule.span ℚ (Set.range lat') → (y : ℝ) ∈ divisibleValueGroup KTH := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hlat i
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul c y _ hy => exact Submodule.smul_mem _ c hy
    exact key _ hmem

  have hnt : ∃ a ∈ KTH, a ≠ 0 ∧ ‖a‖ ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, haT, ha0, ha1⟩ := hvD.exists_norm_ne_one
    have hbot : divisibleValueGroup KTH ≤ ⊥ := by
      rw [divisibleValueGroup, Submodule.span_le]
      rintro _ ⟨b, ⟨hbK, hb0⟩, rfl⟩
      show addValReal b ∈ (⊥ : Submodule ℚ ℝ)
      rw [Submodule.mem_bot, addValReal, hcon b hbK hb0, Real.log_one, neg_zero]
    have hva : addValReal a ∈ divisibleValueGroup KTH := by rw [hGam]; exact Submodule.subset_span ⟨a, ⟨haT, ha0⟩, rfl⟩
    have h0 := hbot hva
    rw [Submodule.mem_bot, addValReal, neg_eq_zero] at h0
    exact ha1 (Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr ha0) h0)

  have hκR : ∀ c ∈ P.chart.κ, c ∈ P.chart.R := hch.isHenselizationAtOrigin.1
  have hKH : ∀ c (hc : c ∈ P.chart.κ), f ⟨c, hκR c hc⟩ ∈ relAlgClosure KTH := by
    intro c hc
    apply chart_residueField_map_mem_algClosure P.chart hch f KTH _ hc
    intro j
    have httR := hκR _ (hch.transcendenceBasis_mem j)
    obtain ⟨g1, g2, hfg, hf1, -, hgA, -, -⟩ := hSH.isOfRationalType.2.2.2.1.2.1 j
    have hK : P.chart.transcendenceBasis j ^ D.rootOrder ∈ D.K := by
      rw [hfg, div_pow]; exact div_mem (pow_m_mem_K_of_isHomogeneous hH hf1) (pow_mem (hH.a_mem_K ⟨g2, hgA⟩) _)
    have hO1 : P.chart.transcendenceBasis j ^ D.rootOrder ∈ chartIntersectBase P.chart := ⟨pow_mem httR _, hK⟩
    have hjO : jH ⟨P.chart.transcendenceBasis j ^ D.rootOrder, pow_mem httR _⟩ ∈ P.sliceBaseRing jH := Subalgebra.mem_map.mpr ⟨_, hO1, rfl⟩
    have h1 := kfrac _ hjO
    have e1 : (⟨P.chart.transcendenceBasis j ^ D.rootOrder, pow_mem httR _⟩ : P.chart.R) = ⟨P.chart.transcendenceBasis j, httR⟩ ^ D.rootOrder := rfl
    rw [e1, _root_.map_pow] at h1
    exact mem_relAlgClosure_of_pow_mem KTH hH.m_pos (Curves.Local.NormalModule.le_relAlgClosure_self _ h1)
  have he'e : ∀ c (hc : c ∈ P.chart.κ), ‖P.chart.epsExtended c - f ⟨c, hκR c hc⟩‖ < 1 := by
    intro c hc
    rw [norm_sub_rev, epsExtended_of_mem P.chart (hκR c hc), hfapp, ← heps.1]
    exact hclose _
  have he1 : ∀ c ∈ P.chart.κ, c ≠ 0 → ‖P.chart.epsExtended c‖ = 1 := by
    intro c hc hc0
    rw [epsExtended_of_mem P.chart (hκR c hc)]
    have hu : IsUnit (⟨c, hκR c hc⟩ : P.chart.R) :=
      ⟨⟨⟨c, hκR c hc⟩, ⟨c⁻¹, hκR _ (P.chart.κ.inv_mem hc)⟩, Subtype.ext (mul_inv_cancel₀ hc0),
        Subtype.ext (inv_mul_cancel₀ hc0)⟩, rfl⟩
    have h1 := hch.norm_toAmbient_le_one ⟨c, hκR c hc⟩
    have h2 : ¬ ‖P.chart.toAmbient ⟨c, hκR c hc⟩‖ < 1 := fun h => ((hch.not_isUnit_iff_norm_toAmbient_lt_one _).mpr h) hu
    linarith [not_lt.mp h2]
  have D3 : ∀ b ∈ D.residueField, ‖b‖ ≤ 1 → ∃ β ∈ relAlgClosure KTH, ‖b - β‖ < 1 := by
    intro b hbT hb
    obtain ⟨Q, hQ0, hQc, hQb⟩ := hch.residue_isAlgebraic b hbT hb
    refine CodimOne.Local.exists_near_algebraicClosure_of_norm_eval_lt_one KTH b hb (Q.natDegree + 1) (fun i => P.chart.epsExtended (Q.coeff i))
      (fun i => f ⟨Q.coeff i, hκR _ (hQc i)⟩) (fun i => hKH _ (hQc i)) (fun i _ => he'e _ (hQc i))
      Q.natDegree (lt_add_one _) ?_ ?_
    · have hlc : Q.coeff Q.natDegree ≠ 0 := by
        rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have := norm_eq_one_of_norm_sub_lt_one (he1 _ (hQc _) hlc) (by rw [norm_sub_rev]; exact he'e _ (hQc _))
      rw [this]
    · have e2 : Q.sum (fun i q => P.chart.epsExtended q * b ^ i) =
          ∑ i ∈ Finset.range (Q.natDegree + 1), P.chart.epsExtended (Q.coeff i) * b ^ i := by
        rw [Polynomial.sum_over_range]
        intro i
        rw [epsExtended_of_mem P.chart P.chart.R.zero_mem]
        have e0 : (⟨0, P.chart.R.zero_mem⟩ : P.chart.R) = 0 := rfl
        rw [e0, _root_.map_zero, zero_mul]
      rw [← e2]; exact hQb
  have D4 : ∀ a ∈ relAlgClosure D.residueField, ‖a‖ ≤ 1 → ∃ r ∈ relAlgClosure KTH, ‖a - r‖ < 1 := by
    intro a haT ha
    have hint : IsIntegral D.residueField a := (Curves.Local.NormalModule.mem_relAlgClosure_iff D.residueField a).mp haT |>.isIntegral
    set m := minpoly D.residueField a with hmdef
    set N := m.natDegree + 1
    let mc : ℕ → Ω := fun i => ((m.coeff i : D.residueField) : Ω)
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range N) (fun i => ‖mc i‖) ⟨0, by simp [N]⟩
    have hmon : mc m.natDegree = 1 := by
      simp only [mc]; rw [← Polynomial.leadingCoeff, (minpoly.monic hint).leadingCoeff]; rfl
    have hc1 : 1 ≤ ‖mc i0‖ := by
      have := hmax m.natDegree (by simp [N]); rwa [hmon, norm_one] at this
    have hc0 : mc i0 ≠ 0 := by intro h; rw [h, norm_zero] at hc1; linarith
    let q : ℕ → Ω := fun i => mc i / mc i0
    have hqT : ∀ i, q i ∈ D.residueField := fun i => div_mem (m.coeff i).2 (m.coeff i0).2
    have hq1 : ∀ i, ‖q i‖ ≤ 1 := by
      intro i
      simp only [q, norm_div]
      by_cases hi : i < N
      · rw [div_le_one (norm_pos_iff.mpr hc0)]; exact hmax i (Finset.mem_range.mpr hi)
      · have : m.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mc, this]
    choose β hβ hβq using fun i => D3 (q i) (hqT i) (hq1 i)
    refine CodimOne.Local.exists_near_algebraicClosure_of_norm_eval_lt_one KTH a ha N q β hβ (fun i _ => hβq i) i0 (Finset.mem_range.mp hi0) ?_ ?_
    · have hq0 : q i0 = 1 := div_self hc0
      have := norm_eq_one_of_norm_sub_lt_one (by rw [hq0, norm_one] : ‖q i0‖ = 1) (by rw [norm_sub_rev]; exact hβq i0)
      rw [this]
    · have e3 : ∑ i ∈ Finset.range N, q i * a ^ i = (∑ i ∈ Finset.range N, mc i * a ^ i) / mc i0 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
      have e4 : ∑ i ∈ Finset.range N, mc i * a ^ i = 0 := by
        have := minpoly.aeval D.residueField a
        rw [Polynomial.aeval_eq_sum_range] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
      rw [e3, e4, zero_div, norm_zero]; exact one_pos
  exact ⟨hnt, hGam, D4⟩

end Foliation.AllRanks.Local.Slicing
