import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.NewChartQuotientsNonzeroDegree

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section

theorem divisibleValueGroup_sliceUniformizationData_eq (h5 : SliceFieldTruncatedFlow.{u} k Ω) (h7 : ThirdGradingLowerRankData.{u} k Ω) {n ρ : ℕ} {E : Type u} [Field E] [Algebra k E]
    {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ) : divisibleValueGroup Q.sliceUniformizationData.residueField = divisibleValueGroup D.residueField := by
  obtain ⟨hP, hGG, hSl, hcmp, hVh, hut, hεh, hHO, -⟩ := hQ
  have hP0 := hP
  obtain ⟨hS, hP1, hR1, hR1R, hRC, hSE⟩ := hP
  obtain ⟨-, -, -, h54⟩ := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hRC P.sliceCoefficient P.sliceExponent hSE
  obtain ⟨-, h54'⟩ := h54 Q.completionMap hcmp
  obtain ⟨hΦi, -⟩ := h54' Q.completedDerivation hVh Q.completedSliceElement hut
  obtain ⟨qA', ρH', -, -, hρ', -, -, ups', n'', -, -, h73⟩ :=
    h7 n ρ E D P hP0 hGG Q.sliceAmbient Q.sliceMap hSl Q.completionMap hcmp Q.completedDerivation hVh Q.completedSliceElement hut Q.completedPoint hεh
  have hΓ' := (h73 ∅ ∅ ∅ (by simp) (by simp) (by simp)).2.1
  have hfun : ∀ a, ρH' a = Q.ρH a := by
    intro a
    obtain ⟨z1, hz1, hv1⟩ := hρ' a
    obtain ⟨z2, hz2, hv2⟩ := hHO.2.2.1 a
    rw [← hv1, ← hv2]
    have hj : Q.sliceMap (z1 - z2) = 0 := by rw [_root_.map_sub, hz1, hz2, sub_self]
    obtain ⟨w, hw, hwe⟩ := (hSl.2.1 (z1 - z2)).1 hj
    have h0 : completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap (z1 - z2)) = 0 := (hΦi.2.2.2.2.2.2.2.2.1 (z1 - z2)).2 ⟨w, hw, hwe⟩
    have hadd := hΦi.1 (Q.completionMap (z1 - z2)) (Q.completionMap z2)
    rw [h0, zero_add, ← _root_.map_add, sub_add_cancel] at hadd
    rw [hadd]
  have : ρH' = Q.ρH := AlgHom.ext hfun
  rw [this] at hΓ'
  exact hΓ'

theorem finSuccEquiv_succ_eq_some (n : ℕ) (i : Fin n) : finSuccEquiv n i.succ = some i := rfl

theorem mem_baseField_of_mem_baseLocalRing {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (hA : (D.A : Set E) ⊆ D.K) {z : E}
    (hz : z ∈ D.localRing) : z ∈ D.K := by
  have : D.localRing ≤ D.K.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro z ⟨a, b, -, rfl⟩
    show (a : E) / b ∈ D.K
    exact div_mem (hA a.2) (hA b.2)
  exact this hz

end

theorem liftedChart_isRationalType (h5 : SliceFieldTruncatedFlow.{u} k Ω) (h7 : ThirdGradingLowerRankData.{u} k Ω) (h9 : SliceListLifts.{u} k Ω) (h10 : LiftedPolynomialRoots.{u} k Ω)
    (h11 : LiftedParametersExist.{u} k Ω) : LiftedChartIsOfRationalType.{u} k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  classical
  have hΓ := divisibleValueGroup_sliceUniformizationData_eq k Ω h5 h7 Q hQ
  have hQ0 := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, hut, hεh, hHO, hMP, hDHv, hDHc, hCHr, -, h81a, -, -, -, -, hPsi, -, -, -, -,
    hcmpH, hincl, -, hβΦ, -, -, hεi, -, hεl, -, -⟩ := hQ
  obtain ⟨hS, hP1, hR1, hR1R, hRC, hSE⟩ := hP
  obtain ⟨-, -, ⟨-, -, -, hO1, hOshN, hHD⟩, h54⟩ :=
    h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hRC P.sliceCoefficient P.sliceExponent hSE
  obtain ⟨-, h54'⟩ := h54 Q.completionMap hcmp
  obtain ⟨-, -, hΦiii, -⟩ := h54' Q.completedDerivation hVh Q.completedSliceElement hut

  have hC := hS.isOfRationalType
  have hCA := hC.2.1
  obtain ⟨hr, g1, hg10, hg1m, w1, hw1, b1, hb1, hg1⟩ := exists_boundaryMonomial_in_base hS.satisfiesConditionsWithoutDensity hS.standingConventions hC
  have hrr : Q.sliceChart.r = P.chart.r := by
    have := hCHr.1.r_eq_finrank_divisibleValueGroup; rw [hΓ, ← hC.1.r_eq_finrank_divisibleValueGroup] at this; exact this
  have j0 : Fin Q.sliceChart.r := ⟨0, hrr ▸ hr⟩
  have hAK : D.A ≤ D.K.toSubalgebra := fun z hz => hS.satisfiesConditionsWithoutDensity.A_subset_K hz
  have hAH : ∀ z ∈ P.sliceAffineRing Q.sliceMap, z ∈ Q.sliceChart.R := fun z hz => hCHr.1.A_subset_R ⟨z, hz⟩
  have hNote := hP1.2.2.2.2.2.2.2
  have h9i := (h9 n ρ E D P Q hQ0).2.1
  have h91 : LiftsBoundedUnitMonomialUpToSmall Q := fun fb gb hfb hgb hfA hgA hg0 hgm f g hf hg hjf hjg wg bg hwg hgbe N hgR hN =>
    ((h9i fb gb hfb hgb hfA hgA hg0 hgm f g hf hg hjf hjg).2.2 wg bg hwg hgbe).1 N hgR hN
  have hK0 : ∀ {ebr : Q.sliceAmbient} {f g : E}, Q.IsDegreeZeroLift ebr f g → ∀ N, truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ D.K := by
    intro ebr f g hL0 N
    obtain ⟨fb, gb, hfA, hgA, hg0, hgm, -, hfO, hgO, hjf, hjg⟩ := hL0
    exact (h9i fb gb (hAH _ hfA) (hAH _ hgA) hfA hgA hg0 hgm f g hfO hgO hjf hjg).1 N
  have hzs : ∀ b, scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
    obtain ⟨-, fb, hfb, -⟩ := hR1.2.2.2.2.2.2.2.1
    intro b; rw [← hfb b]; exact (fb b).2
  have hΦX : ∀ j : Fin P.chart.r, ∃ w : ChartCompletion P.chart, IsUnit w ∧
      Q.completionFlowMap (MvPowerSeries.X (.inl j)) = w * MvPowerSeries.X (.inl j) := by
    intro j; obtain ⟨w, hw, -, he⟩ := hΦiii (.inl j) (Or.inl rfl); exact ⟨w, hw, he⟩
  have hβx := transport_completion_monomialParam_eq_unit_mul_monomial Q hCA.2.1 hR1 hR1R hzs hPsi h81a hMP.2.2.1 hCHr hcmp hΦX hβΦ
  have hep : ∀ b, P.boundaryScale b ∈ P.chart.R ∧ (P.boundaryScale b)⁻¹ ∈ P.chart.R := by
    intro b
    obtain ⟨h1, h2, h3⟩ := hR1.2.2.2.1 b
    have hmp := hCA.2.1
    refine ⟨hR1R.1 b, ?_⟩
    have hep0 : P.boundaryScale b ≠ 0 := fun h0 => h2 (by rw [h0, zero_pow hmp.ne'])
    have : (P.boundaryScale b)⁻¹ = P.boundaryScale b ^ (P.chart.chartRootOrder - 1) * (P.boundaryScale b ^ P.chart.chartRootOrder)⁻¹ := by
      rw [show P.boundaryScale b ^ P.chart.chartRootOrder = P.boundaryScale b ^ (P.chart.chartRootOrder - 1) * P.boundaryScale b by rw [← pow_succ, Nat.sub_add_cancel hmp],
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hep0), one_mul]
    rw [this]
    exact P.chart.R.mul_mem (pow_mem (hR1R.1 b) _) h3.1
  have hOshR : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R := fun z hz => ((hR1R.2.2.2.1 z).2 hz).1
  have hm0 : 0 < D.rootOrder := hS.satisfiesConditionsWithoutDensity.isWeakKummerData.1
  have hnK : ∀ i, D.n i ^ D.rootOrder ∈ D.K := fun i => by
    rw [hS.satisfiesConditionsWithoutDensity.isWeakKummerData.2.2.1 i]; exact mem_baseField_of_mem_baseLocalRing k Ω hS.satisfiesConditionsWithoutDensity.A_subset_K (hS.satisfiesConditionsWithoutDensity.isWeakKummerData.2.1 i)

  obtain ⟨hLx, hLt, hLa, hL0⟩ := hL
  choose Bx hBx using fun j => (isLiftOfBoundedMonomial_of_isDegreeZeroLift (hLx j)).2
  choose Bt hBt using fun j => (isLiftOfBoundedMonomial_of_isDegreeZeroLift (hLt j)).2
  have hBy' : ∀ p, ∃ B, IsLiftOfBoundedMonomial Q (yg p) B := fun p => by
    by_cases hp : Q.sliceChart.center p = 0
    · exact isLiftOfBoundedMonomial_of_isHomogeneousCoordinateLift (hL0 p hp)
    · exact (isLiftOfBoundedMonomial_of_isDegreeZeroLift (hLa p hp).1).2
  choose By hBy using hBy'
  have hBe' : ∀ p, ∃ B, Q.sliceChart.center p ≠ 0 → ∀ l, IsLiftOfBoundedMonomial Q (gl p l) B := fun p => by
    by_cases hp : Q.sliceChart.center p ≠ 0
    · choose Bl hBl using fun l => (isLiftOfBoundedMonomial_of_isDegreeZeroLift ((hLa p hp).2 l)).2
      exact ⟨Finset.univ.sup Bl, fun _ l => IsLiftOfBoundedMonomial.mono (hBl l) (Finset.le_sup (Finset.mem_univ l))⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose Be hBe using hBe'

  have h10s := fun p (hp : Q.sliceChart.center p ≠ 0) => h10 n ρ E D P Q hQ0 p hp (fl p) (gl p) (hLa p hp).2 xf xg hLx
  have h10' : ∀ p, ∃ D1 : ℕ, ∀ hp : Q.sliceChart.center p ≠ 0, Classical.choose (h10s p hp) ≤ D1 := fun p => by
    by_cases hp : Q.sliceChart.center p ≠ 0
    · exact ⟨Classical.choose (h10s p hp), fun _ => le_rfl⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose D10 hD10 using h10'

  obtain ⟨-, h11'⟩ := h11 n ρ E D P Q hQ0
  obtain ⟨D11, -, h11c⟩ := h11' xf xg tf tg al' yf yg fl gl ⟨hLx, hLt, hLa, hL0⟩
  set Dg := Finset.univ.sum Bx + Finset.univ.sum Bt + Finset.univ.sum By + Finset.univ.sum Be with hDg
  set D10s := Finset.univ.sum D10 with hD10s
  refine ⟨Dg + 2 * D10s + D11 + 1, ?_⟩
  intro N m hDm hmN xt xtt ttF yt atF newF hnp κ' R'E ι yv tE hNC
  have hN1 : Dg + 2 * D10s + D11 ≤ N := by omega
  have hle : ∀ {α : Type} [Fintype α] (f : α → ℕ) (a : α), f a ≤ Finset.univ.sum f := fun f a =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hBxN : ∀ j, IsLiftOfBoundedMonomial Q (xg j) N := fun j => IsLiftOfBoundedMonomial.mono (hBx j) (by have := hle Bx j; omega)
  have hBtN : ∀ j, IsLiftOfBoundedMonomial Q (tg j) N := fun j => IsLiftOfBoundedMonomial.mono (hBt j) (by have := hle Bt j; omega)
  have hByN : ∀ p, IsLiftOfBoundedMonomial Q (yg p) N := fun p => IsLiftOfBoundedMonomial.mono (hBy p) (by have := hle By p; omega)
  have hBeN : ∀ p, Q.sliceChart.center p ≠ 0 → ∀ l, IsLiftOfBoundedMonomial Q (gl p l) N := fun p hp l =>
    IsLiftOfBoundedMonomial.mono (hBe p hp l) (by have := hle Be p; omega)
  have hD10N : ∀ p (hp : Q.sliceChart.center p ≠ 0), 2 * Classical.choose (h10s p hp) ≤ N ∧
      Classical.choose (h10s p hp) ≤ m := fun p hp => by
    have h1 := hD10 p hp
    have h2 := hle D10 p
    omega

  have hNC0 := hNC
  obtain ⟨hRle, hι, hιR, hyv, htE, hT, hκR, hκ', hκfin, hhens, hdense, hεloc, hεR⟩ := hNC
  have hnp0 := hnp
  obtain ⟨hnx, hnt, hnxtt, hnxe, hnσ, hna, hn0, hnone⟩ := hnp
  have h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE :=
    { injective := hι, mem_range_iff_isAlgebraic := hT, image_vars := hyv, newParams_inl := hnxe, isXtt := hnxtt, one_le_smallness := by omega, isCompletionMap_slice := hcmpH, isCompletionInclusion_slice := hincl,
      chart_le := hRle, ιR := hιR }
  obtain ⟨-, ⟨-, -, htt, -, -⟩, -⟩ := h11c N m (by omega) hmN xt xtt ttF yt atF newF hnp0

  choose bσ wσ hwσ xσ hxσ hxσe hσnew using hnσ
  have hσ : ∀ i, ∃ x : Q.ExtendedFractionField, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (D.n i) x ∧ newF (.inr (.inl i)) = x / ∏ j, xtt j ^ bσ i j :=
    fun i => ⟨xσ i, h.img_of_imgF (hxσ i), hσnew i⟩
  have hbL' : ∀ p, ∃ bL : Fin Q.sliceChart.r → ℤ, Q.sliceChart.center p = 0 →
      newF (.inr (.inr (some p))) = yt p / ∏ j, xtt j ^ bL j := fun p => by
    by_cases hp : Q.sliceChart.center p = 0
    · obtain ⟨-, -, bL, -, -, -, -, -, hnew⟩ := hn0 p hp; exact ⟨bL, fun _ => hnew⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose bL hbL using hbL'
  obtain ⟨bn, wn, hwn, xn, hxn, -, hnnew⟩ := hnone

  have h10N := fun p (hp : Q.sliceChart.center p ≠ 0) => Classical.choose_spec (h10s p hp) N (hD10N p hp).1
  choose hindep φ10 hφgen hφirr θF hθF hroots hlc hdiff using h10N

  let xw : Fin Q.sliceChart.r → E := fun j => truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)
  let ynew : E := if P.chart.center P.sliceCoordinate = 0 then P.chart.y P.sliceCoordinate else P.sliceCoefficient
  let yA0 : Fin Q.sliceChart.c → E := fun p => truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 (al' p)) /
    truncatedFlow P.normalizedDerivation P.sliceElement N (yg p) * laurentMonomial D.n (al' p)
  let yD : Fin Q.sliceChart.c → E := fun p => truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p)
  let yS : Option (Fin Q.sliceChart.c) → E := fun o => Option.elim o ynew (fun p => if Q.sliceChart.center p = 0 then yA0 p else yD p)
  let aS : Option (Fin Q.sliceChart.c) → E := fun o => Option.elim o 0 (fun p => if Q.sliceChart.center p = 0 then 0 else
    yD p - (yv (.inr (.inr (some p))) : E) * ∏ j, (yv (.inl j) : E) ^ Q.sliceChart.radiusExponent p j)
  let rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ := fun o => Option.elim o bn (fun p => if Q.sliceChart.center p = 0 then bL p else
    Q.sliceChart.radiusExponent p)
  let eT : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E := fun p l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l)
  let Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (eT p))) := fun p =>
    if hp : Q.sliceChart.center p ≠ 0 then (Q.sliceChart.centerPoly p).map (φ10 p hp).toAlgHom.toRingHom else 0
  refine ⟨liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q hcmpH hincl hεi).comp ι) (liftedChartRootOrder Q) (liftedChartBaseParam Q xw) (liftedChartExponentMatrix Q) bσ yS aS rhS
    Q.sliceChart.numCenterParams eT Pp, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hRle, fun z hz hz' => hεR ⟨z, hz⟩ hz'⟩, rfl, rfl, ?_, ?_, rfl,
    fun z hz hz' => rfl⟩
  · exact liftedChart_isChart Q hS.two_le_dim hS.satisfiesConditionsWithoutDensity hC.1 hDHv hCHr.1 hΓ hcmpH hincl hεi hεl hNC0 htt _ _ _ _ _ _ _ _ _ _
  · exact liftedChart_hasValueLatticeBasis h hC hCHr hΓ hMP.2.2.2.1 hεi hεl hβx hr xw (fun j => hK0 (hLx j) N)
      (fun j => h.img_of_imgF (hnx j).2) bσ hσ κ' yS aS rhS Q.sliceChart.numCenterParams eT Pp
  ·
    intro p
    refine Fin.cases ?_ (fun p => ?_) p
    ·
      unfold RationalChart.CoordinateConditionAt
      dsimp only [liftedChart, RationalChart.laurentMonomial, RationalChart.MemLocalizationAwayXPrime, RationalChart.IsUnitMulLaurentMonomial, finSuccEquiv_zero, coeffCountOption, coeffsOption, centrePolynomialOption]
      refine ⟨?_, ?_, Or.inl rfl⟩
      · show (yv (.inr (.inr none)) : E) * ∏ j, (yv (.inl j) : E) ^ bn j = ynew - 0
        rw [sub_zero]
        exact h.img_centre_boundaryVar _ bn (h.img_of_imgF hxn) hnnew
      · show D.IsHomogeneous ynew
        by_cases ha0 : P.chart.center P.sliceCoordinate = 0
        · simp only [ynew, if_pos ha0]; exact (hC.2.2.1 P.sliceCoordinate).2.1
        · simp only [ynew, if_neg ha0]; exact isHomogeneous_of_mem_valueField hSE.1
    · unfold RationalChart.CoordinateConditionAt
      dsimp only [liftedChart, RationalChart.laurentMonomial, RationalChart.MemLocalizationAwayXPrime, RationalChart.IsUnitMulLaurentMonomial, finSuccEquiv_succ_eq_some, coeffCountOption, coeffsOption, centrePolynomialOption]
      by_cases hp : Q.sliceChart.center p = 0
      ·
        obtain ⟨hLY, hImg, -⟩ := hn0 p hp
        obtain ⟨-, -, fb, gb, -, -, -, -, -, -, hfO, hfH, -, -, -⟩ := hLY
        refine ⟨?_, ?_, Or.inl (by simp [aS, hp])⟩
        · show (yv (.inr (.inr (some p))) : E) * ∏ j, (yv (.inl j) : E) ^ rhS (some p) j = yS (some p) - aS (some p)
          simp only [rhS, yS, aS, Option.elim, if_pos hp, sub_zero]
          exact h.img_centre_boundaryVar _ (bL p) (h.img_of_imgF hImg) (hbL p hp)
        · show D.IsHomogeneous (yS (some p))
          simp only [yS, Option.elim, if_pos hp]
          exact (h.isSlicedChartQuotient_phiN_div_kummer j0 h91 hAH hO1 hβx hAK hNote hm0 hnK hCA hRC hep hOshR hHD hOshN g1 hg10 hg1m hw1 hb1 hg1
            (al' p) N hfO hfH (hByN p)).2
      ·
        obtain ⟨hLy, hImg, -, hLe, ⟨φ', hφ', cF, hcF, hsum⟩, hnew⟩ := hna p hp
        have hyK : yD p ∈ D.K := hK0 hLy N
        obtain ⟨-, -, hCBr⟩ := hCHr.2.2.1 p
        rcases hCBr with h0 | ⟨-, -, he0, hP0, hroot0, hInRx, -, -⟩
        · exact absurd h0 hp
        set D0p := Classical.choose (h10s p hp) with hD0p
        have hat' : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∃ (aF at' : Q.ExtendedFractionField), Q.IsSliceFractionImage a' aF ∧
            ((((Q.sliceChart.centerPoly p).map (φ10 p hp).toAlgHom.toRingHom).map (θF p hp).toRingHom).IsRoot at') ∧ Q.IsInCompletionLocalized at' ∧
            ∃ s, Q.IsBoundarySmall (N + 1 - D0p) s ∧ at' - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s := by
          intro a' ha'
          obtain ⟨M, hM⟩ := hInRx a' ha'
          obtain ⟨aF, hF⟩ := exists_isSliceFractionImage_of_prod_monomialParam_pow_mul_mem hcmpH hincl hM
          obtain ⟨at', ⟨hr1, hr2, hr3⟩, -⟩ := hroots p hp a' ha' aF hF
          exact ⟨aF, at', hF, hr1, hr2, hr3⟩
        choose! aFf atf hatF hatR hatI hatS using hat'
        have hdiff' : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∀ a'' ∈ centrePolynomialRoots Q.sliceChart p, a' ≠ a'' → Q.IsUnitLaurent (atf a' - atf a'') ∧
            (Q.IsInCompletion ((atf a' - atf a'') / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) ∨
              Q.IsInCompletion ((∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) / (atf a' - atf a''))) := by
          intro a' ha' a'' ha'' hne
          obtain ⟨hU, hm⟩ := hdiff p hp a' ha' a'' ha'' hne (aFf a') (aFf a'') (hatF a' ha') (hatF a'' ha'')
            (atf a') (atf a'') (hatR a' ha') (hatI a' ha') (hatS a' ha') (hatR a'' ha'') (hatI a'' ha'') (hatS a'' ha'')
          obtain ⟨s, -, -, hq⟩ := hm m (hD10N p hp).2 hmN xt xtt (fun j => (hnx j).2) hnxtt
          exact ⟨hU, hq⟩
        have hθI : ∀ c : Algebra.adjoin k (Set.range (eT p)), IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (c : E) (θF p hp c) :=
          fun c => h.img_of_imgF (hθF p hp c)
        obtain ⟨hInRx', hlc', hdiff''⟩ := h.hasTriangularPresentation_degreeZero hSl.1 p he0 hP0 hroot0 (eT p) rfl (φ10 p hp) (θF p hp) hθI
          (Q.sliceChart.radiusExponent p) atf (fun a' ha' => ⟨hatR a' ha', hatI a' ha'⟩) (hlc p hp) hdiff'

        have hImgA : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (yD p - (yv (.inr (.inr (some p))) : E) * ∏ j, (yv (.inl j) : E) ^ Q.sliceChart.radiusExponent p j)
            (atF p) := by
          have h1 := isFractionImageUnder_mul h.injective (h.img_vars (.inr (.inr (some p)))) (h.img_prod_boundaryVar_zpow (Q.sliceChart.radiusExponent p))
          rw [hnew, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h.boundaryParam_ne_zero j))] at h1
          have h2 := isFractionImageUnder_sub h.injective (h.img_of_imgF hImg) h1
          rwa [sub_sub_cancel] at h2

        have hθinj : Function.Injective (θF p hp) := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          have h1 := hθI c
          rw [hc] at h1
          exact Subtype.ext ((isFractionImageUnder_eq_zero_iff h.injective h1).2 rfl)
        have hφeq : φ' = (Algebra.adjoin k (Set.range (eT p))).val.comp (φ10 p hp).toAlgHom := by
          refine algHom_adjoin_ext_of_eqOn _ _ fun x hx => ?_
          obtain ⟨l, rfl⟩ := hx
          rw [hφ' l, AlgHom.comp_apply]
          have e1 : (φ10 p hp).toAlgHom ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
              φ10 p hp ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ := rfl
          rw [e1, hφgen p hp l]
          rfl
        have hroot : ((((Q.sliceChart.centerPoly p).map (φ10 p hp).toAlgHom.toRingHom).map (θF p hp).toRingHom).IsRoot (atF p)) := by
          have hcoef : ∀ i, cF i = (θF p hp) (((Q.sliceChart.centerPoly p).map (φ10 p hp).toAlgHom.toRingHom).coeff i) := by
            intro i
            refine isFractionImageUnder_unique h.injective (h.img_of_imgF (hcF i)) ?_
            rw [hφeq, Polynomial.coeff_map, Polynomial.coeff_map]
            exact hθI _
          have hdeg : ((Q.sliceChart.centerPoly p).map φ'.toRingHom).natDegree =
              (((Q.sliceChart.centerPoly p).map (φ10 p hp).toAlgHom.toRingHom).map (θF p hp).toRingHom).natDegree := by
            rw [Polynomial.natDegree_map_eq_of_injective hθinj, hφeq]
            rw [show ((Algebra.adjoin k (Set.range (eT p))).val.comp (φ10 p hp).toAlgHom).toRingHom =
              (algebraMap (Algebra.adjoin k (Set.range (eT p))) E).comp (φ10 p hp).toAlgHom.toRingHom from rfl,
              ← Polynomial.map_map, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
          rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, ← hdeg, ← hsum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.coeff_map, hcoef]
          rfl
        refine ⟨?_, isHomogeneous_of_mem_valueField (by simp only [yS, Option.elim, if_neg hp]; exact hyK), Or.inr ⟨?_, ?_, hindep p hp,
          ?_, ?_, ?_, ?_, ?_⟩⟩
        · show (yv (.inr (.inr (some p))) : E) * ∏ j, (yv (.inl j) : E) ^ rhS (some p) j = yS (some p) - aS (some p)
          simp only [rhS, yS, aS, Option.elim, if_neg hp]
          ring
        · simp only [yS, Option.elim, if_neg hp]; exact hyK
        · intro l; exact hK0 (hLe l) N
        · show Irreducible (Pp p)
          simp only [Pp, dif_pos hp]; exact hφirr p hp
        · show Polynomial.aeval (aS (some p)) (Pp p) = 0
          simp only [Pp, aS, Option.elim, dif_pos hp, if_neg hp]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact (isFractionImageUnder_isRoot_iff h.injective (algebraMap (Algebra.adjoin k (Set.range (eT p))) E) (θF p hp).toRingHom hθI _ hImgA).2
            hroot
        · show ∀ a' ∈ ((Pp p).map (algebraMap _ E)).roots, ∃ N', (∏ j, (yv (.inl j) : E)) ^ N' * a' ∈ R'E
          simp only [Pp, dif_pos hp]; exact hInRx'
        · show ∃ w : R'E, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, ((Pp p).map (algebraMap _ E)).leadingCoeff =
            (w : E) * ∏ j, (yv (.inl j) : E) ^ b j
          simp only [Pp, dif_pos hp]; exact hlc'
        · show ∀ a' ∈ ((Pp p).map (algebraMap _ E)).roots, ∀ a'' ∈ ((Pp p).map (algebraMap _ E)).roots, a' ≠ a'' →
            (∃ w : R'E, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, a' - a'' = (w : E) * ∏ j, (yv (.inl j) : E) ^ b j) ∧
            ((a' - a'') / ∏ j, (yv (.inl j) : E) ^ rhS (some p) j ∈ R'E ∨
              (∏ j, (yv (.inl j) : E) ^ rhS (some p) j) / (a' - a'') ∈ R'E)
          simp only [Pp, rhS, Option.elim, dif_pos hp, if_neg hp]; exact hdiff''
  ·
    have hQQ0 : ∀ {ebr : Q.sliceAmbient} {f g : E}, Q.IsDegreeZeroLift ebr f g → IsLiftOfBoundedMonomial Q g N →
        IsSlicedChartQuotient yv (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) := fun hL0 hG =>
      h.isSlicedChartQuotient_phiN_div j0 h91 hAH hO1 hβx hAK hNote N (isLiftOfBoundedMonomial_of_isDegreeZeroLift hL0).1 hG
    have hynew : IsSlicedChartQuotient yv ynew := by
      by_cases ha0 : P.chart.center P.sliceCoordinate = 0
      · simp only [ynew, if_pos ha0]
        obtain ⟨f, g, he, hf1, hf2, hg1', hg2, hgm⟩ := hC.2.2.2.1.2.2.2 P.sliceCoordinate
        exact ⟨f, g, he, hf1, hf2, hg1', hg2, h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hgm⟩
      · simp only [ynew, if_neg ha0]
        obtain ⟨hk1K, hk10, ⟨w, hwU, hwe⟩, -, -, hc1σ⟩ := hSE
        have hc0 := hc1σ ha0
        set c : Fin P.chart.r → ℤ := fun j => P.sliceExponent (.inl j) with hc
        have hxp0 : ∀ j, ((P.chart.monomialParam j : P.chart.R) : E) ≠ 0 := fun j h0 =>
          hCA.2.2.2.1 j (by rw [show P.chart.monomialParam j = 0 from Subtype.ext h0, _root_.map_zero])
        have hep0 : ∀ b, P.boundaryScale b ≠ 0 := fun b h0 => by
          have := (hR1.2.2.2.1 b).2.1; rw [h0, zero_pow hCA.2.1.ne'] at this; exact this rfl
        have hzm : laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent = (∏ j, P.boundaryScale (.inl j) ^ c j) * ∏ j, ((P.chart.monomialParam j : P.chart.R) : E) ^ c j := by
          unfold laurentMonomial; rw [Fintype.prod_sum_type]
          simp only [hc0, zpow_zero, Finset.prod_const_one, mul_one, scaledBoundary, chartBoundary, RationalChart.boundary, mul_zpow,
            Finset.prod_mul_distrib, hc]
        have hzm0 : laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent ≠ 0 := by
          rw [hzm]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hep0 _))
            (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hxp0 j))
        obtain ⟨M, hM⟩ := exists_prod_monomialParam_pow_mul_laurentMonomial_mem P.chart hCA (-c)
        have hk1 : (∏ j, ((P.chart.monomialParam j : P.chart.R) : E)) ^ M * P.sliceCoefficient =
            w * (P.chart.u P.sliceCoordinate : E) * (∏ j, P.boundaryScale (.inl j) ^ (-c) j) *
              ((∏ j, ((P.chart.monomialParam j : P.chart.R) : E)) ^ M * ∏ j, ((P.chart.monomialParam j : P.chart.R) : E) ^ (-c) j) := by
          have e1 : P.sliceCoefficient = w * (P.chart.u P.sliceCoordinate : E) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent := by rw [← hwe]; field_simp
          rw [e1, hzm]
          simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
          field_simp
        have hk1R : (∏ j, ((P.chart.monomialParam j : P.chart.R) : E)) ^ M * P.sliceCoefficient ∈ P.chart.R := by
          rw [hk1]
          refine P.chart.R.mul_mem (P.chart.R.mul_mem (P.chart.R.mul_mem hwU.1 (P.chart.u P.sliceCoordinate).2) ?_) hM
          exact prod_mem fun j _ => zpow_mem_chart_of_inv_mem P.chart (hep _).1 (hep _).2 _
        have hgk := pow_mul_mem_of_prod_monomialParam_pow_mul_mem P.chart hw1 hb1 hg1 hk1R
        have hg1R : (g1 : E) ∈ P.chart.R := hC.1.A_subset_R g1
        have hg1K : (g1 : E) ∈ D.K := hAK g1.2
        have hu : (g1 : E) ^ M * P.sliceCoefficient ∈ chartIntersectBase P.chart := ⟨hgk, mul_mem (pow_mem hg1K _) hk1K⟩
        have hv : (g1 : E) ^ M ∈ chartIntersectBase P.chart := ⟨pow_mem hg1R _, pow_mem hg1K _⟩
        have := h.exists_homog_quotient_of_mem hβx hAK hNote hu hv (pow_ne_zero _ hg10) (isUnitMulBoundaryMonomial_pow (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hg1m) M)
        rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ hg10)] at this
    refine ⟨fun j => ?_, fun j => ?_, fun p hpa i => ?_, fun p => ?_⟩
    · show IsSlicedChartQuotient yv (liftedChartBaseParam Q xw j)
      unfold liftedChartBaseParam
      split_ifs
      · exact isSlicedChartQuotient_one
      · exact hQQ0 (hLx j) (hBxN j)
    · show IsSlicedChartQuotient yv (tE j : E)
      have h1 : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (tE j : E) (ttF j) := by rw [← htE j]; exact isFractionImageUnder_coe _
      rw [isFractionImageUnder_inj h.injective h1 (h.img_of_imgF (hnt j).2)]
      exact hQQ0 (hLt j) (hBtN j)
    · revert hpa i
      refine Fin.cases ?_ (fun p => ?_) p
      · dsimp only [liftedChart, finSuccEquiv_zero, coeffCountOption, coeffsOption]
        intro hpa; exact absurd rfl hpa
      · dsimp only [liftedChart, finSuccEquiv_succ_eq_some, coeffCountOption, coeffsOption]
        intro hpa i
        by_cases hp : Q.sliceChart.center p = 0
        · exfalso; apply hpa; simp [aS, hp]
        · exact hQQ0 ((hLa p hp).2 i) (hBeN p hp i)
    · revert p
      refine Fin.cases ?_ (fun p => ?_)
      · dsimp only [liftedChart, finSuccEquiv_zero]
        exact hynew
      · dsimp only [liftedChart, finSuccEquiv_succ_eq_some]
        show IsSlicedChartQuotient yv (yS (some p))
        by_cases hp : Q.sliceChart.center p = 0
        · simp only [yS, Option.elim, if_pos hp]
          obtain ⟨hLY, -⟩ := hn0 p hp
          obtain ⟨-, -, fb, gb, -, -, -, -, -, -, hfO, hfH, -, -, -⟩ := hLY
          exact (h.isSlicedChartQuotient_phiN_div_kummer j0 h91 hAH hO1 hβx hAK hNote hm0 hnK hCA hRC hep hOshR hHD hOshN g1 hg10 hg1m hw1 hb1 hg1
            (al' p) N hfO hfH (hByN p)).1
        · simp only [yS, Option.elim, if_neg hp]
          exact hQQ0 (hLa p hp).1 (hByN p)
  · exact liftedChart_containsRootsOfUnity h hC hCHr κ' hκ' _ _ _ _ _ _ _ _ _ _
  · show Set.range (fun v => (((liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q hcmpH hincl hεi).comp ι) (liftedChartRootOrder Q) (liftedChartBaseParam Q xw)
      (liftedChartExponentMatrix Q) bσ yS aS rhS Q.sliceChart.numCenterParams eT Pp).vars v : R'E) : E)) = _
    rw [liftedChart_vars]
    exact (finVarsEquivLiftedChartVars Q).surjective.range_comp (fun v => ((yv v : R'E) : E))
  · congr 1
    funext b
    rcases b with i | i <;> rfl

end Foliation.AllRanks.Local.Slicing
