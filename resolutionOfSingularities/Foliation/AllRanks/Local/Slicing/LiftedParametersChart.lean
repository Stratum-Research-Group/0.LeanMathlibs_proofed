import Foliation.AllRanks.Local.Slicing.LiftedParametersProperties
import Foliation.AllRanks.Local.Slicing.AlgebraicOverDomain

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing Polynomial

section

section B2

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_level_isLiftedParameters_liftedChart (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (xf xg : Fin Q.sliceChart.r → E)
    (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E) (hL : Q.LiftsValid xf xg tf tg al' yf yg fl gl) :
    ∃ D0 : ℕ, 1 ≤ D0 ∧ ∀ D0' N m : ℕ, D0 ≤ D0' → D0' ≤ m → m ≤ N + 1 →
    ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →

    ((∀ i, ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inl i)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)))) ∧
      (∀ p, Q.sliceChart.center p ≠ 0 → ∃ s, Q.IsBoundarySmall (m - D0') s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s)) ∧
      (∀ p, Q.sliceChart.center p = 0 → ∃ w s : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ Q.IsBoundarySmall (m - D0') s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))) ∧
      ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inr none)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * MvPowerSeries.X none)) ∧

    ((∀ v, Q.IsInCompletion (newF v)) ∧
      Ideal.span {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ∧
      (∀ j, ∃ r : SliceCompletionWithVariable Q.sliceChart, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = ttF j ∧
        ∀ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, r - MvPowerSeries.C ⟨Q.sliceChart.transcendenceBasis j, h⟩ ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) ∧
      (∀ v, Q.IsAlgebraicOverChart (newF v)) ∧ ∀ j, Q.IsAlgebraicOverChart (ttF j)) ∧

    ∃ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
      (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE := by
  classical
  obtain ⟨D0, hD0, hcons⟩ := exists_level_isLiftedParameters_properties Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨D0, hD0, fun D0' N m h1 h2 h3 xt xtt ttF yt atF newF hnp => ?_⟩
  obtain ⟨hone, hInRb, hspan, httF⟩ := hcons D0' N m h1 h2 h3 xt xtt ttF yt atF newF hnp
  have hQ0 := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ0
  have hΨinj := extendedCompletion_comp_completionMap_injective Q hQ
  let φ : P.chart.R →+* Q.ExtendedFractionField := (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (Q.βb.comp Q.completionMap)
  have hφinj : Function.Injective φ := (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp hΨinj
  have hImgAlg : ∀ (z : E) (x : Q.ExtendedFractionField), Q.IsFractionImage z x → IsAlgebraicVia φ x := by
    rintro z x ⟨a, b, hb, -, he⟩
    exact isAlgebraicVia_of_mul_eq a b (fun h => hb (by rw [h]; rfl)) x he
  have halg0 : IsAlgebraicVia φ 0 := isAlgebraicVia_of_mul_eq 0 1 one_ne_zero 0 (by simp)
  have halg1 : IsAlgebraicVia φ 1 := isAlgebraicVia_of_mul_eq 1 1 one_ne_zero 1 (by simp)
  obtain ⟨hX, hT, hxtt, hnewx, hσ, hpos, hzero, hu1⟩ := hnp
  have hxt : ∀ j, IsAlgebraicVia φ (xt j) := fun j => hImgAlg _ _ (hX j).2
  have hmp : 0 < Q.sliceChart.chartRootOrder := hRat.2.1.2.1
  have hxttA : ∀ i, IsAlgebraicVia φ (xtt i) := by
    intro i
    set c := ∏ j, xt j ^ Q.sliceChart.monomialExponent i j
    have hc : IsAlgebraicVia φ c := isAlgebraicVia_prod _ _ fun j _ => isAlgebraicVia_zpow (hxt j) _
    refine isAlgebraicVia_of_isRoot (Polynomial.X ^ Q.sliceChart.chartRootOrder - Polynomial.C c) (X_pow_sub_C_ne_zero hmp c) (fun l => ?_) (xtt i) ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      refine isAlgebraicVia_sub ?_ ?_
      · split_ifs; exacts [halg1, halg0]
      · split_ifs; exacts [hc, halg0]
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, (hxtt i).1, sub_self]
  have hden : ∀ b : Fin Q.sliceChart.r → ℤ, IsAlgebraicVia φ (∏ i, xtt i ^ b i) := fun b =>
    isAlgebraicVia_prod _ _ fun i _ => isAlgebraicVia_zpow (hxttA i) _
  have hnewA : ∀ v, IsAlgebraicVia φ (newF v) := by
    intro v
    rcases v with i | i | o
    · rw [hnewx i]; exact hxttA i
    · obtain ⟨bσ, w, hw, x, hx, -, he⟩ := hσ i
      rw [he]; exact isAlgebraicVia_div (hImgAlg _ _ hx) (hden _)
    · rcases o with _ | p
      · obtain ⟨b1, w, hw, x, hx, -, he⟩ := hu1
        rw [he]; exact isAlgebraicVia_div (hImgAlg _ _ hx) (hden _)
      · by_cases hp : Q.sliceChart.center p = 0
        · obtain ⟨-, hyt, bL, w, s, -, -, -, he⟩ := hzero p hp
          rw [he]; exact isAlgebraicVia_div (hImgAlg _ _ hyt) (hden _)
        · obtain ⟨-, hyt, -, hel, ⟨φ0, hφ0, cF, hcF, hsum⟩, he⟩ := hpos p hp
          rw [he]
          refine isAlgebraicVia_div (isAlgebraicVia_sub (hImgAlg _ _ hyt) ?_) (hden _)

          set Pm := (Q.sliceChart.centerPoly p).map φ0.toRingHom with hPm
          have hind := (truncatedFlow_lifts_mem_and_algebraicIndependent Q hQ p hp (fl p) (gl p) hel N).2.2.2.2
          have hB := (hRat.2.2.1 p).2.2.resolve_left hp
          have hφ0inj : Function.Injective φ0 := by
            have hA : φ0.comp hB.2.2.1.aevalEquiv.toAlgHom = MvPolynomial.aeval
                (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l)) := by
              apply MvPolynomial.algHom_ext
              intro l
              have h1 : hB.2.2.1.aevalEquiv (MvPolynomial.X l) =
                  ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
                Subtype.ext ((hB.2.2.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _))
              rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
              show φ0 (hB.2.2.1.aevalEquiv (MvPolynomial.X l)) = _
              rw [h1, hφ0 l]
            intro a b hab
            have ha := congrArg (fun t => (MvPolynomial.aeval (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) /
              truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l))) t) (rfl : hB.2.2.1.aevalEquiv.symm a = hB.2.2.1.aevalEquiv.symm a)
            have e1 : ∀ c, φ0 c = MvPolynomial.aeval (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l))
                (hB.2.2.1.aevalEquiv.symm c) := fun c => by
              rw [← hA, AlgHom.comp_apply]; show φ0 c = φ0 (hB.2.2.1.aevalEquiv (hB.2.2.1.aevalEquiv.symm c))
              rw [AlgEquiv.apply_symm_apply]
            rw [e1, e1] at hab
            exact hB.2.2.1.aevalEquiv.symm.injective (hind hab)
          have hPm0 : Pm ≠ 0 := (Polynomial.map_ne_zero_iff hφ0inj).mpr hB.2.2.2.1.ne_zero
          have hlc : cF Pm.natDegree ≠ 0 := by
            intro h0
            obtain ⟨a, b, hb, hab, hφab⟩ := hcF Pm.natDegree
            rw [h0, MulZeroClass.mul_zero] at hφab
            have ha0 : a = 0 := hφinj (hφab.trans (_root_.map_zero φ).symm)
            have : Pm.coeff Pm.natDegree = 0 := by rw [hab, ha0]; simp
            exact leadingCoeff_ne_zero.mpr hPm0 this
          let q : Q.ExtendedFractionField[X] := ∑ i ∈ Finset.range (Pm.natDegree + 1), Polynomial.C (cF i) * Polynomial.X ^ i
          have hqc : ∀ i, q.coeff i = if i ≤ Pm.natDegree then cF i else 0 := fun i => by
            simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
          refine isAlgebraicVia_of_isRoot q (fun h0 => hlc ?_) (fun i => ?_) _ ?_
          · have := hqc Pm.natDegree; rw [h0, Polynomial.coeff_zero, if_pos le_rfl] at this; exact this.symm
          · rw [hqc]; split_ifs; exacts [hImgAlg _ _ (hcF i), halg0]
          · simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; exact hsum
  have httA : ∀ j, IsAlgebraicVia φ (ttF j) := fun j => hImgAlg _ _ (hT j).2
  refine ⟨hone, ⟨hInRb, hspan, httF, hnewA, httA⟩, ?_⟩

  choose zF hzF using hInRb
  choose tF htF htc' using httF
  have hinjF := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hspan' : Ideal.span (Set.range zF) = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    rw [← hspan]
    congr 1
    ext r
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, (hzF v).symm⟩
    · rintro ⟨v, hv⟩; exact ⟨v, hinjF ((hzF v).symm.trans hv.symm)⟩
  have htc : ∀ j, ∃ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, MvPowerSeries.constantCoeff (tF j) = ⟨Q.sliceChart.transcendenceBasis j, h⟩ := by
    intro j
    refine ⟨hRat.1.transcendenceBasis_mem j, ?_⟩
    have := htc' j (hRat.1.transcendenceBasis_mem j)
    rw [CodimOne.Local.mvPowerSeries_mem_maximalIdeal_iff, _root_.map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
    exact this
  have hmapAlg : ∀ (z : SliceCompletionWithVariable Q.sliceChart), IsAlgebraicVia φ (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField z) →
      ∃ Pol : Polynomial P.chart.R, Pol.map (Q.βb.comp Q.completionMap) ≠ 0 ∧ (Pol.map (Q.βb.comp Q.completionMap)).eval z = 0 := by
    rintro z ⟨Pol, hP, he⟩
    refine ⟨Pol, (Polynomial.map_ne_zero_iff hΨinj).mpr hP, hinjF ?_⟩
    have e1 : (Pol.map φ).eval (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField z) =
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ((Pol.map (Q.βb.comp Q.completionMap)).eval z) := by
      rw [show φ = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (Q.βb.comp Q.completionMap) from rfl,
        ← Polynomial.map_map (Q.βb.comp Q.completionMap) (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) Pol,
        Polynomial.eval_map (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField), Polynomial.eval₂_hom]
    rw [_root_.map_zero, ← e1, he]
  exact exists_liftedChart_of_isAdmissible Q hN hQ newF ttF zF (fun v => (hzF v).symm) hspan' tF htF htc
    (fun v => hmapAlg _ (by rw [← hzF v]; exact hnewA v)) (fun j => hmapAlg _ (by rw [htF j]; exact httA j))

end B2

end

end Foliation.AllRanks.Local.Slicing
