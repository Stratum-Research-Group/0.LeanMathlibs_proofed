import Desingularization.LogResolution.PolydiscSubstitutions.LinearIndependentConst
import Desingularization.LogResolution.PolydiscSubstitutions.FlowStartHull
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

section
variable {k : Type u} [Field k] {p : ℕ}

theorem polyAct_of_not_visible [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : ExistsTaylorChartBaseChange k p) (hLift : ExistsLiftOfCentred k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hPrim : CoeffFieldSeparablyClosedInResidue k p)
    (hSet0 : ExistsCompatibleSetting k p) (hBeta : ExistsNormalFormSeriesOfNotVisible k p) (hCC : ContractionHigherCoeffNormLt k p) (hHull : DeckTransformations.ExistsHull k p)
    (hAlg4 : DeckTransformations.OrthonormalFrameExtension k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystems.FiberSystemHomogeneous k) (hUofS : AnalyticFrames.ExistsFramedSeriesSettingOfSetting k p)
    (hConst : DeckTransformations.ResidueClassesConstant k p) (hS0 : DeckTransformations.TensorFrobeniusIsometric k p) (hExistsCurve : AnalyticFrames.ExistsCurveOfFormalFlow k p) (hStableActionFamily : AnalyticFrames.StableActionImpliesFamily k p)
    (hArcDatumOfBoundedDerivations : AnalyticFrames.ArcDatumOfPFiniteOfBoundedDerivations k p) (hPA : PolyActOfArcDatumCardinality k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
    (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j)
    (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e') (hkap : Y.T.an.kap = G.kap) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (hnv : ¬ W.IsVisible) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsGoodFiberSystem W y Ψ)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))) :
    PolynomialAction k v := by
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hPF : IsPFiniteValued k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr Y.T.big η hη
  have hThk : HasBoundedDerivations k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr
  obtain ⟨Z', E', e, H, c, d, he, hη', hc, hd, hcd, hdex⟩ :=
    exists_hull_at_flowStart hStartBC hIndepReductions hCC hHull hFV hFH v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ hG hH3
  have hprim := hPrim K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z'
  obtain ⟨T₀, hTd⟩ := hSet0 K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z' hprim
  have hη'v : ∀ g, ‖(Z'.E.i.comp η) g‖ = v g := fun g => by simp [Z'.E.iso, hη]
  let H' : PolydiscHull (Z'.E.i.comp η) ⊤ T₀.B₀ (n - j) := hullOfIsometricAlgEquiv H e.symm (norm_symm_apply_of_isometry e he) hη' hTd.B
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z' (n - j) (expansionOfHullTop H')
    (isContractingPolydisc_expansionOfHullTop H' hTd.B.symm)
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z' y Ψ hG
  obtain ⟨y', hy', hy'ind⟩ := exists_mem_span_range_norm_coeff_le_supNorm Z'.κ.fieldRange
    (fun h => map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) (fun h : K => H'.ex ⟨h, trivial⟩) hc hd hcd
    (fun h => hdex h) hz hzind
  let g' : Fin T₀.l ⊕ Fin (n - j) ≃ Fin n :=
    (Equiv.sumCongr (finCongr hTd.l_eq) (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))
  have hys : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T₀.tb fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := by
    have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv g' hfr.sep
    convert this using 1
    funext x; rcases x with i | l
    · show T₀.tb i = t _
      rw [hTd.tb_eq i.1 i.2 (by have h1 := i.2; have h2 := hTd.l_eq; omega)]
      congr 1
    · show t _ = t _
      congr 1
  let T' : SettingWithHull p (Z'.E.i.comp η) n 1 (j + 1) (n - j) :=
    { toUltrametricSetting := T₀
      big := Z'.E.big
      trd := trivial
      nK := by rw [hTd.l_eq]; omega
      ysep := ⟨_, hys⟩
      H := H'
      lift := l
      lift_int := hl.1
      lift_L := fun h => subst_taylor_eq_of_isLiftToFiber Z' T₀ hTd _ l hl h
      lift_st := fun i => subst_baseSeries_eq_zero_of_isLiftToFiber Z' T₀ hTd _ l hl i
      indep := ⟨y', fun l' => ⟨by
          rw [hTd.K']
          exact Submodule.span_mono (by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩) (hy' l').1, (hy' l').2⟩,
        hy'ind⟩ }
  obtain ⟨horth, hfrm⟩ := hAlg4 K Z'.E.Q v G (Z'.E.i.comp η) hfr.vff hfr.thick hη'v
    (cardLtResidueField_range_comp_of_isometry η Z'.E.i Z'.E.iso hSm) n 1 (j + 1) (n - j) T'
  obtain ⟨F', -, -⟩ := hfrm 0 (fun _ => 1) rfl (linearIndependent_const_of_ne_zero _ (by simp))
  have : CharP Z'.E.Q p := charP_of_injective_algebraMap (algebraMap k Z'.E.Q).injective p
  have hConstT : AnalyticFrames.FrobeniusPowApproxCoeffField T'.toUltrametricSetting := fun g hg => by
    obtain ⟨c, hc1, hc2⟩ := hConst K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' ⟨F'⟩ g hg
    exact ⟨0, c, hc1, by simpa using hc2⟩
  have hTens : AnalyticFrames.IsTensorNormAmbient T'.toUltrametricSetting := fun D =>
    hS0 K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' D
  obtain ⟨U, hUF, -⟩ := hUofS K Z'.E.Q v (Z'.E.i.comp η) n 1 (j + 1) T'.toUltrametricSetting hPF hThk hη'v
    Z'.E.big F' horth hConstT hTens
  obtain ⟨B⟩ := hBeta K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W hnv Z' T₀ hTd F' U hUF
  exact hPA K v hPF hThk (hArcDatumOfBoundedDerivations K v hPF hThk
    (hStableActionFamily K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v (hExistsCurve K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v ⟨B⟩)))

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
