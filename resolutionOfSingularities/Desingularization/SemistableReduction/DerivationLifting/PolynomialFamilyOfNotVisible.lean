import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.PolydiscHullAtFlowStart
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ}

lemma linearIndependent_fin_zero_add_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (x : V) (hx : x ≠ 0) :
    LinearIndependent F (fun _ : Fin (0 + 1) => x) := by
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact linearIndependent_unique_iff.2 hx

theorem hasPolynomialFamily_of_not_isVisible [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : StartPointBaseChange k p) (hLift : ExistsLiftToDiscOfContractive k p) (hIndepReductions : HasIndependentReductionsOfWound k p) (hPrim : StartPointSeparablyClosed k p)
    (hSet0 : TangentSettingAtStartExists k p) (hBeta : FormalGaFlowExists k p) (hCC : ContractionCoeffNormLt k p) (hHull : AffinoidFrames.ExistsHullOver k p)
    (hAlg4 : AffinoidFrames.ExistsOrthonormalFrameExtending k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) (hUofS : AnalyticFrames.ExistsFrameSettingOfTangentSetting k p)
    (hConst : AffinoidFrames.ResidueConstant k p) (hS0 : AffinoidFrames.TensorIsometric k p) (hApproxSubringOfGaFlow : AnalyticFrames.ApproxSubringWithCurveOfFormalGaFlow k p) (hNonemptyApproxSetting : AnalyticFrames.NonemptySettingOfApproxSubringWithCurve k p)
    (hPreArcExists : AnalyticFrames.PreArcExistsOfBoundedDerivations k p) (hPA : PolyActOfPreArcLargeResidue k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hfr : StateFrame k p v t s) (hsj : s ≤ j)
    (Y : LevelData p η t (j + 1) hj .flat) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (hnv : ¬ W.IsVisible) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsFiberSystemWithUnitDisplacement W y Ψ) : HasPolynomialFamily k v := by
  obtain ⟨Z', E', e, H, c, d, he, hη', hc, hd, hcd, hdex⟩ :=
    exists_polydiscHull_at_flowStart hStartBC hIndepReductions hCC hHull hFV hFH v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ hG
  have hprim := hPrim K P v η n t s j hj hη hfr hsj Y W Z'
  obtain ⟨T₀, hTd⟩ := hSet0 K P v η n t s j hj hη hfr hsj Y W Z' hprim
  have hη'v : ∀ g, ‖(Z'.E.i.comp η) g‖ = v g := fun g => by simp [Z'.E.iso, hη]
  let H' : PolydiscHull (Z'.E.i.comp η) ⊤ T₀.B₀ (n - j) := polydiscHullOfIsometricEquiv H e.symm (norm_symm_apply_of_isometric e he) hη' hTd.B
  obtain ⟨l, hl⟩ := hLift K P v η n t s j hj hη hfr hsj Y W Z' (n - j) (expansionOnField H')
    (isContractiveFiberMap_expansionOnField H' hTd.B.symm)
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v η n t s j hj hη hfr hsj Y F Δ hW W Z' y Ψ hG
  obtain ⟨y', hy', hy'ind⟩ := exists_independent_mem_span_of_subst Z'.κ.fieldRange
    (fun h => map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) (fun h : K => H'.ex ⟨h, trivial⟩) hc hd hcd
    (fun h => hdex h) hz hzind
  obtain ⟨hy, -, -⟩ := hG
  let T' : HullSetting p (Z'.E.i.comp η) n 1 (j + 1) (n - j) :=
    { toTangentSetting := T₀
      big := Z'.E.big
      trd := by rw [hTd.B]; exact (trdeg_eq_of_algebraicIndependent_of_isSeparable y hy.1 hy.2).le
      nK := card_eq_trdeg_of_isSeparatingTranscendenceBasis hfr.sep
      ysep := by rw [hTd.B]; exact ⟨y, hy.1, hy.2⟩
      H := H'
      lift := l
      lift_int := hl.1
      lift_L := fun h => subst_taylor_eq_of_isLiftToDisc Z' T₀ hTd _ l hl h
      lift_st := fun i => subst_toDisc_eq_zero_of_isLiftToDisc Z' T₀ hTd _ l hl i
      indep := ⟨y', fun l' => ⟨by
          rw [hTd.K']
          exact Submodule.span_mono (by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩) (hy' l').1, (hy' l').2⟩,
        hy'ind⟩ }
  obtain ⟨horth, hfrm⟩ := hAlg4 K Z'.E.Q v (Z'.E.i.comp η) hfr.vff hfr.thick hη'v n 1 (j + 1) (n - j) T'
  obtain ⟨F', -, -⟩ := hfrm 0 (fun _ => 1) rfl (linearIndependent_fin_zero_add_one _ (by simp))
  have : CharP Z'.E.Q p := charP_of_injective_algebraMap (algebraMap k Z'.E.Q).injective p
  have hConstT : AnalyticFrames.HasFrobeniusApprox T'.toTangentSetting := fun g hg => by
    obtain ⟨c, hc1, hc2⟩ := hConst K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' hfr.vff.1 ⟨F'⟩ g hg
    exact ⟨0, c, hc1, by simpa using hc2⟩
  have hTens : AnalyticFrames.HasTensorNormIterateFrobenius T'.toTangentSetting := fun D =>
    hS0 K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' hfr.vff.1 D
  obtain ⟨U, hUF, -⟩ := hUofS K Z'.E.Q v (Z'.E.i.comp η) n 1 (j + 1) T'.toTangentSetting hfr.vff hfr.thick hη'v
    Z'.E.big F' horth hConstT hTens
  obtain ⟨B⟩ := hBeta K P v η n t s j hj hη hfr hsj Y W hnv Z' T₀ hTd F' U hUF
  exact hPA K v hfr.vff hfr.thick (hPreArcExists K v hfr.vff hfr.thick
    (hNonemptyApproxSetting K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v (hApproxSubringOfGaFlow K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v ⟨B⟩)))

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
