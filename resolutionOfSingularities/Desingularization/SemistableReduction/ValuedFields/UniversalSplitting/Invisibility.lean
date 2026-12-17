import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.HullBase
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ}

lemma eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (x : V) (hx : x ≠ 0) :
    LinearIndependent F (fun _ : Fin (0 + 1) => x) := by
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact linearIndependent_unique_iff.2 hx

theorem invisible_smul [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [Fact p.Prime] [CharP k p]
    (hStartBC : initialDataBaseChange k p) (hLift : liftSeries k p) (hJacobian : JacobianHypothesis k p) (hPrim : PrimitiveSeries k p)
    (hSet0 : ExistsReductionSetting k p) (hBeta : ExistsExponent k p) (hCC : FiberConnectedComponents k p) (hHull : AffineSemistableModels.ConvexHullProperty k p)
    (hAlg4 : AffineSemistableModels.ChartAlgebra k p) (hFV : HullDynamics.fiberVolume k p) (hFH : HullDynamics.fiberHom k) (hFrameOfLiftedReduction : AnalyticFrame.ofLiftedReductionData k p)
    (hConst : AffineSemistableModels.ConstantExtension k p) (hS0 : AffineSemistableModels.TensorProductStable k p) (hCurveActionData : AnalyticFrame.curveActionDataOfEquivariant k p) (hOrthogonalBasis : AnalyticFrame.orthogonalBasisDataOfCurveAction k p)
    (hSemistableReduction : AnalyticFrame.ExistsSemistableReduction k p) (hPA : NormalizedPreArcToAction k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hfr : Frame k p v t s) (hsj : s ≤ j)
    (Y : ChartDatum p η t (j + 1) hj .flat) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) (hW : Δ.IsWound)
    (W : FlowDatum Y) (hnv : ¬ W.IsVisible) (Z : InitialData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] series (n - j) P)
    (hG : HasGoodFibers W y Ψ) : PolynomialAction k v := by
  obtain ⟨Z', E', e, H, c, d, he, hη', hc, hd, hcd, hdex⟩ :=
    hull_base hStartBC hJacobian hCC hHull hFV hFH v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ hG
  have hprim := hPrim K P v η n t s j hj hη hfr hsj Y W Z'
  obtain ⟨T₀, hTd⟩ := hSet0 K P v η n t s j hj hη hfr hsj Y W Z' hprim
  have hη'v : ∀ g, ‖(Z'.E.i.comp η) g‖ = v g := fun g => by simp [Z'.E.iso, hη]
  let H' : NormalHull (Z'.E.i.comp η) ⊤ T₀.B₀ (n - j) := normalHullTransfer H e.symm (iso_symm e he) hη' hTd.B
  obtain ⟨l, hl⟩ := hLift K P v η n t s j hj hη hfr hsj Y W Z' (n - j) (extensionField H')
    (center_of_hull H' hTd.B.symm)
  obtain ⟨z, hz, hzind⟩ := hJacobian K P v η n t s j hj hη hfr hsj Y F Δ hW W Z' y Ψ hG
  obtain ⟨y', hy', hy'ind⟩ := algebraicIndependent_hull Z'.κ.fieldRange
    (fun h => map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) (fun h : K => H'.ex ⟨h, trivial⟩) hc hd hcd
    (fun h => hdex h) hz hzind
  obtain ⟨hy, -, -⟩ := hG
  let T' : LiftedReductionData p (Z'.E.i.comp η) n 1 (j + 1) (n - j) :=
    { toReductionSetting := T₀
      big := Z'.E.big
      trd := by rw [hTd.B]; exact (trdeg_eq y hy.1 hy.2).le
      nK := trdeg_adjoin hfr.sep
      ysep := by rw [hTd.B]; exact ⟨y, hy.1, hy.2⟩
      H := H'
      lift := l
      lift_int := hl.1
      lift_L := fun h => lift_field Z' T₀ hTd _ l hl h
      lift_st := fun i => lift_spec Z' T₀ hTd _ l hl i
      indep := ⟨y', fun l' => ⟨by
          rw [hTd.K']
          exact Submodule.span_mono (by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩) (hy' l').1, (hy' l').2⟩,
        hy'ind⟩ }
  obtain ⟨horth, hfrm⟩ := hAlg4 K Z'.E.Q v (Z'.E.i.comp η) hfr.vff hfr.thick hη'v n 1 (j + 1) (n - j) T'
  obtain ⟨F', -, -⟩ := hfrm 0 (fun _ => 1) rfl (eq_one _ (by simp))
  have : CharP Z'.E.Q p := charP_of_injective_algebraMap (algebraMap k Z'.E.Q).injective p
  have hConstT : AnalyticFrame.constantTransition T'.toReductionSetting := fun g hg => by
    obtain ⟨c, hc1, hc2⟩ := hConst K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' hfr.vff.1 ⟨F'⟩ g hg
    exact ⟨0, c, hc1, by simpa using hc2⟩
  have hTens : AnalyticFrame.tensorIsoOf T'.toReductionSetting := fun D =>
    hS0 K Z'.E.Q (Z'.E.i.comp η) n 1 (j + 1) (n - j) T' hfr.vff.1 D
  obtain ⟨U, hUF, -⟩ := hFrameOfLiftedReduction K Z'.E.Q v (Z'.E.i.comp η) n 1 (j + 1) T'.toReductionSetting hfr.vff hfr.thick hη'v
    Z'.E.big F' horth hConstT hTens
  obtain ⟨B⟩ := hBeta K P v η n t s j hj hη hfr hsj Y W hnv Z' T₀ hTd F' U hUF
  exact hPA K v hfr.vff hfr.thick (hSemistableReduction K v hfr.vff hfr.thick
    (hOrthogonalBasis K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v (hCurveActionData K Z'.E.Q v (Z'.E.i.comp η) (j + 1) U hη'v ⟨B⟩)))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
