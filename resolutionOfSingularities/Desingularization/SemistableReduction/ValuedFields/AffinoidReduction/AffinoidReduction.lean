import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ClosedSubfield
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

set_option maxHeartbeats 1600000 in
theorem reduction_finiteType_of_affinoid {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hIF : IntegralClosureFinite.{u} p) (hStableMaximalIdeals : StableMaximalIdeals.{u} p) (hMT : MinimalTateGenerators.{u}) (hRootsOfUnityIntegral : RootsOfUnityIntegral.{u} p)
    (hAC : AffineReduction.{u} p) (hRF : ResidueFieldProperties k p) : AffineSemistableReduction k p := by
  intro K P _ _ _ _ _ η n n' j m T hK M h A hWeightFrame hReductionFinite
  have hR : RestrictedSeriesData T := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hRF K P η n n' j m T hK
    exact ⟨h1, h2, h3, h4, h5⟩
  haveI : CharP P p := charP_quotient (k := k)
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  obtain ⟨wb, s, bb, hwb, hind, hfin, hbbR, hspan⟩ := isIntegral_apply hR hWeightFrame hIF hReductionFinite
  obtain ⟨W, hW, hWr⟩ := exists_lift_of_norm_le_one hR hWeightFrame wb hwb
  set wK : Fin m → T.KK := fun i => evalExtension (W i) (fun I => (hW i I).1) (coordinateInField hWeightFrame) with hwK
  set w : Fin m → P := fun i => (wK i : P) with hw
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull.norm_eval_le hR hWeightFrame (W i) (hW i)
  have hwS : ∀ i, w i ∈ baseSet T.toReductionSetting := fun i => eval_mem_unitBall hWeightFrame (W i) _
  have hwA : ∀ i, w i ∈ T.toReductionSetting.ambientAlgebra := fun i => mem_affinoidSubalgebra_of_mem_integralSubring (hwS i)
  have hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (wK i)) :=
    fun i => (hWr i).symm
  have hindk0 : AlgebraicIndependent (baseField T.K') wb := hind.restrictScalars Subtype.val_injective
  have hG : GaussLemma T.K' w := gaussNorm_eq_of_lift hR wK hw1 wb hwr hindk0
  choose yb hybA hyb1 hybr using fun i => hbbR i
  have happ := exists_polynomial_approximation hR wb wK hw1 hwA hwr bb yb hybA hyb1 hybr hspan
  set Kc : Subfield P := (Rationality T.K' w).topologicalClosure with hKcdef
  have hKc : (Kc : Set P) = closure (Rationality T.K' w : Set P) := rfl
  obtain ⟨y, -, hy⟩ := T.ysep
  have hwFF : ∀ i, w i ∈ fractionField η T.K' := fun i => integralSubring_le_residueExtension _ _ (hwS i)
  obtain ⟨D, θ, hθ⟩ := span_residueExtension T.B₀ T.B₀_le y hy w hwFF (algebraicIndependent_of_gaussNorm hG)
  have hθ' : ∀ z ∈ Subfield.closure (baseSet T.toReductionSetting : Set P),
      z ∈ Submodule.span (Rationality T.K' w) (Set.range θ) := by
    intro z hz
    refine hθ z ?_
    have : Subfield.closure (baseSet T.toReductionSetting : Set P) ≤ (fractionField η T.K').toSubfield :=
      Subfield.closure_le.2 fun c hc => integralSubring_le_residueExtension _ c hc
    exact this hz
  obtain ⟨d, e, he, horth, hspanE⟩ := exists_stableBasis hStableMaximalIdeals T.K' T.u w T.sph (valuation_apply_of T.toReductionSetting) T.opb hG
    (baseSet T.toReductionSetting) (fun c hc => generator_mem_integralSubring hc) hwS θ hθ' Kc hKc
  set eK : Fin d → T.KK := fun i => ⟨e i, hR.sub _ (mem_affinoidSubalgebra_of_mem_integralSubring (he i).1)⟩ with heK
  have hspanE' : ∀ z ∈ T.toReductionSetting.ambientAlgebra, z ∈ Submodule.span Kc (Set.range fun i => (eK i : P)) :=
    fun z hz => hspanE z hz
  have hunit := minpoly_coeff_isUnit (k := k) (K := K) (P := P) (p := p) hR hMT hRootsOfUnityIntegral wK hw1 hwA wb hwr
    hind hfin Kc hKc eK hspanE'
  have hKK : T.K' ≤ Kc := fun c hc =>
    Subfield.le_topologicalClosure _ ((le_sup_left : T.K' ≤ Rationality T.K' w) hc)
  have hall := minpoly_coeff_mem_integers T.K' extension_surjective w Kc hKK (ambientSubalgebra T.toReductionSetting)
    (fun c hc => mem_affinoidSubalgebra_of_mem_integralSubring (generator_mem_integralSubring hc)) hunit
  have hdec := hAC P T.K' Kc (ambientSubalgebra T.toReductionSetting) j T.u T.opb m d s w e (fun i => (yb i : P))
    (isClosed_subfield T.toReductionSetting) extension_surjective hG hKc (isClosed_affinoidSubalgebra T.toReductionSetting)
    (fun c hc => mem_affinoidSubalgebra_of_mem_integralSubring (generator_mem_integralSubring hc)) hwA (fun i => ⟨mem_affinoidSubalgebra_of_mem_integralSubring (he i).1, (he i).2⟩)
    (fun i => ⟨hybA i, hyb1 i⟩) horth hspanE hall happ
  have hWx : (fun l => MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l)) = w := by
    funext i
    exact (coe_evalAt (T := T) (W i) (fun I => (hW i I).1) (coordinateInField hWeightFrame)).symm
  refine ⟨W, s, fun i => (yb i : P), hW, ?_, fun i => ⟨hybA i, hyb1 i⟩, ?_⟩
  · rw [hWx]
    exact hG
  · rw [hWx]
    exact hdec

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
