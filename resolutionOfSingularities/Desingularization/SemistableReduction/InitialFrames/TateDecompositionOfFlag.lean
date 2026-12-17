import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.CoeffFieldClosed
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum Desingularization.SemistableReduction.AffinoidFrames.TateClosure Desingularization.NilpotentDerivations.Reduction

set_option maxHeartbeats 1600000 in
theorem tateDecompositionOfFlag_of_restrictionIsometric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hIF : ExistsFiniteNoetherNormalization.{u} p) (hStabilityOverMaximal : StabilityOverMaximal.{u} p) (hMT : MinpolyMemTate.{u}) (hMinpolyMemTateOfMaximal : MinpolyMemTateOfMaximal.{u} p)
    (hAC : TateDecompositionOfFiniteReduction.{u} p) (hRF : RestrictionIsometric k p) : TateDecompositionOfFlag k p := by
  intro K P _ _ _ _ _ η n n' j m T hK M h A hOrthonormalFlag hReductionFinite
  have hR : RestrictionProperties T := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hRF K P η n n' j m T hK
    exact ⟨h1, h2, h3, h4, h5⟩
  haveI : CharP P p := charP_of_charP_base (k := k)
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  obtain ⟨wb, s, bb, hwb, hind, hfin, hbbR, hspan⟩ := exists_noetherNormalization_reductionSubalgebra hR hOrthonormalFlag hIF hReductionFinite
  obtain ⟨W, hW, hWr⟩ := exists_evalAmbient_lift_of_mem_adjoin_flagBasisReduction hR hOrthonormalFlag wb hwb
  set wK : Fin m → T.KK := fun i => evalAmbient (W i) (fun I => (hW i I).1) (flagBasisAmbient hOrthonormalFlag) with hwK
  set w : Fin m → P := fun i => (wK i : P) with hw
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => norm_evalAmbient_flagBasisAmbient_le_one hR hOrthonormalFlag (W i) (hW i)
  have hwS : ∀ i, w i ∈ generatedSubring T.toTangentSetting := fun i => evalAmbient_flagBasisAmbient_mem_generatedSubring hOrthonormalFlag (W i) _
  have hwA : ∀ i, w i ∈ T.toTangentSetting.adjoinClosure := fun i => mem_adjoinClosure_of_mem_generatedSubring (hwS i)
  have hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (wK i)) :=
    fun i => (hWr i).symm
  have hindk0 : AlgebraicIndependent (residueSubfield T.K') wb := hind.restrictScalars Subtype.val_injective
  have hG : IsGaussVariables T.K' w := isGaussVariables_of_algebraicIndependent_reduction hR wK hw1 wb hwr hindk0
  choose yb hybA hyb1 hybr using fun i => hbbR i
  have happ := exists_memTateAlgebra_combination_norm_sub_lt_one hR wb wK hw1 hwA hwr bb yb hybA hyb1 hybr hspan
  set Kc : Subfield P := (adjoinSubfield T.K' w).topologicalClosure with hKcdef
  have hKc : (Kc : Set P) = closure (adjoinSubfield T.K' w : Set P) := rfl
  obtain ⟨y, -, hy⟩ := T.ysep
  have hwFF : ∀ i, w i ∈ compositum η T.K' := fun i => mem_compositum_of_mem_generatedSubring _ _ (hwS i)
  obtain ⟨D, θ, hθ⟩ := exists_finite_span_compositum T.B₀ T.B₀_le y hy w hwFF (algebraicIndependent_of_isGaussVariables hG)
  have hθ' : ∀ z ∈ Subfield.closure (generatedSubring T.toTangentSetting : Set P),
      z ∈ Submodule.span (adjoinSubfield T.K' w) (Set.range θ) := by
    intro z hz
    refine hθ z ?_
    have hle : Subfield.closure (generatedSubring T.toTangentSetting : Set P) ≤ (compositum η T.K').toSubfield :=
      Subfield.closure_le.2 fun c hc => mem_compositum_of_mem_generatedSubring _ c hc
    exact hle hz
  obtain ⟨d, e, he, horth, hspanE⟩ := exists_orthogonal_basis_closure_of_stabilityOverMaximal hStabilityOverMaximal T.K' T.u w T.sph (exists_mem_coeffField_norm_eq_forall_exists_pow_eq T.toTangentSetting) T.opb hG
    (generatedSubring T.toTangentSetting) (fun c hc => mem_generatedSubring_of_mem_coeffField hc) hwS θ hθ' Kc hKc
  set eK : Fin d → T.KK := fun i => ⟨e i, hR.sub _ (mem_adjoinClosure_of_mem_generatedSubring (he i).1)⟩ with heK
  have hspanE' : ∀ z ∈ T.toTangentSetting.adjoinClosure, z ∈ Submodule.span Kc (Set.range fun i => (eK i : P)) :=
    fun z hz => hspanE z hz
  have hunit := memTateAlgebra_one_minpoly_coeff_of_norm_le_one (k := k) (K := K) (P := P) (p := p) hR hMT hMinpolyMemTateOfMaximal wK hw1 hwA wb hwr
    hind hfin Kc hKc eK hspanE'
  have hKK : T.K' ≤ Kc := fun c hc =>
    Subfield.le_topologicalClosure _ ((le_sup_left : T.K' ≤ adjoinSubfield T.K' w) hc)
  have hall := exists_memTateAlgebra_minpoly_coeff T.K' exists_mem_coeffField_norm_eq w Kc hKK (adjoinClosureSubring T.toTangentSetting)
    (fun c hc => mem_adjoinClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField hc)) hunit
  have hdec := hAC P T.K' Kc (adjoinClosureSubring T.toTangentSetting) j T.u T.opb m d s w e (fun i => (yb i : P))
    (isClosed_coeffField T.toTangentSetting) exists_mem_coeffField_norm_eq hG hKc (isClosed_adjoinClosure T.toTangentSetting)
    (fun c hc => mem_adjoinClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField hc)) hwA (fun i => ⟨mem_adjoinClosure_of_mem_generatedSubring (he i).1, (he i).2⟩)
    (fun i => ⟨hybA i, hyb1 i⟩) horth hspanE hall happ
  have hWx : (fun l => MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l)) = w := by
    funext i
    exact (coe_evalAmbient (T := T) (W i) (fun I => (hW i I).1) (flagBasisAmbient hOrthonormalFlag)).symm
  refine ⟨W, s, fun i => (yb i : P), hW, ?_, fun i => ⟨hybA i, hyb1 i⟩, ?_⟩
  · rw [hWx]
    exact hG
  · rw [hWx]
    exact hdec

end Desingularization.SemistableReduction.AffinoidFrames
