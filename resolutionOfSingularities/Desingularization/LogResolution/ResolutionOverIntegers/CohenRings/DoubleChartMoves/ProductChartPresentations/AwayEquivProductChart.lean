import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AwayEquivProductChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

theorem awayEquivProductChart : AwayEquivProductChart.{u} := by
  intro kb Kb KY _ _ _ _ _ N1 ib β Rb H πb hind hH
  classical
  obtain ⟨e0, hC, hX⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.awayEquivProductChart.{u} kb Kb KY N1 ib β Rb H hind hH
  let e : Localization.Away H ≃+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H) := e0
  let πA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H) :=
    e (algebraMap _ _ (MvPolynomial.C πb : MvPolynomial (Fin N1) Rb))
  have hle : Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H) (MvPolynomial.C πb)} ≤
      (Ideal.span {πA}).comap e.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  refine ⟨πA, e.toRingHom, Ideal.quotientMap _ e.toRingHom hle, hC πb, e.bijective, ?_, ?_⟩
  · intro P
    let f₁ : MvPolynomial (Fin N1) Rb →+* KY :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (evalPoly ib β H)).val.toRingHom.comp
        (e.toRingHom.comp (algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H)))
    let f₂ : MvPolynomial (Fin N1) Rb →+* KY :=
      MvPolynomial.eval₂Hom (ib.toRingHom.comp Rb.val.toRingHom) β
    have hf : f₁ = f₂ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [f₁, f₂, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact hC r
      · intro i
        simp only [f₁, f₂, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact hX i
    have h1 := congrArg (fun g => g P) hf
    simp only [f₁, f₂, RingHom.comp_apply] at h1
    show _ = MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) P)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact h1.trans (by simp [MvPolynomial.coe_eval₂Hom])
  · intro x
    exact Ideal.quotientMap_mk

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
