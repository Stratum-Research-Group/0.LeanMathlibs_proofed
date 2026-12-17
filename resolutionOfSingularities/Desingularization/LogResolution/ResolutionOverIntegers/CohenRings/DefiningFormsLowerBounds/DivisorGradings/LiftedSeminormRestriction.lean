import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinateUnitPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

section
variable {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D) {wH : LocalSeminorm Λ D.H.K} {w'' : LocalSeminorm Λ (D.XT.KT D.j)} {w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))}
  (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (hTu : IsUnitIn w'.R (D.XT.T D.j))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.residueToSupport : wH.R →+* w''.R :=
  (D.xm.ρ.toRingHom.comp (Subalgebra.inclusion hov.1).toRingHom).codRestrict w''.R
    (fun a => by rw [hov.2.1]; exact ⟨⟨a, hov.1 a.2⟩, a.2, rfl⟩)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.residueToSupport_surjective : Function.Surjective (residueToSupport hov) := by
  rintro ⟨y, hy⟩
  have hy' := hy
  rw [hov.2.1] at hy'
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy'
  exact ⟨⟨x, hx⟩, rfl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.evalTorusCoordinate_eq_evalAtT_map (Q : (wH.R)[X]) : evalTorusCoordinate hov.1 Q = evalAtT w'' (D.XT.T D.j) (Q.map (residueToSupport hov)) := by
  have h : (evalAtT w'' (D.XT.T D.j)).comp (mapRingHom (residueToSupport hov)) = evalTorusCoordinate hov.1 := by
    apply Polynomial.ringHom_ext
    · intro a
      show evalAtT w'' (D.XT.T D.j) ((C a).map (residueToSupport hov)) = evalTorusCoordinate hov.1 (C a)
      rw [Polynomial.map_C, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_C, evalTorusCoordinate, coe_eval₂RingHom, eval₂_C, liftHom_apply]
      rfl
    · show evalAtT w'' (D.XT.T D.j) (X.map (residueToSupport hov)) = evalTorusCoordinate hov.1 X
      rw [Polynomial.map_X, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X, evalTorusCoordinate, coe_eval₂RingHom, eval₂_X]
  exact (RingHom.congr_fun h Q).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointOverResidue_liftedSeminorm [IsNoetherianRing Λ] (hw' : w'.R ∈ (D.XT.FX (D.j + 1)).X) (hw'' : w''.R ∈ (D.XT.FX D.j).X) :
    PointOverResidue P.ξ P.fiberResidueMap (liftedSeminorm P hov hres hTu) w' := by
  refine ⟨localRingOfLift_le P hov, ?_, fun x hxR => liftedSeminorm_toFun P hov hres hTu x.2 hxR⟩
  ext y
  constructor
  · intro hy
    obtain ⟨A'', Q'', hQ'', he⟩ := point_le_of_isUnitIn_torusCoordinate D.XT D.j w' w'' hw' hw'' hres hTu hy
    obtain ⟨A, rfl⟩ := Polynomial.map_surjective _ (residueToSupport_surjective hov) A''
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ (residueToSupport_surjective hov) Q''
    have hQ : IsUnitIn w'.R (evalTorusCoordinate hov.1 Q) := by rw [evalTorusCoordinate_eq_evalAtT_map]; exact hQ''
    have hxR : evalAtT wH D.Tp A / evalAtT wH D.Tp Q ∈ liftedSupport w' hov := ⟨A, Q, hQ, rfl⟩
    have hxξ := localRingOfLift_le P hov hxR
    refine Subalgebra.mem_map.mpr ⟨⟨_, hxξ⟩, hxR, ?_⟩
    rw [pointResidue_div_eval P hov hxξ hQ rfl, evalTorusCoordinate_eq_evalAtT_map, evalTorusCoordinate_eq_evalAtT_map, he]
  · intro hy
    obtain ⟨x, hxR, rfl⟩ := Subalgebra.mem_map.mp hy
    exact fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu x.2 hxR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm_restrictsTo : (liftedSeminorm P hov hres hTu).RestrictsTo wH := by
  have hK : ∀ a : D.H.K, algebraMap D.H.K D.Hp.K a ∈ liftedSupport w' hov ↔ a ∈ wH.R :=
    algebraMap_mem_polynomialFractionRing_iff (evalTorusCoordinate_mem hov.1 hov hres hTu) (isLocalSubalgebra_point w') (evalTorusCoordinate_C_not_isUnitIn hov.1 hov hres)
  refine ⟨?_, fun f => ?_⟩
  · ext a; exact (hK a).symm
  · by_cases hf : f ∈ wH.R
    · rw [liftedSeminorm_toFun P hov hres hTu (algebraMap_mem P ⟨f, hov.1 hf⟩) ((hK f).2 hf)]
      rw [show P.fiberResidueMap ⟨algebraMap D.H.K D.Hp.K f, _⟩ = _ from pointResidue_algebraMap P ⟨f, hov.1 hf⟩, ← hres.2]
      exact hov.2.2 ⟨f, hov.1 hf⟩ hf
    · rw [wH.junk f hf, (liftedSeminorm P hov hres hTu).junk]
      exact fun h => hf ((hK f).1 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm_point_mem_space [IsNoetherianRing Λ] (hwH : wH.R ∈ D.H.F.X) (hoff : (1 : D.H.K) ∈ D.H.F.π wH.R) :
    (liftedSeminorm P hov hres hTu).R ∈ D.Hp.F.X := by
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hgr : GradingProperties Λ := gradingProperties_of_chartAxioms Λ hb
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hwA, h12, h21⟩ := exists_isRadiusTorsorChartData_of_one_mem hb hgr D.H.F.inv D.thyp hwH hoff
  obtain ⟨hIL, -, -, -, hFr, hIC, -⟩ := hb.pt ⟨A, hRadiusTorsorChartData.1, hwA⟩
  haveI : IsLocalRing wH.R := hb.loc_iff.1 hIL
  haveI := hFr
  haveI := hIC
  obtain ⟨hm₁, hm₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData D.thyp.2.2.2.2.2 D.thyp.2.2.2.2.1 hRadiusTorsorChartData hwA
  have hAw : A ≤ wH.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hwA
  have hTX : IsUnitIn w'.R (evalTorusCoordinate hov.1 X) := by rw [evalTorusCoordinate, coe_eval₂RingHom, eval₂_X]; exact hTu
  have hmem := polynomialFractionRing_mem_spec_radiusTorsorChart (ψ := evalTorusCoordinate hov.1) (W := w'.R) (hT := D.isRadiusTorsorFrame.1) hb D.isRadiusTorsorFrame.2.1
    (evalTorusCoordinate_mem hov.1 hov hres hTu) (isLocalSubalgebra_point w') hTX (r := D.S.radiusExponent) (by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega) hm₁ hm₂ hAw
    (hb.spec_iff.1 hwA).2.2 h12 (hAw h21)
  rw [liftedSeminorm_point, D.isRadiusTorsorFrame.2.2.1]
  exact ⟨A, m₁, m₂, hRadiusTorsorChartData, hmem⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm_torsorCoordinate : (liftedSeminorm P hov hres hTu).v D.Tp = w'.v (D.XT.T D.j) := by
  rw [liftedSeminorm_toFun P hov hres hTu (torsorCoordinate_mem P) T_mem_polynomialFractionRing, pointResidue_torsorCoordinate]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
