import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedTiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

namespace HomogeneousIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {V : PerfectCompleteValuation p O}

theorem untiltFieldNorm_cast {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (z : UntiltField V ξ₁) :
    untiltFieldNorm V ξ₂ (cast (congrArg (UntiltField V) h) z) = untiltFieldNorm V ξ₁ z := by
  subst h; rfl

theorem cast_untiltField_sum {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) {ι : Type*} (s : Finset ι) (f : ι → UntiltField V ξ₁) :
    cast (congrArg (UntiltField V) h) (∑ i ∈ s, f i) = ∑ i ∈ s, cast (congrArg (UntiltField V) h) (f i) := by
  subst h; rfl

end

section
variable {Vp : PerfectCompleteValuation p O} {k K : Type u} [CommRing k] [Field K] [Algebra k K] {mt : ℕ} {t : Fin mt → k}

theorem exists_twisted_untiltPoint (Vp : PerfectCompleteValuation p O) {n : ℕ} (G : TorusGrading k K n) (P : UntiltPoint Vp k K t) (θ : Fin n → Oˣ) :
    ∃ (P'' : UntiltPoint Vp k K t) (h : P''.ξ = P.ξ), ∀ u (x : K) (hx : x ∈ P.R), x ∈ G.pc u → ∃ hx'' : x ∈ P''.R,
      cast (congrArg (UntiltField Vp) h) (P''.η ⟨x, hx''⟩) = teichmullerCharValue Vp P.ξ θ u * P.η ⟨x, hx⟩ := by
  obtain ⟨c, hc⟩ := exists_coaction_eq_mul_prod_X_pow n G
  let ψ : (WittVector p O)ˣ →* (UntiltField Vp P.ξ)ˣ :=
    Units.map ((algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)).toMonoidHom.comp
      (Ideal.Quotient.mk (Ideal.span {P.ξ})).toMonoidHom)
  have hψ : ∀ y : (WittVector p O)ˣ, ((ψ y : (UntiltField Vp P.ξ)ˣ) : UntiltField Vp P.ξ) =
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (y : WittVector p O)) := fun y => rfl
  obtain ⟨P'', h, -, heig⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsTwistedUntiltPoint Vp k K t n c P
    (fun m => ψ (Units.map (WittVector.teichmuller p : O →* WittVector p O) (θ m)))
  refine ⟨P'', h, fun u x hx hxu => ?_⟩
  obtain ⟨hx'', e⟩ := heig x u hx (hc u x hxu)
  refine ⟨hx'', ?_⟩
  rw [e, mul_comm]
  congr 1
  unfold teichmullerCharValue
  rw [← hψ, map_prod]
  simp only [map_zpow]

theorem seminorm_eq_untiltFieldNorm_eval {P : UntiltPoint Vp k K t} {x : K} (hx : x ∈ P.R) : P.seminorm x = (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos hx]

theorem seminorm_eq_of_eval_eq_teichmullerCharValue_mul {n : ℕ} {P P'' : UntiltPoint Vp k K t} (h : P''.ξ = P.ξ) {θ : Fin n → Oˣ} {u : Fin n → ℤ} {x : K}
    (hx : x ∈ P.R) (hx'' : x ∈ P''.R)
    (e : cast (congrArg (UntiltField Vp) h) (P''.η ⟨x, hx''⟩) = teichmullerCharValue Vp P.ξ θ u * P.η ⟨x, hx⟩) : P''.seminorm x = P.seminorm x := by
  rw [seminorm_eq_untiltFieldNorm_eval hx, seminorm_eq_untiltFieldNorm_eval hx'', ← untiltFieldNorm_cast h, e, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist).2.2.1,
    untiltFieldNorm_teichmullerCharValue Vp P.dist, one_mul]

end

end HomogeneousIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
