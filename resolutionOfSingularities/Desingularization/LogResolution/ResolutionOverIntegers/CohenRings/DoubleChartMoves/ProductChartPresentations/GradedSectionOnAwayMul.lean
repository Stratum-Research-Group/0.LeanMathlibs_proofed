import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousOfWeight
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

namespace AwayMapMul

variable {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H₁ F : MvPolynomial (Fin N1) Rb)

lemma isUnit_algebraMap_away_mul : IsUnit (algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away (H₁ * F)) H₁) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right H₁ F)) (IsLocalization.Away.algebraMap_isUnit (H₁ * F))

noncomputable def awayMapMul : Localization.Away H₁ →+* Localization.Away (H₁ * F) :=
  IsLocalization.Away.lift H₁ (isUnit_algebraMap_away_mul H₁ F)

@[simp] lemma awayMapMul_algebraMap (P : MvPolynomial (Fin N1) Rb) :
    awayMapMul H₁ F (algebraMap _ _ P) = algebraMap _ (Localization.Away (H₁ * F)) P :=
  IsLocalization.Away.lift_eq _ _ _

lemma span_C_le_comap_awayMapMul : Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) (MvPolynomial.C πb)} ≤
    (Ideal.span {algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away (H₁ * F)) (MvPolynomial.C πb)}).comap
      (awayMapMul H₁ F) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, awayMapMul_algebraMap]
  exact Ideal.mem_span_singleton_self _

noncomputable def awayQuotientMapMul : AwayModUniformizer πb H₁ →+* AwayModUniformizer πb (H₁ * F) :=
  Ideal.quotientMap _ (awayMapMul H₁ F) (span_C_le_comap_awayMapMul πb H₁ F)

@[simp] lemma quotientAwayMapMul_mk (x : Localization.Away H₁) :
    awayQuotientMapMul πb H₁ F (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (awayMapMul H₁ F x) := Ideal.quotientMap_mk

end AwayMapMul

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.AwayMapMul in
theorem existsGradedSectionOnAwayMul : ExistsGradedSectionOnAwayMul.{u} := by
  intro Rb _ πb E _ N1 nB M W _ pc pcE wβ q bP τ h' th ε H₁ F k f s₁ sb₁ sb₁' θB₁ hR hε hH₁ hcc hw1 hs₁ hsb hθ hwF hf hf1
  obtain ⟨hW, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.mulPolyWeightZeroConstCoeffOneMod Rb πb N1 W pc wβ H₁ F k f hR.pcOK hcc hw1 hwF hf hf1
  refine ⟨hW, hc, (awayQuotientMapMul πb H₁ F).comp s₁, (awayQuotientMapMul πb H₁ F).comp sb₁, (awayQuotientMapMul πb H₁ F).comp sb₁',
    fun m => awayMapMul H₁ F (θB₁ m), ?_, ?_, ?_⟩
  · intro e x hx
    rw [RingHom.comp_apply, hs₁ e x hx, quotientAwayMapMul_mk, awayMapMul_algebraMap]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RingHom.comp_assoc, h1]
    · intro c
      rw [RingHom.comp_apply, h2 c, quotientAwayMapMul_mk, awayMapMul_algebraMap]
    · intro z P hz
      rw [RingHom.comp_apply, h3 z P hz, quotientAwayMapMul_mk, awayMapMul_algebraMap]
    · rw [RingHom.comp_assoc, h4, ← RingHom.comp_assoc]
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, h5 c, RingHom.map_neg]
    · rw [RingHom.comp_assoc, h6]
  · intro m
    refine ⟨?_, ?_⟩
    · rw [← quotientAwayMapMul_mk, hθ m]; rfl
    · intro j P hP
      have := congrArg (awayMapMul H₁ F) hP
      rw [map_mul, map_pow, awayMapMul_algebraMap, awayMapMul_algebraMap] at this
      rw [map_mul, map_mul, map_pow, mul_pow, ← mul_assoc]
      exact congrArg (· * _) this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
