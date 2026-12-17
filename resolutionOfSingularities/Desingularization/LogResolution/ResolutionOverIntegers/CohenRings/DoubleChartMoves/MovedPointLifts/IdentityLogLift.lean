import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartMoveComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivationsExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.GradedDataBaseLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u w

namespace IdentityLogLift
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates 

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.idLogLift (p : ℕ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C where
  Φ := RingHom.id S
  a := fun i l => if i = l ∧ l ∈ C.xs then 1 else 0
  a_zero := fun i l hl => by simp [hl]
  u := fun _ => 1
  u_unit := fun _ => isUnit_one
  hx := fun i hi => by
    rw [mul_one, RingHom.id_apply, Finset.prod_eq_single i]
    · simp [hi]
    · intro l _ hl
      have : ¬ (i = l ∧ l ∈ C.xs) := fun h => hl h.1.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  v := 1
  v_unit := isUnit_one
  map_equation_eq_unit_mul := by simp
  wπ := 1
  wπ_unit := isUnit_one
  hπ := by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.normalizedLogJacobian_idLogLift_mul_refinementCoordFactor (p : ℕ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (D : Fin n → Derivation ℤ S S) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IsPartialDerivations C D) (i l : Fin n) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian (idLogLift p C) D i l * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C) (C'' := C) (RingHom.id S) (Equiv.refl (Fin n)) l =
      (1 : Matrix (Fin n) (Fin n) S) i l := by
  have hρ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := C) (C'' := C) (RingHom.id S) (Equiv.refl (Fin n)) l = 1 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor
    split_ifs with h
    · rfl
    · simp [StrictLogChart.logFactor, h]
  rw [hρ, mul_one, Matrix.one_apply]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian
  by_cases hi : i ∈ C.xs
  · rw [if_pos hi]
    have h1 : D l ((idLogLift p C).u i) = 0 := by
      show D l 1 = 0
      exact Derivation.map_one_eq_zero _
    have ha : (idLogLift p C).a i l = if i = l ∧ l ∈ C.xs then 1 else 0 := rfl
    rw [h1, ha, mul_zero, zero_mul, add_zero]
    by_cases hil : i = l
    · subst hil; simp [hi]
    · simp [hil]
  · rw [if_neg hi]
    have hΦ : (idLogLift p C).Φ (C.coord i) = C.coord i := rfl
    rw [hΦ, hD l i]
    by_cases hil : i = l
    · subst hil; simp [StrictLogChart.logFactor, hi]
    · have : ¬ l = i := fun h => hil h.symm
      simp [hil, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.sum_map_one_apply_mul {R : Type*} [CommRing R] (f : S →+* R) (β : Fin n → R) (i : Fin n) :
    ∑ l, f ((1 : Matrix (Fin n) (Fin n) S) i l) * β l = β i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    have : ¬ i = l := fun h => hl h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ i) h

end IdentityLogLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.isBaseTransitionMatrixOne (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsBaseTransitionMatrixOne k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN _ _ _ hAC _ r₁ R₁ D
  intro _ P j₁ τ₁ j₂ τ₂ hj₁ hj₂ _ β β' hβ jb jb' hm hm' hd hd' Q τb j'' τ'' hQb hQ''
  obtain ⟨τB, hB₁, hv₁, hdist₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.gradedDataBaseLiftIsLift k K K' p t F₀ N X' V O Vp hAC r₁ R₁ D P j₁ τ₁ hj₁
  obtain ⟨τB₂, hB₂, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.gradedDataBaseLiftIsLift k K K' p t F₀ N X' V O Vp hAC r₁ R₁ D P j₂ τ₂ hj₂
  obtain ⟨Dp, hDp⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsUniquePartialDerivations p D.cB.n D.cB.S D.cB.C).1
  have hcong : ∀ i, β' i - β i ∈ Ideal.span {∏ i, τ₁ i ^ D.c.C.α i} := by
    intro i
    have h := hβ i
    rw [pow_zero, one_mul] at h
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.sum_map_one_apply_mul ((WittVector.constantCoeff : WittVector p O →+* O).comp j₁) β i
    simp only [RingHom.comp_apply] at e
    rwa [e] at h
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.chartMoveComparison Vp D.cB.n D.cB.n D.cB.n D.cB.S D.cB.S D.cB.S hAC D.cB.C D.cB.C D.cB.C (RingHom.id _)
    (Equiv.refl _) ⟨fun _ => rfl, fun _ h => h⟩ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.idLogLift p D.cB.C) Dp hDp N (j₁.comp D.B.L.Φ) jb (j₂.comp D.B.L.Φ) jb' j'' jb
    τB τb τB₂ τ'' β β' (∏ i, τ₁ i ^ D.c.C.α i) 1 1 hN hB₁.2.1 hdist₁ hB₂.2.1 ?_ ?_ ?_ hv₁.symm τB ?_ hv₁ ?_
    (fun _ => Vp.le_one _) (fun _ => Vp.le_one _) ?_ hm' hd' hQb.2.1 hd (RingHom.comp_id _) hm.1 hQ''.2.1 ?_
  · intro s
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.sub_mem_span_definingEquation D.cB _ P _ _ τB₂ τB hB₂ hB₁ s
  · intro i l'
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.normalizedLogJacobian_idLogLift_mul_refinementCoordFactor p D.cB.C Dp hDp i l'
    rw [one_mul, e, RingHom.id_apply]
    have hΦ : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.idLogLift p D.cB.C).Φ (∏ m, D.cB.C.coord m ^ (N * D.cB.C.α m)) = ∏ m, D.cB.C.coord m ^ (N * D.cB.C.α m) := rfl
    rw [hΦ, sub_self]
    exact Ideal.zero_mem _
  · rw [map_one]; exact isUnit_one
  · rw [RingHom.comp_id]; exact hB₁.2.1
  · intro i
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IdentityLogLift.sum_map_one_apply_mul ((WittVector.constantCoeff : WittVector p O →+* O).comp (j₁.comp D.B.L.Φ)) β i
    simp only [RingHom.comp_apply] at e
    simp only [RingHom.comp_apply, map_one, one_mul, Equiv.refl_apply]
    rw [e]
    exact hcong i
  · rw [RingHom.comp_id]; exact hm
  · intro s
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.sub_mem_span_definingEquation D.cB _ Q _ _ τ'' τb hQ'' hQb s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
