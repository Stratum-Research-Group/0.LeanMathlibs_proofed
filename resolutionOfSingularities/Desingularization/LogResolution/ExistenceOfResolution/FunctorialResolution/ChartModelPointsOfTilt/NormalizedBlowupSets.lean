import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.NormalizedBlowupSets
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.isNormalizedBlowup_of_normBlowup {W S : Scheme.{u}} {ν : W ⟶ S} {J : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsNormalizedBlowup ν J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν J := by
  obtain ⟨hN, B, b, c, hb, hc, hf, V, hVd, hVd', hVi⟩ := h
  exact ⟨B, b, c, hb, hc, hf, hN, V, hVd, hVi, hVd'⟩

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.point_mem_normalizedBlowupSet (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y] (M0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
    (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Y k K) (π : Y ⟶ S) (J : S.IdealSheafData) (hJ : J ≠ ⊥) (hic : ∀ x, IsIntegrallyClosed (M0.point x))
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π J) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M0 MY π) (y : Y) : MY.point y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup M0.pointSpace (M0.idealOfSheaf J) := by
  obtain ⟨W', hW', M', ν, hNB, hCν, hsp, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.exists_isNormalizedBlowup_of_integrallyClosed M0 hNF J hJ hic
  have hνN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν J := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.isNormalizedBlowup_of_normBlowup hNB
  haveI := MY.ft
  haveI := M'.ft
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian MY.s
  have : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian M'.s
  obtain ⟨θ, hθ, hiso⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hN hνN
  have hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M0 MY (θ ≫ ν) := by rw [hθ]; exact hC
  have hC' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M' MY θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.compat_cancel M0 M' MY ν θ hCν hC2
  have hpt : MY.point y = M'.point (θ.base y) := by
    have : IsIso (θ.stalkMap y) := inferInstance
    have hsurj : Function.Surjective (θ.stalkMap y).hom :=
      (asIso (θ.stalkMap y)).commRingCatIsoToRingEquiv.surjective
    ext r
    constructor
    · intro hr
      obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff MY).1 hr
      obtain ⟨b, rfl⟩ := hsurj a
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M').2 ⟨b, (hC' y b).symm⟩
    · intro hr
      obtain ⟨b, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M').1 hr
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff MY).2 ⟨(θ.stalkMap y).hom b, hC' y b⟩
  rw [hpt, ← hsp]
  exact ⟨_, rfl⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.false_of_isBlowup_bot {B S : Scheme.{u}} {b : B ⟶ S} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b ⊥) (x : B) : False := by
  obtain ⟨U, f, hxU, hf, hI⟩ := hb.1 x
  rw [show (⊥ : S.IdealSheafData).comap b = ⊥ from by simp] at hI
  have hf0 : f = 0 := by
    have : Ideal.span {f} = ⊥ := by rw [← hI]; rfl
    exact Ideal.span_singleton_eq_bot.1 this
  rw [hf0] at hf
  have h10 : (1 : Γ(B, U.1)) = 0 := (mem_nonZeroDivisors_iff.1 hf).1 1 (by simp)
  have h01 := congrArg (B.presheaf.germ U.1 x hxU).hom h10
  rw [map_zero, map_one] at h01
  exact one_ne_zero h01

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ne_bot_of_isNormalizedBlowup {S Y : Scheme.{u}} {π : Y ⟶ S} {J : S.IdealSheafData} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π J) (y : Y) : J ≠ ⊥ := by
  rintro rfl
  obtain ⟨B, b, ν, hb, -, -, -, -⟩ := hN
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.false_of_isBlowup_bot hb (ν.base y)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.NormalizedBlowupSets
