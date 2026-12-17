import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

namespace CoordinateShiftTransport
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

noncomputable def equivFieldOfImage (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') : K' ≃ₐ[k] L' :=
  AlgEquiv.ofBijective (P'.codRestrict L'.toSubalgebra fun f => (hP' (P' f)).2 ⟨f, rfl⟩)
    ⟨fun a b hab => P'.toRingHom.injective (congrArg Subtype.val hab),
     fun z => by obtain ⟨f, hf⟩ := (hP' z).1 z.2; exact ⟨f, Subtype.ext hf⟩⟩

theorem coe_equivFieldOfImage_apply (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (f : K') :
    ((equivFieldOfImage P' L' hP' f : L') : Ω) = P' f := rfl

theorem equivFieldOfImage_symm_apply (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (f : K') (z : L')
    (hz : (z : Ω) = P' f) : (equivFieldOfImage P' L' hP').symm z = f := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_equivFieldOfImage_apply, hz])

noncomputable def transportCoordinateShift (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : PowerSeriesHom vk K' Unit) :
    L' →ₐ[k] PowerSeries L' :=
  (PowerSeries.mapAlgHom (equivFieldOfImage P' L' hP').toAlgHom).comp (α'.comp (equivFieldOfImage P' L' hP').symm.toAlgHom)

theorem coeff_transportCoordinateShift (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : PowerSeriesHom vk K' Unit)
    (f : K') (z : L') (hz : (z : Ω) = P' f) (n : ℕ) :
    ((PowerSeries.coeff n (transportCoordinateShift P' L' hP' α' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)) := by
  have h1 : transportCoordinateShift P' L' hP' α' z = PowerSeries.map (equivFieldOfImage P' L' hP').toAlgHom.toRingHom (α' f) := by
    simp only [transportCoordinateShift, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply]
    rw [show (equivFieldOfImage P' L' hP').symm.toAlgHom z = f from equivFieldOfImage_symm_apply P' L' hP' f z hz]
    rfl
  rw [h1, PowerSeries.coeff_map]
  rfl

theorem transportCoordinateShift_eq_C (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : PowerSeriesHom vk K' Unit)
    (f : K') (z : L') (hz : (z : Ω) = P' f) (hf : α' f = C f) : transportCoordinateShift P' L' hP' α' z = PowerSeries.C z := by
  ext n
  rw [coeff_transportCoordinateShift P' L' hP' α' f z hz n, hf]
  rcases n with _ | n
  · simp [hz]
  · simp

end CoordinateShiftTransport
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
