import Desingularization.SemistableReduction.PolydiscInvariance.ImageDirectionDefs
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

namespace TransportToImage
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

noncomputable def equivImage (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') : K' ≃ₐ[k] L' :=
  AlgEquiv.ofBijective (P'.codRestrict L'.toSubalgebra fun f => (hP' (P' f)).2 ⟨f, rfl⟩)
    ⟨fun a b hab => P'.toRingHom.injective (congrArg Subtype.val hab),
     fun z => by obtain ⟨f, hf⟩ := (hP' z).1 z.2; exact ⟨f, Subtype.ext hf⟩⟩

theorem equivImage_apply_coe (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (f : K') :
    ((equivImage P' L' hP' f : L') : Ω) = P' f := rfl

theorem equivImage_symm_apply (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (f : K') (z : L')
    (hz : (z : Ω) = P' f) : (equivImage P' L' hP').symm z = f := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [equivImage_apply_coe, hz])

noncomputable def transportToImage (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : SeriesAlgHom k K' Unit) :
    L' →ₐ[k] PowerSeries L' :=
  (PowerSeries.mapAlgHom (equivImage P' L' hP').toAlgHom).comp (α'.comp (equivImage P' L' hP').symm.toAlgHom)

theorem coeff_transportToImage (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : SeriesAlgHom k K' Unit)
    (f : K') (z : L') (hz : (z : Ω) = P' f) (n : ℕ) :
    ((PowerSeries.coeff n (transportToImage P' L' hP' α' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)) := by
  have h1 : transportToImage P' L' hP' α' z = PowerSeries.map (equivImage P' L' hP').toAlgHom.toRingHom (α' f) := by
    simp only [transportToImage, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply]
    rw [show (equivImage P' L' hP').symm.toAlgHom z = f from equivImage_symm_apply P' L' hP' f z hz]
    rfl
  rw [h1, PowerSeries.coeff_map]
  rfl

theorem transportToImage_C (P' : K' →ₐ[k] Ω) (L' : IntermediateField k Ω) (hP' : IsImageField P' L') (α' : SeriesAlgHom k K' Unit)
    (f : K') (z : L') (hz : (z : Ω) = P' f) (hf : α' f = C f) : transportToImage P' L' hP' α' z = PowerSeries.C z := by
  ext n
  rw [coeff_transportToImage P' L' hP' α' f z hz n, hf]
  rcases n with _ | n
  · simp [hz]
  · simp

end TransportToImage
end Desingularization.SemistableReduction.CubeTranslations
