import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem identityPrinciple_of_existsAdicCompletionRepresentative {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]
    {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (I : Ideal A)
    (hHat : ExistsAdicCompletionRepresentative κ I (F := F)) : IdentityPrinciple κ I (F := F) := by
  intro hN f hf π₀ π₀' h₀ hext₀ hinj hf0 π hπ
  obtain ⟨â, hâ⟩ := hHat hN f hf
  have h1 : π₀' â = π₀' 0 := by rw [← hâ π₀ h₀ π₀' hext₀, hf0, map_zero]
  have hz : â = 0 := hinj h1
  obtain ⟨π', hπ', -⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.ExtensionToCompletion.existsUnique_isCompletionExtension I π hπ
  rw [hâ π hπ π' hπ', hz, map_zero]

theorem identityPrinciple_forall_of_existsAdicCompletionRepresentative (κ : Type u) [Field κ]
    (hHat : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsAdicCompletionRepresentative κ I (F := F))) :
    ForallCompleteAlgClosed κ (fun _ _ _ F _ I => IdentityPrinciple κ I (F := F)) := by
  intro A _ _ F _ _ _ _ I
  exact identityPrinciple_of_existsAdicCompletionRepresentative I (hHat A F I)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
