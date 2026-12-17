import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace StableIdealOverOpen
namespace IdealSheafMonotonicity
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma isOpenSubspace_trans {A B C : PointSpace Λ K} (h1 : IsOpenSubspace A B) (h2 : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h1.1.trans h2.1, h1.2⟩

lemma isCoherentIdeal_mono {A B : PointSpace Λ K} {J : IdealSheaf Λ K} (h : IsCoherentIdeal B J) (hs : A ⊆ B) : IsCoherentIdeal A J :=
  fun C hC hCA => h C hC (hCA.trans hs)

lemma gradingInvariantIdeal_mono {j : ℕ} (G : TorusGrading Λ K j) {A B : PointSpace Λ K} {J : IdealSheaf Λ K} (h : G.IsHomogeneousIdeal B J) (hs : A ⊆ B) :
    G.IsHomogeneousIdeal A J :=
  fun C hC hG hCA => h C hC hG (hCA.trans hs)

lemma isCosupportedIn_of_subset {A B : PointSpace Λ K} {J π : IdealSheaf Λ K} (h : IsCosupportedIn B J π) (hs : A ⊆ B) : IsCosupportedIn A J π :=
  fun R hR => h R (hs hR)

end IdealSheafMonotonicity
end StableIdealOverOpen
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
