import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LevelIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pullback_congr {W : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rw [← h R hR]; exact hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rw [h R hR]; exact hf⟩

theorem isCoherentIdeal_congr {W : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (hJ : IsCoherentIdeal W J) : IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, h1, h2, h3, h4⟩ := hJ A hA hAW
  exact ⟨S, h1, h2, h3, fun R hR => by rw [← h R (hAW hR)]; exact h4 R hR⟩

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, fun x hx => h1.2 (h2.2 hx)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
