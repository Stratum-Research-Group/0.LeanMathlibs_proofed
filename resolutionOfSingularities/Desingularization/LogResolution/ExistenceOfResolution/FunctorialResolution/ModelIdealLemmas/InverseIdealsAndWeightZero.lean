import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.NonzeroComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.InverseIdealsAndWeightZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.mem_pc_zero_of_weight_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K 0) (f : K) :
    f ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac f
  have hsup : (⨆ l : Fin 0 → ℤ, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup (fun l => G.pc l) 0)
  rw [hsup] at ha hb
  have hb' := G.inv 0 b hb
  have hab := G.mul 0 (-0) a b⁻¹ ha hb'
  rw [Subsingleton.elim (0 + -0 : Fin 0 → ℤ) 0] at hab
  simpa [div_eq_mul_inv] using hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.invIdl_of_isCoherentIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K 0) {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}
    {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hJ⟩ := h A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.mem_pc_zero_of_weight_zero G f⟩, hJ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.InverseIdealsAndWeightZero
