import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEquality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.exists_comap_ideal_eq_of_exists {X Y : Scheme.{u}} (g : Y ⟶ X) (A B : X.IdealSheafData) (y : Y)
    (h : ∃ W : X.affineOpens, g.base y ∈ W.1 ∧ A.ideal W = B.ideal W) :
    ∃ W' : Y.affineOpens, y ∈ W'.1 ∧ (A.comap g).ideal W' = (B.comap g).ideal W' := by
  obtain ⟨W, hyW, hAB⟩ := h
  obtain ⟨V, hyV, hVW⟩ : ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (V : Y.Opens) ≤ g ⁻¹ᵁ (W : X.Opens) :=
    _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem_le hyW
  refine ⟨V, hyV, ?_⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE A g W V hVW,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE B g W V hVW, hAB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.flatLocalEqualityIff_of_descent {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityDescends.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p := by
  intro X Y sX hs g hg A B y
  exact ⟨h X Y sX hs g hg A B y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.exists_comap_ideal_eq_of_exists g A B y⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEquality
