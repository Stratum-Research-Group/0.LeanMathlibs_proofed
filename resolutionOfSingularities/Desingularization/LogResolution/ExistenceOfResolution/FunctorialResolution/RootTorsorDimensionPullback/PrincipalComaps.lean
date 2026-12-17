import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comapMulIdealSheaf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u} := by
  intro X Y g A B C hC W
  have hC' : C = A * B := Scheme.IdealSheafData.ext (funext hC)
  rw [hC', _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.principalIdealSheafComap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u} := by
  intro X Y f a
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun W : {W : X.affineOpens // ∃ U : Y.affineOpens, (W : X.Opens) ≤ f ⁻¹ᵁ (U : Y.Opens)} => W.1) ?_ ?_
  · refine TopologicalSpace.Opens.ext ?_
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top,
      Set.eq_univ_iff_forall, Set.mem_iUnion]
    intro x
    obtain ⟨W, hxW⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem (f.base x)
    obtain ⟨V, hxV, hVW⟩ :
        ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ f ⁻¹ᵁ (W : Y.Opens) :=
      _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem_le hxW
    exact ⟨⟨V, W, hVW⟩, hxV⟩
  · rintro ⟨V, W, hVW⟩
    show ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap f).ideal V =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop a})).ideal V
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f W V hVW]
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    congr 1
    simp only [Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    congr 1
    exact (Scheme.Hom.appLE_map (f := f) _ _).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
