import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (J J' : Y.IdealSheafData) :
    (J * J').comap f = J.comap f * J'.comap f := by
  let ι := {V : X.affineOpens // ∃ U : Y.affineOpens, V.1 ≤ f ⁻¹ᵁ U.1}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := ι) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show f.base x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ f ⁻¹ᵁ U from hxU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, e⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f U V e, Scheme.IdealSheafData.ideal_mul,
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Pi.mul_apply,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J f U V e,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J' f U V e, Ideal.map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (n : ℕ) :
    (J ^ n).comap f = J.comap f ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact Scheme.IdealSheafData.comap_top f
  | succ n ih => rw [pow_succ, pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_mul, ih]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
