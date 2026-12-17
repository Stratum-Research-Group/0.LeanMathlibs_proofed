import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

section
variable {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.image_minors {M n : ℕ} (c : ℕ) (AA : Matrix (Fin M) (Fin n) A) :
    ψ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors c AA = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors c (AA.map ψ) := by
  ext r
  constructor
  · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
    exact ⟨f, k, hf, hk, by rw [RingHom.map_det]; rfl⟩
  · rintro ⟨f, k, hf, hk, rfl⟩
    exact ⟨_, ⟨f, k, hf, hk, rfl⟩, by rw [RingHom.map_det]; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.image_borderedDets {M n : ℕ} (m : ℕ) (AA : Matrix (Fin M) (Fin n) A) (gv : Fin M → A) :
    ψ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m AA gv = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m (AA.map ψ) (fun a => ψ (gv a)) := by
  have key : ∀ (f : Fin (m + 1) → Fin M) (k : Fin m → Fin n),
      ψ (Matrix.of fun a (b : Fin (m + 1)) => Fin.cases (motive := fun _ => A) (gv (f a)) (fun b' => AA (f a) (k b')) b).det =
      (Matrix.of fun a (b : Fin (m + 1)) =>
        Fin.cases (motive := fun _ => B) (ψ (gv (f a))) (fun b' => (AA.map ψ) (f a) (k b')) b).det := by
    intro f k
    rw [RingHom.map_det]
    congr 1
    ext a b
    refine Fin.cases ?_ (fun b' => ?_) b <;> simp [RingHom.mapMatrix_apply]
  ext r
  constructor
  · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
    exact ⟨f, k, hf, hk, key f k⟩
  · rintro ⟨f, k, hf, hk, rfl⟩
    exact ⟨_, ⟨f, k, hf, hk, rfl⟩, key f k⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_jacobianIdeal {M n : ℕ} (m h : ℕ) (AA : Matrix (Fin M) (Fin n) A) (τ : A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ).map ψ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h (AA.map ψ) (ψ τ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal, Ideal.map_span, Set.image_insert_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.image_minors, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_minorIdeal {M n : ℕ} (m h N : ℕ) (AA : Matrix (Fin M) (Fin n) A) (gv : Fin M → A) (τ : A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ).map ψ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N (AA.map ψ) (fun a => ψ (gv a)) (ψ τ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal, Ideal.map_span, Set.image_union, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.image_borderedDets, Set.image_image, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.image_minors, ← map_pow ψ τ (h + 1),
    ← Set.image_insert_eq, Set.image_image]
  simp only [map_mul, map_pow]

end

section
variable {X Y : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_appLE_eq_sectionsToStalk (f : X ⟶ Y) (U0 : Y.Opens) (W : X.Opens) (e : W ≤ f ⁻¹ᵁ U0) {x : X} (hx : x ∈ W)
    (t : Γ(Y, U0)) : X.presheaf.germ W x hx (f.appLE U0 W e t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0 (show f.base x ∈ U0 from e hx) t := by
  have hsq : f.appLE U0 W e ≫ X.presheaf.germ W x hx = Y.presheaf.germ U0 (f.base x) (show f.base x ∈ U0 from e hx) ≫ f.stalkMap x := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  show (f.appLE U0 W e ≫ X.presheaf.germ W x hx).hom t = _
  rw [hsq]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map (f : X ⟶ Y) (K : Y.IdealSheafData) (x : X) (U0 : Y.affineOpens) (hx : f.base x ∈ U0.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal f K x = (K.ideal U0).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0.1 hx) := by
  obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ f ⁻¹ᵁ U0.1 from hx)
  let V' : X.affineOpens := ⟨V, hV⟩
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨W, hxW, s, hs, rfl⟩
    obtain ⟨W'', hx'', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_affineOpen_le_both hxW (show x ∈ V'.1 from hxV)
    have e : W''.1 ≤ f ⁻¹ᵁ U0.1 := le_trans h2 hVU
    have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le (K.comap f) h1 hs
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K f U0 W'' e] at hr
    have hm := Ideal.mem_map_of_mem (X.presheaf.germ W''.1 x hx'').hom hr
    rw [Ideal.map_map] at hm
    have hc : (X.presheaf.germ W''.1 x hx'').hom.comp (f.appLE U0.1 W''.1 e).hom = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0.1 hx :=
      RingHom.ext (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_appLE_eq_sectionsToStalk f U0.1 W''.1 e hx'' t)
    rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE] at hm
    exact hm
  · rw [Ideal.map_le_iff_le_comap]
    intro t ht
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0.1 hx t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal f K x
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_appLE_eq_sectionsToStalk f U0.1 V'.1 hVU hxV t]
    refine Ideal.subset_span ⟨V', hxV, _, ?_, rfl⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K f U0 V' hVU]
    exact Ideal.mem_map_of_mem _ ht

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
