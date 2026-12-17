import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_restrict_top {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) (F : Γ(V, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h (V.presheaf.map (homOfLE le_top).op F) =
      (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop F) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec U χ j h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  congr 1
  have e0 : (Spec Γ(V, U.1)).presheaf.map (homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ :=
    (Spec Γ(V, U.1)).presheaf.map_id _
  have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec.appTop = V.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(V, U.1)).inv := by
    rw [Scheme.Hom.appTop, IsAffineOpen.fromSpec_app_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U) ⊤ le_top, e0]
    exact Category.comp_id (V.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(V, U.1)).inv)
  have key : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(V, U.1)).hom = V.presheaf.map (homOfLE le_top).op := by
    rw [e1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom key F).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_pullback {X Y : Scheme.{u}} (ρ : X ⟶ Y) (U : X.affineOpens) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j' : χ'.S →+* WittVector p O)
    (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U.1) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (j : χ.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j)
    (f : Γ(Y, ⊤)) (Tl : χ.S) (hl : χ.IsLiftOfSection f Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU (X.presheaf.map (homOfLE le_top).op (ρ.appTop f)) =
      Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j Tl) := by
  obtain ⟨Tl', hl'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_lift χ' (ρ.appTop f)
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.sub_mem_span_of_isImage ρ χ' j' χ j hI f Tl Tl' hl hl'
  obtain ⟨hs, -⟩ := hI
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_restrict_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift χ' j' _ Tl' hl', Ideal.Quotient.eq, hs, ← neg_sub]
  exact neg_mem hm

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.stalkPullback_restrict_top {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (U0 : Y.Opens) (hx : f.base x ∈ U0) (F : Γ(Y, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0 hx (Y.presheaf.map (homOfLE le_top).op F) = X.presheaf.germ ⊤ x trivial (f.appTop F) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.inStalk_stalkPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (U0 : Y.affineOpens) (hx : f.base x ∈ U0.1)
    (I : Y.IdealSheafData) (s : Γ(Y, U0.1)) (hs : s ∈ I.ideal U0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection X (I.comap f) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0.1 hx s) := by
  obtain ⟨W, hWa, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U0.1) hx
  have hle : W ≤ f ⁻¹ᵁ U0.1 := hWle
  refine ⟨⟨W, hWa⟩, hxW, (f.appLE U0.1 W hle).hom s,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.appLE_mem_comap_ideal I f U0 ⟨W, hWa⟩ hle hs, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk
  rw [CommRingCat.comp_apply, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
