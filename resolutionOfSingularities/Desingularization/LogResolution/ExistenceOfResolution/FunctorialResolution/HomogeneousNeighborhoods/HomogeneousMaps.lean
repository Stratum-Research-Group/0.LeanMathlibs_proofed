import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.FlatOfRegularStrict
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.WeightIdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradedMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.NormalForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.ReducedMapDetermination
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneous_neighborhoods : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.HomogeneousBasicNeighborhoods.{u} :=
  fun _ g hg _ hU _ hV hVU x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_le g hg hU hV hVU x hx

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.appLE_comp_of_comm_square {X X' Y Y' : Scheme.{u}} (q : Y ⟶ X) (q' : Y' ⟶ X') (f : X' ⟶ X) (f' : Y' ⟶ Y)
    (hsq : f' ≫ q = q' ≫ f) (A0 : X.Opens) (U : Y.Opens) (hU : U ≤ q ⁻¹ᵁ A0) (A' : X'.Opens) (U' : Y'.Opens)
    (hU' : U' ≤ q' ⁻¹ᵁ A') (h : U' ≤ f' ⁻¹ᵁ U) (hA : A' ≤ f ⁻¹ᵁ A0) (g : Γ(X, A0)) :
    f'.appLE U U' h (q.appLE A0 U hU g) = q'.appLE A' U' hU' (f.appLE A0 A' hA g) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (k1 k2 : Y' ⟶ X) (hk : k1 = k2) (h1 : U' ≤ k1 ⁻¹ᵁ A0) (h2 : U' ≤ k2 ⁻¹ᵁ A0),
      k1.appLE A0 U' h1 = k2.appLE A0 U' h2 := by
    intro k1 k2 hk h1 h2
    subst hk
    rfl
  rw [key _ _ hsq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.isGradingHom_rootedGrading {X X' : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X)
    (q' : Er'.EE ⟶ X') (f : X' ⟶ X) (f' : Er'.EE ⟶ Er.EE) (hsq : f' ≫ q = q' ≫ f)
    (hT : f'.appTop Er.T' = Er'.T') (v : Γ(X', ⊤)) (hv : IsUnit v) (hw : f'.appTop Er.w = q'.appTop v * Er'.w)
    (hr : Er'.r0 = Er.r0) (hs : Function.Surjective q'.base) [IsAffineHom q] [IsAffineHom q'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er' q') f' := by
  have hpt : ∀ y, q.base (f'.base y) = f.base (q'.base y) := fun y => by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨_, ⟨A, hA, rfl⟩, hyA, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.base (q'.base y))) isOpen_univ
    obtain ⟨_, ⟨A', hA', rfl⟩, hyA', hA'le⟩ := X'.isBasis_affineOpens.exists_subset_of_mem_open
      (show q'.base y ∈ f ⁻¹ᵁ A from hyA) (f ⁻¹ᵁ A).isOpen
    refine ⟨⟨q' ⁻¹ᵁ A', hA'.preimage _⟩, ⟨⟨A', hA'⟩, rfl⟩, ⟨q ⁻¹ᵁ A, hA.preimage _⟩, ⟨⟨A, hA⟩, rfl⟩, hyA', ?_⟩
    intro z hz
    show q.base (f'.base z) ∈ A
    rw [hpt]
    exact hA'le hz
  · rintro U - U' ⟨A', hA'⟩ h l s hs'
    induction hs' using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨A1, hA1, g, a, b, hab, rfl⟩ := hx
      have hA'A1 : A'.1 ≤ f ⁻¹ᵁ A1.1 := by
        intro x hx
        obtain ⟨y, rfl⟩ := hs x
        have hy : y ∈ U'.1 := by rw [hA']; exact hx
        have := h hy
        rw [hA1] at this
        show f.base (q'.base y) ∈ A1.1
        rw [← hpt]
        exact this
      refine AddSubgroup.subset_closure ⟨A', hA', f.appLE A1.1 A'.1 hA'A1 g *
        X'.presheaf.map (homOfLE le_top).op ((hv.unit ^ b : Γ(X', ⊤)ˣ) : Γ(X', ⊤)), a, b,
        by rw [hr]; exact hab, ?_⟩
      have hu : Units.map (f'.appTop).hom.toMonoidHom Er.w_unit.unit =
          Units.map (q'.appTop).hom.toMonoidHom hv.unit * Er'.w_unit.unit := by
        ext
        simp [hw]
      have key : (f'.appTop).hom (Er.T' ^ a * ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤))) =
          (q'.appTop).hom ((hv.unit ^ b : Γ(X', ⊤)ˣ) : Γ(X', ⊤)) *
            (Er'.T' ^ a * ((Er'.w_unit.unit ^ b : Γ(Er'.EE, ⊤)ˣ) : Γ(Er'.EE, ⊤))) := by
        rw [map_mul, map_pow, hT]
        have e1 : (f'.appTop).hom ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) =
            (((Units.map (f'.appTop).hom.toMonoidHom Er.w_unit.unit) ^ b : Γ(Er'.EE, ⊤)ˣ) : Γ(Er'.EE, ⊤)) := by
          rw [← map_zpow, Units.coe_map]
          rfl
        have e2 : (q'.appTop).hom ((hv.unit ^ b : Γ(X', ⊤)ˣ) : Γ(X', ⊤)) =
            (((Units.map (q'.appTop).hom.toMonoidHom hv.unit) ^ b : Γ(Er'.EE, ⊤)ˣ) : Γ(Er'.EE, ⊤)) := by
          rw [← map_zpow, Units.coe_map]
          rfl
        rw [e1, e2, hu, mul_zpow, Units.val_mul]
        ring
      have e3 : (Er'.EE.presheaf.map (homOfLE h).op).hom ((f'.app U.1).hom
          ((Er.EE.presheaf.map (homOfLE hA1.le).op).hom ((q.app A1.1).hom g))) =
          (Er'.EE.presheaf.map (homOfLE hA'.le).op).hom ((q'.app A'.1).hom (f.appLE A1.1 A'.1 hA'A1 g)) :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.appLE_comp_of_comm_square q q' f f' hsq A1.1 U.1 hA1.le A'.1 U'.1 hA'.le h hA'A1 g
      rw [map_mul, map_mul, e3, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top f' h]
      erw [key]
      rw [map_mul, map_mul, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top q' hA'.le]
      simp only [mul_assoc]
      rfl
    | zero =>
      rw [map_zero, map_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | neg x _ hx =>
      rw [map_neg, map_neg]
      exact neg_mem hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.map_homogeneous_of_uniqueness (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomOfComp.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsValid.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.PullbackIsGradedHom.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := id hD
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', -⟩ := id hD'
  have hD0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hD0' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E' D' := ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12'⟩
  have hAd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E := ⟨D.Er, D.q, D.t, h1, h2, h3, h4, D.U, h5⟩
  have hAd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E' := ⟨D'.Er, D'.q, D'.t, h1', h2', h3', h4', D'.U, h5'⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneous_neighborhoods.{u}
  have hGD := hG E D.Er D.q D.t h1
  have hGD' := hG E' D'.Er D'.q D'.t h1'
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D.gY (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) := by
    rw [← h7]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isGradedHom_comp hN _ _ _ hGD h8 h9 _ _ h10 h11
  obtain ⟨hpb, -, hTT, v, hv, hww⟩ := hT
  obtain ⟨haq, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective h1
  obtain ⟨haq', hsq'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective h1'
  have hr : D'.Er.r0 = D.Er.r0 := by rw [h3, h3']
  have hf' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D'.Er D'.q) f' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.isGradingHom_rootedGrading D.Er D'.Er D.q D'.q f f' hpb.w hTT v hv hww hr hsq'
  have hB1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isGradedHom_comp hN _ _ _ hGD hGD' h8' _ _ hf' h10'
  have hB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isGradedHom_comp hN _ _ _ hGD h8' h9' _ _ hB1 h11'
  have e : hY ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase = D'.φ ≫ (D'.ν ≫ D'.Er.I.subschemeι) ≫ f' := by
    rw [hY2, ← Category.assoc D'.U.Ifff.subschemeι, ← h7']
    simp only [Category.assoc]
  have hA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D'.gY (hY ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) := by
    rw [e]
    exact hB
  obtain ⟨hred', hp'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isReduced_and_char_ne_zero_of_flat hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.fiber_flat_of_regular_strict p hRS) hTr hE' hAd' D' hD0'
  exact hU p _ _ _ D.gY D'.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) hY (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) h9 h9' hGD hA hA' hred' hp'
    (fun Z b1 b2 hZ hpZ hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.reduced_maps_determined_of_regular_strict hRS Tr hTr κ E hE hAd D hD0 Z b1 b2 hZ hpZ hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousMaps
