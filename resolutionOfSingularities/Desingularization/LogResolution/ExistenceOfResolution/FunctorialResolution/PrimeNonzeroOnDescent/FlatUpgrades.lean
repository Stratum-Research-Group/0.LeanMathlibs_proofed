import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.BasicOpenNilpotence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.StalkConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorExistence.RootTorsorExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.FlatUpgrades
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.flat_upgrade_morphism {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) : Flat q := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorExistence.exists_rootTorsor_and_lift.{u} p
  obtain ⟨Er0, q0, t0, hr0, hup0, hfl0, -, -⟩ := h1 E Er.r0 Er.r0_pos
  have hmor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (𝟙 E.EE) := ⟨inferInstance, ⟨1, isUnit_one, by simp⟩, by simp⟩
  obtain ⟨f', hpb, -, -⟩ := h2 E E (𝟙 _) hmor Er0 q0 t0 Er q t hr0.symm hup0 h.1
  exact MorphismProperty.of_isPullback (P := @Flat) hpb hfl0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.flat_subscheme_structureMap {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) :
    Flat (Er.I.subschemeι ≫ Er.s) := by
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.flat_upgrade_morphism E Er q t h
  obtain ⟨⟨-, -, -, hI, hs⟩, -⟩ := h
  have hF' : Flat (E.I.subschemeι ≫ E.s) := hF
  rw [hI, ← hs, ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, pullback.condition_assoc]
  have : Flat (pullback.snd q E.I.subschemeι) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback q E.I.subschemeι) hq
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_off_divisor {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (hFx : Flat (Er.I.subschemeι ≫ Er.s)) (z : U.Ifff.subscheme)
    (hz : U.Ifff.subschemeι.base z ∉ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p z := by
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hIeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  have hB : ∀ w : (Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).subscheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p w := by
    intro w
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_of_flat p (Er.I.subschemeι ≫ Er.s)
      ((pullback.snd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι).base
        ((Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).hom.base w))
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_of_isOpenImmersion p _ _ h1
    have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_map p (Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).inv _ h2
    have e : (Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).inv.base
        ((Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).hom.base w) = w := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
    rwa [e] at h3
  have hA : ∀ w : (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).subscheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p w := by
    rw [hIeq]; exact hB
  have hz' : U.Ifff.subschemeι.base z ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base := by
    rw [Scheme.Opens.range_ι]; exact hz
  have hz'' : z ∈ Set.range (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι).base := by
    rw [IsOpenImmersion.range_pullbackSnd]; exact hz'
  obtain ⟨a, rfl⟩ := hz''
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_map p (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι) a
  have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_map p (U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).hom _
    (hA ((U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).inv.base a))
  have e : (U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).hom.base
      ((U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).inv.base a) = a := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  rwa [e] at h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.not_mem_divisor_of_mem_basicOpen {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (z : U.Ifff.subscheme)
    (hz : z ∈ U.Ifff.subscheme.basicOpen (U.Ifff.subschemeι.appTop (U.secondTowerToBase.appTop Er.T'))) :
    U.Ifff.subschemeι.base z ∉ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) := by
  rw [← Scheme.preimage_basicOpen_top, ← Scheme.preimage_basicOpen_top] at hz
  have hz2 : U.secondTowerToBase.base (U.Ifff.subschemeι.base z) ∈ Er.EE.basicOpen Er.T' := hz
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not]
  rw [Scheme.mem_basicOpen_top] at hz2 ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
  exact (hz2.pow _).mul (Er.w_unit.map _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.FlatUpgrades
