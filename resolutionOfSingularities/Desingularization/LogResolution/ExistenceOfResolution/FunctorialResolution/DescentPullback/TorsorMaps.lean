import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.PullbackLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.TorsorMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.exists_pullback_lift (E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E₁.EE ⟶ E.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f)
    (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)))
    (Er₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q₁ : Er₁.EE ⟶ E₁.EE) (t₁ : Er₁.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)))
    (hr : Er₁.r0 = Er.r0) (hup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) (hup₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E₁ Er₁ q₁ t₁) :
    ∃ f' : Er₁.EE ⟶ Er.EE, IsPullback f' q₁ q f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er₁) f' ∧ f'.appTop Er.T' = Er₁.T' ∧
      ∃ v : Γ(E₁.EE, ⊤), IsUnit v ∧ f'.appTop Er.w = q₁.appTop v * Er₁.w := by
  have e₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.param_eq_of_isRootTorsorOf hup₁
  obtain ⟨hsm, ⟨v, hv, hfT⟩, hI⟩ := hf
  obtain ⟨hpb, hT', hw, hIr, -⟩ := hup
  obtain ⟨hpb₁, hT'₁, hw₁, hIr₁, -⟩ := hup₁
  rw [hr] at e₁
  set U := hv.unit with hU
  have hUv : (U : Γ(E₁.EE, ⊤)) = v := rfl
  set g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist t₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback q₁ U) with hg
  have hcone : ∀ {W : Scheme.{u}} (a : W ⟶ E₁.EE) (b : W ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
      (a ≫ f ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback a U * (a ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E₁).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p)) := by
    intro W a b
    rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramToAffineLine_globalSections_affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramToAffineLine_globalSections_affineLineCoord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hfT, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, hUv]
  have hw0 : (q₁ ≫ f) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E = g ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLine_hom_ext
    rw [Category.assoc, hcone q₁ t₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramToAffineLine_globalSections_affineLineCoord, e₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord]
    ring
  have houter : IsPullback g q₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0) (f ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk g q₁ (by rw [← hw0, Category.assoc])) ?_
    have hl : ∀ s : PullbackCone (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0) (f ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E),
        s.snd ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist s.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback s.snd U)⁻¹ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er₁.r0 := by
      intro s
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLine_hom_ext
      have hc := congrArg (fun k => k.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p))) s.condition
      rw [hcone s.snd s.fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord] at hc
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, hr]
      rw [← mul_assoc, mul_comm _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback s.snd U)⁻¹ : Γ(s.pt, ⊤)ˣ).val, mul_assoc, hc, ← mul_assoc,
        Units.inv_mul, one_mul]
    refine PullbackCone.IsLimit.mk _ (fun s => hpb₁.lift s.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist s.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback s.snd U)⁻¹) (hl s)) ?_ ?_ ?_
    · intro s
      rw [hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.comp_twist, hpb₁.lift_snd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_comp, hpb₁.lift_fst, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_twist, mul_inv_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_one]
    · intro s
      exact hpb₁.lift_fst _ _ _
    · intro s m h1 h2
      apply hpb₁.hom_ext
      · rw [hpb₁.lift_fst]; exact h2
      · rw [hpb₁.lift_snd, ← h1, ← h2, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.comp_twist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_twist, inv_mul_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_one]
  have hP : IsPullback (hpb.lift (q₁ ≫ f) g hw0) q₁ q f :=
    IsPullback.of_right (by rw [hpb.lift_snd]; exact houter) (hpb.lift_fst _ _ _) hpb.flip
  have hft : hpb.lift (q₁ ≫ f) g hw0 ≫ t = g := hpb.lift_snd _ _ _
  have hT0 : (hpb.lift (q₁ ≫ f) g hw0).appTop Er.T' = Er₁.T' := by
    rw [hT', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, hft, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, hT'₁]
  refine ⟨hpb.lift (q₁ ≫ f) g hw0, hP, ⟨MorphismProperty.of_isPullback (P := @Smooth) hP.flip hsm, ?_, ?_, ?_⟩,
    hT0, v, hv, ?_⟩
  · refine ⟨1, isUnit_one, ?_⟩
    rw [hT0, one_mul]
  · refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback q₁ U, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback q₁ U).isUnit, ?_⟩
    rw [hT', hw, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, hft, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, hT'₁, hw₁, hr]
    ring
  · rw [hIr₁, hI, ← Scheme.IdealSheafData.comap_comp, hIr, ← Scheme.IdealSheafData.comap_comp, hP.w]
  · rw [hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, hft, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, hUv, hw₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.exists_torsorMap {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE}
    {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D') :
    ∃ f' : D'.Er.EE ⟶ D.Er.EE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap f D D' f' := by
  obtain ⟨f', h1, h2, h3, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.exists_pullback_lift E E' f hf D.Er D.q D.t D'.Er D'.q D'.t
    (by rw [hD'.2.2.1, hD.2.2.1]) hD.1.1 hD'.1.1
  exact ⟨f', h1, h2, h3, h4⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.TorsorMaps
