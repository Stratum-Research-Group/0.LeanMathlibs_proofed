import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.CoactionGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.GeneratedSubring
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.PushoutSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.NormalForms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.RootedGrading
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.mem_generatedSubring {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens)
    (hU : IsAffineOpen (q ⁻¹ᵁ A.1)) (s : Γ(Er.EE, q ⁻¹ᵁ A.1)) : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring Er q A hU := by
  let K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring Er q A hU
  have hi : ∀ g, (q.app A.1).hom g ∈ K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.pullback_mem_generatedSubring Er q A hU
  have hj : ∀ y, (t.appTop ≫ Er.EE.presheaf.map (homOfLE le_top).op).hom y ∈ K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedPullback_mem_generatedSubring h A hU
  let iK : Γ(E.EE, A.1) ⟶ CommRingCat.of K := CommRingCat.ofHom ((q.app A.1).hom.codRestrict K hi)
  let jh : (Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤) : Type u) →+* (Γ(Er.EE, q ⁻¹ᵁ A.1) : Type u) :=
    (t.appTop ≫ Er.EE.presheaf.map (homOfLE le_top).op).hom
  let jK : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (R := (Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤) : Type u)) (jh.codRestrict K hj)
  have w : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop ≫ E.EE.presheaf.map (homOfLE le_top).op) ≫ iK = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0).appTop ≫ jK := by
    ext x
    exact congrArg (fun φ => φ.hom x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).w
  let d := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).desc iK jK w
  have hd : d ≫ CommRingCat.ofHom K.subtype = 𝟙 _ := by
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).hom_ext
    · rw [← Category.assoc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).inl_desc, Category.comp_id]; ext x; rfl
    · rw [← Category.assoc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).inr_desc, Category.comp_id]; ext x; rfl
  have e := congrArg (fun φ => φ.hom s) hd
  change (d.hom s : Γ(Er.EE, q ⁻¹ᵁ A.1)) = s at e
  rw [← e]
  exact (d.hom s).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.rootedGrading_integral (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsInternal.{u} p := by
  intro E Er q t h U hU
  obtain ⟨A, hA⟩ := hU
  obtain ⟨U1, hU1⟩ := U
  change U1 = q ⁻¹ᵁ A.1 at hA
  subst hA
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.inj h A hU1, fun s => ?_⟩
  have hle : AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators Er q A hU1) ≤
      (DirectSum.coeAddMonoidHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU1⟩)).range := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨g, a, b, rfl⟩
    exact ⟨DirectSum.of (fun l => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU1⟩ l)) ((a : ℤ) - (Er.r0 : ℤ) * b)
      ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight Er q rfl g a b _ rfl⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩
  exact hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.mem_generatedSubring h A hU1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.rootedGrading_valid (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsValid.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.gradingIsValid_of_internal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.rootedGrading_integral.{u} p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.RootedGrading
