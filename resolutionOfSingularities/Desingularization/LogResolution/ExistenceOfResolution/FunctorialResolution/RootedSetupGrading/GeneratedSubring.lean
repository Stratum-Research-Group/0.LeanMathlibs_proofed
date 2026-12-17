import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.CoactionGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.GeneratedSubring
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (A : E.EE.affineOpens)
  (hU : IsAffineOpen (q ⁻¹ᵁ A.1))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators : Set Γ(Er.EE, q ⁻¹ᵁ A.1) :=
  {s | ∃ (g : Γ(E.EE, A.1)) (a : ℕ) (b : ℤ), s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q (U := ⟨q ⁻¹ᵁ A.1, hU⟩) rfl g a b}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.mul_mem_closure_generators {x y : Γ(Er.EE, q ⁻¹ᵁ A.1)} (hx : x ∈ AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators Er q A hU))
    (hy : y ∈ AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators Er q A hU)) : x * y ∈ AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators Er q A hU) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g1, a1, b1, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨g2, a2, b2, rfl⟩ := hy
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mul]
      exact AddSubgroup.subset_closure ⟨_, _, _, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | neg y _ hy => rw [neg_mul]; exact neg_mem hy

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring : Subring Γ(Er.EE, q ⁻¹ᵁ A.1) where
  carrier := (AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators Er q A hU) : Set Γ(Er.EE, q ⁻¹ᵁ A.1))
  mul_mem' hx hy := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.mul_mem_closure_generators Er q A hU hx hy
  one_mem' := by
    refine AddSubgroup.subset_closure ⟨1, 0, 0, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_eq]; simp
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  neg_mem' hx := neg_mem hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_mem_generatedSubring (g : Γ(E.EE, A.1)) (a : ℕ) (b : ℤ) :
    q.app A.1 g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T' ^ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring Er q A hU :=
  AddSubgroup.subset_closure ⟨g, a, b, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_eq A hU g a b).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.pullback_mem_generatedSubring (g : Γ(E.EE, A.1)) : q.app A.1 g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring Er q A hU := by
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_mem_generatedSubring Er q A hU g 0 0
  simpa using h0

end

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
  {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedPullback_mem_generatedSubring (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (hU : IsAffineOpen (q ⁻¹ᵁ A.1))
    (y : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A (t.appTop y) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generatedSubring Er q A hU := by
  obtain ⟨y, rfl⟩ := (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).commRingCatIsoToRingEquiv.symm.surjective y
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A (t.appTop ((Scheme.ΓSpecIso _).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p P))) ∈ _
  induction P using MvPolynomial.induction_on with
  | C r =>
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A).comp (t.appTop.hom.comp ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv.hom.comp
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p).comp MvPolynomial.C))))
      ((q.app A.1).hom.comp ((E.EE.presheaf.map (homOfLE le_top).op).hom.comp
        ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv ≫ E.s.appTop).hom))
    have e2 := DFunLike.congr_fun e r
    simp only [RingHom.comp_apply] at e2
    rw [e2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.pullback_mem_generatedSubring Er q A hU _
  | add P Q hP hQ => simp only [map_add]; exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [map_mul]
    refine mul_mem hP ?_
    have hX : ∀ j, (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X j)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p j :=
      fun _ => rfl
    rw [hX]
    fin_cases i
    · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_mem_generatedSubring Er q A hU 1 1 0
      simpa [← h.1.2.1] using h1
    · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_mem_generatedSubring Er q A hU 1 0 1
      simpa [← h.1.2.2.1] using h1
    · have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorUnit t = Er.w_unit.unit := by
        apply Units.ext
        exact h.1.2.2.1.symm
      have h2 : t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 2) = ((Er.w_unit.unit ^ (-1 : ℤ) : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) := by
        rw [zpow_neg_one, ← hu]; rfl
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_mem_generatedSubring Er q A hU 1 0 (-1)
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [h2]
      simpa using h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.GeneratedSubring
