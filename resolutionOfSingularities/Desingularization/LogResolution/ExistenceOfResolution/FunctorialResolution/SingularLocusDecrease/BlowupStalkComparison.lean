import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) :
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowupAlong_of_isBlowup {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData} (h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I := h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    IsRegularLocalRing (B.presheaf.stalk (f a)) ↔ IsRegularLocalRing (A.presheaf.stalk a) := by
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk (hU := hU) hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact this
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : Flat hU.fromSpec := inferInstance
  exact MorphismProperty.comp_mem _ _ _ ‹Flat (Spec.map _)› this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (x : X) :
    IsIso (j.stalkMap x) := by
  have hs : Function.Surjective (j.stalkMap x) := j.stalkMap_surjective x
  have hf : (j.stalkMap x).hom.Flat := Flat.stalkMap j x
  let _ := (j.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (j.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.ker_ideal_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : QuasiCompact f] (U : Y.affineOpens)
    (h : ∀ x : X, f x ∉ U.1) : f.ker.ideal U = ⊤ := by
  rw [Scheme.Hom.ker_apply]
  have hemp : f ⁻¹ᵁ U.1 = ⊥ := le_antisymm (fun x hx => (h x hx).elim) bot_le
  have : Subsingleton Γ(X, f ⁻¹ᵁ U.1) := by rw [hemp]; infer_instance
  rw [eq_top_iff]
  intro a _
  rw [RingHom.mem_ker]
  exact Subsingleton.elim _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.notMem_support_iInf {X : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) (h : ∀ i, (I i).ideal U = ⊤) : x ∉ (⨅ i, I i).support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx]
  have htop : (⨅ i, I i).ideal U = ⊤ := by
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply, eq_top_iff]
    exact le_iInf fun i => (h i).ge
  rw [htop]
  intro hm
  rw [Scheme.mem_zeroLocus_iff] at hm
  exact hm 1 (by simp) (by simpa using hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
