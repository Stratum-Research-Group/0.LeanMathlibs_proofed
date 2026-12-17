import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubschemeSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponent_eq_of_isDomain_stalk {X : Scheme.{u}} (x : X) (hd : IsDomain (X.presheaf.stalk x))
    {Z Z' : Set X} (hZ : Z ∈ irreducibleComponents X) (hZ' : Z' ∈ irreducibleComponents X)
    (hx : x ∈ Z) (hx' : x ∈ Z') : Z = Z' := by
  let T := Set.range (X.fromSpecStalk x)
  have hT : IsIrreducible T := by
    have := IrreducibleSpace.isIrreducible_univ (Spec (X.presheaf.stalk x))
    simpa [T, Set.image_univ] using this.image _ (X.fromSpecStalk x).continuous.continuousOn
  have hgen : ∀ y, y ⤳ x → y ∈ T := by
    intro y hy
    show y ∈ Set.range (X.fromSpecStalk x)
    rw [Scheme.range_fromSpecStalk]
    exact hy
  have key : ∀ {W : Set X}, W ∈ irreducibleComponents X → x ∈ W → W = closure T := by
    intro W hW hxW
    have hWc := isClosed_of_mem_irreducibleComponents W hW
    have hη : hW.1.genericPoint ∈ T := by
      apply hgen
      rw [specializes_iff_mem_closure, hW.1.closure_genericPoint hWc]
      exact hxW
    have h1 : W ⊆ closure T := by
      rw [← hW.1.closure_genericPoint hWc]
      exact closure_mono (Set.singleton_subset_iff.mpr hη)
    exact le_antisymm h1 (hW.2 hT.closure h1)
  rw [key hZ hx, key hZ' hx']

section

variable (X : Scheme.{u}) [IsNoetherian X] (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
include hZ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.mem_irreducibleComponentOpen_of_isRegularLocalRing (x : X) (hx : x ∈ Z)
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : x ∈ X.irreducibleComponentOpen Z := by
  show x ∈ (⋃₀ (irreducibleComponents X \ {Z}))ᶜ
  rintro ⟨Z', ⟨hZ', hne⟩, hxZ'⟩
  exact hne (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponent_eq_of_isDomain_stalk x (_root_.IsRegularLocalRing.isDomain _) hZ' hZ hxZ' hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isRegularLocalRing_stalk_irreducibleComponent_iff (y : X.irreducibleComponent Z hZ)
    (hy : X.irreducibleComponentι Z hZ y ∈ X.irreducibleComponentOpen Z) :
    IsRegularLocalRing ((X.irreducibleComponent Z hZ).presheaf.stalk y) ↔
      IsRegularLocalRing (X.presheaf.stalk (X.irreducibleComponentι Z hZ y)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_irreducibleComponentι X Z hZ y hy
  let e := (asIso ((X.irreducibleComponentι Z hZ).stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm,
    fun _ => IsRegularLocalRing.of_ringEquiv e⟩

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubschemeSupplement
