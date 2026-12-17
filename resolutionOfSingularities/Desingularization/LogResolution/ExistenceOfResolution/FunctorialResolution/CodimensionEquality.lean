import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.RootTorsorPurity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionEquality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongUpgrades.exists_generic_point_of_closed {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X] {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, y ⤳ x → y = x := by
  have : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨x0, hx0⟩ := hne
  set C := irreducibleComponent (⟨x0, hx0⟩ : S) with hC
  have hCi : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCc : IsClosed C := isClosed_irreducibleComponent
  set η := hCi.genericPoint
  have hη : closure ({η} : Set S) = C := hCi.closure_genericPoint hCc
  refine ⟨η.1, η.2, fun y hy hyx => ?_⟩
  have hyx' : (⟨y, hy⟩ : S) ⤳ η := (subtype_specializes_iff _ _).2 hyx
  have hsub : C ⊆ closure ({(⟨y, hy⟩ : S)} : Set S) := by
    rw [← hη]; exact specializes_iff_closure_subset.1 hyx'
  have heq : closure ({(⟨y, hy⟩ : S)} : Set S) = C :=
    eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub
  have hmem : (⟨y, hy⟩ : S) ∈ closure ({η} : Set S) := by rw [hη, ← heq]; exact subset_closure rfl
  have hηy : η ⤳ (⟨y, hy⟩ : S) := specializes_iff_mem_closure.2 hmem
  exact congrArg Subtype.val (hyx'.antisymm hηy).eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.codim_eq_along_upgrade (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootTorsor.{u} p := by
  intro E Er q t hup hne
  have hq : Flat q := MorphismProperty.of_isPullback (P := @Flat) hup.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p Er.r0 Er.r0_pos).1
  have : IsLocallyNoetherian E.EE := by have := E.lft; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s
  have : IsLocallyNoetherian Er.EE := by have := Er.lft; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian Er.s
  obtain ⟨x, hx, hmin⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongUpgrades.exists_generic_point_of_closed (Er.I.support).isClosed hne
  have hI : Er.I = E.I.comap q := hup.2.2.2.1
  have h1 := Er.pure x hx hmin
  rw [hI] at hx hmin
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.stalk_ringKrullDim_eq_of_flat_of_pure q E.I (E.c : WithBot ℕ∞) E.pure x hx hmin
  rw [h1] at h2
  exact_mod_cast h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionEquality
