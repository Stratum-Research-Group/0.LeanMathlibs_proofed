import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.RegularStalks
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafSupport
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.TrivialGradingInvariants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariant_of_trivialGrading (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K 0) (A : Subalgebra k K) : G.IsHomogeneous A := by
  intro a ha
  exact Submodule.mem_iSup_of_mem (0 : Fin 0 → ℤ) ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.mem_piece_zero G a, ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantIdeal_of_trivialGrading (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K 0) {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hSA, -, hS⟩ := h A hA hAV
  exact ⟨S, hSA, fun f _ => ⟨0, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.mem_piece_zero G f⟩, hS⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantSpace_of_trivialGrading (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K 0) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace V W) : G.IsCoveredByHomogeneousCharts V := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := h.2 R hR
  exact ⟨A, hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariant_of_trivialGrading G A, hRA, hAV⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dominates_trans {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates A B) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates B C) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_mono {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {I I' : S.IdealSheafData} (h : I ≤ I')
    (R : Subalgebra k K) : M.idealOfSheaf I R ⊆ M.idealOfSheaf I' R := by
  rintro f ⟨x, hx, hf⟩
  refine ⟨x, hx, Submodule.span_mono ?_ hf⟩
  exact Set.iUnion_mono fun U => Set.iUnion_mono fun _ => Set.image_mono (h U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.cosupportedIn_of_support_subset {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {I π : S.IdealSheafData}
    (h : (I.support : Set S) ⊆ π.support) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCosupportedIn M.pointSpace (M.idealOfSheaf I) (M.idealOfSheaf π) := by
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCosupportedInOfSupportSubset k K S M I π.support h
  intro R hR
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_mono M ?_ R).trans (hc R hR)
  exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.comap_ne_bot_of_isNowhereDense {Y : Scheme.{u}} (I : Y.IdealSheafData) {Z : Set Y} (hZ : IsNowhereDense Z)
    (hI : (I.support : Set Y) ⊆ Z) (U : Y.Opens) [Nonempty U] : I.comap U.ι ≠ ⊥ := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have hsub : (U : Set Y) ⊆ Z := fun y hy => by
    have : (⟨y, hy⟩ : U) ∈ ((I.comap U.ι).support : Set U) := by
      rw [h, Scheme.IdealSheafData.support_bot]; trivial
    rw [Scheme.IdealSheafData.support_comap] at this
    exact hI this
  have hi : (U : Set Y) ⊆ interior (closure Z) := interior_maximal (hsub.trans subset_closure) U.2
  have hZ' := hZ
  unfold IsNowhereDense at hZ'
  rw [hZ'] at hi
  exact hi x.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_modelPoint {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (h : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.Opens)
    [IsIntegral U] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel U (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (x : U) :
    IsIntegrallyClosed (M.point x) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isRegularLocalRing_stalk_opens h U x
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkRegularityIffImage _ Kf U M x).2).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_of_isRegularLocalRing _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.good_of_snc {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {R : Subalgebra k K}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular π R :=
  ⟨h.1.choose⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.TrivialGradingInvariants
