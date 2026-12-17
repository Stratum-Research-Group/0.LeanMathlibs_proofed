import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_open_of_dense_of_generic {X : Scheme.{u}} [IsLocallyNoetherian X] {y : X}
    (hy : ∀ z : X, z ⤳ y → z = y) (U : X.Opens) (hU : Dense (U : Set X)) : y ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hN : NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  have hQ : QuasiSober V := V.isOpen.isOpenEmbedding_subtypeVal.quasiSober
  let y' : V := ⟨y, hyV⟩
  have hmax : ∀ z : V, z ⤳ y' → z = y' := fun z hz =>
    Subtype.ext (hy z.1 (hz.map continuous_subtype_val))
  have hc := @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.closure_mem_irreducibleComponents_of_minimal _ _ hQ _ _ hmax
  have hD : Dense ((Subtype.val ⁻¹' (U : Set X)) : Set V) :=
    hU.preimage V.isOpen.isOpenMap_subtype_val
  exact @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.mem_of_dense_of_generic _ _ hN _ hc _ (U.isOpen.preimage continuous_subtype_val) hD

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.dense_preimage_of_flat {X Y : Scheme.{u}} (h : X ⟶ Y) [Flat h] [IsLocallyNoetherian Y]
    (U : Y.Opens) (hU : Dense (U : Set Y)) : Dense ((h ⁻¹ᵁ U : X.Opens) : Set X) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨g, hgx, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.exists_generization_mem_irreducibleComponents x
  have hmax : ∀ z : Y, z ⤳ h g → z = h g := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap h hz
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.eq_of_specializes_generic hg hz']
  have hgU : h g ∈ U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_open_of_dense_of_generic hmax U hU
  exact hgx.mem_closed isClosed_closure (subset_closure hgU)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.normal_stalk_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)]
    (h : IsDomain (B.presheaf.stalk (f a)) ∧ IsIntegrallyClosed (B.presheaf.stalk (f a))) :
    IsDomain (A.presheaf.stalk a) ∧ IsIntegrallyClosed (A.presheaf.stalk a) := by
  obtain ⟨h1, h2⟩ := h
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  exact ⟨e.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Flat g] : Flat (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹Flat g›

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [IsPreimmersion g] :
    IsPreimmersion (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹IsPreimmersion g›

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
