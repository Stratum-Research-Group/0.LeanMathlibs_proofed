import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.ChartQuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftToCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CompatibleCompositions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.fromSpecStalk_mem_basicOpen_iff {S : Scheme.{u}} (x : S) (U : S.Opens) (hx : x ∈ U) (s : Γ(S, U))
    (q : Spec (S.presheaf.stalk x)) :
    (S.fromSpecStalk x).base q ∈ S.basicOpen s ↔ (S.presheaf.germ U x hx).hom s ∉ q.asIdeal := by
  have e1 : (S.fromSpecStalk x).base q ∈ S.basicOpen s ↔
      q ∈ (S.fromSpecStalk x) ⁻¹ᵁ S.basicOpen s := Iff.rfl
  rw [e1, Scheme.preimage_basicOpen, Scheme.fromSpecStalk_app hx]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Scheme.basicOpen_res, basicOpen_eq_of_affine]
  have hsp : (S.fromSpecStalk x).base q ⤳ x := by
    have hr : (S.fromSpecStalk x).base q ∈ Set.range (S.fromSpecStalk x).base := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr
  have hq : q ∈ (S.fromSpecStalk x) ⁻¹ᵁ U := hsp.mem_open U.isOpen hx
  exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.compatible_comp {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S1 S2 S3 : Scheme.{u}} [IsIntegral S1]
    [IsIntegral S2] [IsIntegral S3] (M1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S1 k K) (M2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S2 k K) (M3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S3 k K)
    (f : S2 ⟶ S1) (g : S3 ⟶ S2) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M1 M2 f) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M2 M3 g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M1 M3 (g ≫ f) := by
  intro x a
  rw [Scheme.Hom.stalkMap_comp]
  exact (h2 x _).trans (h1 (g.base x) a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CompatibleCompositions
