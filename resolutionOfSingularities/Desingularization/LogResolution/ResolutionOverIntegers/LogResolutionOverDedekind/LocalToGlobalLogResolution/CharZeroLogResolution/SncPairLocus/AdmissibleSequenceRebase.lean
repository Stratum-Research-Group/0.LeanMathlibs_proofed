import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace AdmissibleBlowupPushforward

def pushforward {X W : Scheme.{u}} (π : W ⟶ X) {ι : Type} (s : BlowupSequenceState W ι) : BlowupSequenceState X ι :=
  ⟨s.W, s.π ≫ π, s.M, s.Ex⟩

theorem isAdmissibleBlowupStep_pushforward {k : Type u} [Field k] {X W : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (π : W ⟶ X) {Z : Set X}
    {Z' : Set W} (hZ : Z' ⊆ π.base ⁻¹' Z) {ι : Type} {s t : BlowupSequenceState W ι} (h : IsAdmissibleBlowupStep (π ≫ p) Z' s t) :
    IsAdmissibleBlowupStep p Z (pushforward π s) (pushforward π t) := by
  obtain ⟨C, f, hbl, hsm, hC, hπ, hM, Ex', hEx, hEx'⟩ := h
  refine ⟨C, f, hbl, ?_, ?_, ?_, hM, Ex', hEx, hEx'⟩
  · simpa only [pushforward, Category.assoc] using hsm
  · intro x hx
    have h1 : π.base (s.π.base x) ∈ Z := hZ (hC hx)
    exact h1
  · simp only [pushforward, hπ, Category.assoc]

end AdmissibleBlowupPushforward

theorem admissibleSequenceRebase : AdmissibleSequenceRebase.{u} := by
  intro k _ X W p π Z Z' ι M Ex t hZ h
  have h1 : IsReachableByAdmissibleBlowups p Z (AdmissibleBlowupPushforward.pushforward π (BlowupSequenceState.initial M Ex)) (AdmissibleBlowupPushforward.pushforward π t) :=
    Relation.ReflTransGen.lift (AdmissibleBlowupPushforward.pushforward π) (fun _ _ hab => AdmissibleBlowupPushforward.isAdmissibleBlowupStep_pushforward p π hZ hab) _ _ h
  simpa only [AdmissibleBlowupPushforward.pushforward, BlowupSequenceState.initial, Category.id_comp] using h1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
