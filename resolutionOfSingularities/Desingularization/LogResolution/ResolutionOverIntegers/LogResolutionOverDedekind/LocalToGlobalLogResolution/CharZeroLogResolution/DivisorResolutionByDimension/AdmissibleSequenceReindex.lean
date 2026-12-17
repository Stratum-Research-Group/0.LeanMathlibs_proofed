import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace AdmissibleBlowupReindex

def reindexMembers {X : Scheme.{u}} {ι κ : Type} (g : κ → ι) (s : BlowupSequenceState X ι) : BlowupSequenceState X κ :=
  ⟨s.W, s.π, s.M ∘ g, s.Ex⟩

theorem isAdmissibleBlowupStep_reindexMembers {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι κ : Type}
    (g : κ → ι) {s t : BlowupSequenceState X ι} (h : IsAdmissibleBlowupStep p Z s t) : IsAdmissibleBlowupStep p Z (reindexMembers g s) (reindexMembers g t) := by
  obtain ⟨C, f, hbl, hsm, hC, hπ, hM, Ex', hEx, hEx'⟩ := h
  exact ⟨C, f, hbl, hsm, hC, hπ, fun j => hM (g j), Ex', hEx, hEx'⟩

end AdmissibleBlowupReindex

theorem admissibleSequenceReindex : AdmissibleSequenceReindex.{u} := by
  intro k _ X p Z ι κ g M Ex t h
  exact Relation.ReflTransGen.lift (AdmissibleBlowupReindex.reindexMembers g) (fun _ _ hab => AdmissibleBlowupReindex.isAdmissibleBlowupStep_reindexMembers p Z g hab) _ _ h

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
