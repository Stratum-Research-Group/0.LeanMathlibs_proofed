import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace ExceptionalMemberBundle

def inrMembersToExceptional {X : Scheme.{u}} {ι : Type} {n : ℕ} (s : BlowupSequenceState X (ι ⊕ Fin n)) : BlowupSequenceState X ι :=
  ⟨s.W, s.π, fun i => s.M (Sum.inl i), List.ofFn (fun e => s.M (Sum.inr e)) ++ s.Ex⟩

theorem forall₂_ofFn {α β : Type*} (R : α → β → Prop) {n : ℕ} (a : Fin n → α) (b : Fin n → β) (h : ∀ e, R (a e) (b e)) :
    List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, ?_⟩
  intro i h₁ h₂
  simpa using h ⟨i, by simpa using h₁⟩

theorem isAdmissibleBlowupStep_inrMembersToExceptional {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type} {n : ℕ}
    (s t : BlowupSequenceState X (ι ⊕ Fin n)) (h : IsAdmissibleBlowupStep p Z s t) : IsAdmissibleBlowupStep p Z (inrMembersToExceptional s) (inrMembersToExceptional t) := by
  obtain ⟨C, f, hf, hsm, hC, hπ, hM, Ex', hEx, htEx⟩ := h
  refine ⟨C, f, hf, hsm, hC, hπ, fun i => hM (Sum.inl i), List.ofFn (fun e => t.M (Sum.inr e)) ++ Ex', ?_, ?_⟩
  · exact List.rel_append (forall₂_ofFn _ _ _ fun e => hM (Sum.inr e)) hEx
  · show List.ofFn (fun e => t.M (Sum.inr e)) ++ t.Ex = _
    rw [htEx]
    exact (List.append_assoc (List.ofFn fun e => t.M (Sum.inr e)) Ex' [C.comap f]).symm

end ExceptionalMemberBundle

theorem admissibleSequenceBundleExceptional : AdmissibleSequenceBundleExceptional.{u} := by
  intro k _ X p Z ι M Ex t h
  have h2 : IsReachableByAdmissibleBlowups p Z (ExceptionalMemberBundle.inrMembersToExceptional (BlowupSequenceState.initial (Sum.elim M (fun e => Ex.get e)) [])) (ExceptionalMemberBundle.inrMembersToExceptional t) :=
    Relation.ReflTransGen.lift (r := IsAdmissibleBlowupStep p Z) (p := IsAdmissibleBlowupStep p Z) ExceptionalMemberBundle.inrMembersToExceptional (ExceptionalMemberBundle.isAdmissibleBlowupStep_inrMembersToExceptional p Z) _ _ h
  have h0 : ExceptionalMemberBundle.inrMembersToExceptional (BlowupSequenceState.initial (Sum.elim M (fun e => Ex.get e)) []) = BlowupSequenceState.initial M Ex := by
    simp only [ExceptionalMemberBundle.inrMembersToExceptional, BlowupSequenceState.initial, Sum.elim_inl, Sum.elim_inr]
    rw [List.ofFn_get]
    exact congrArg (fun l => (⟨X, 𝟙 X, M, l⟩ : BlowupSequenceState X ι)) (List.append_nil Ex)
  rw [h0] at h2
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
