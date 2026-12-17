import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def ListDominationOnChart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La La' : DivisorList k K), IsFrameList ff V La →
    IsFrameList ff V La' → ∀ (A : Subalgebra k K) (h : Fin La.length → K) (h' : Fin La'.length → K),
    IsTrivializedAffine V La A h → IsTrivializedAffine V La' A h' →
    (∀ a, ∃ M : ℕ, 1 ≤ M ∧ ∃ c : Fin La'.length → ℤ,
      (∀ R ∈ spec A, spanIn R {h a ^ M} = spanIn R {∏ b, h' b ^ c b}) ∧
      ∀ b, ((La.order a * M : ℕ) : ℤ) ∣ c b * (La'.order b : ℤ)) →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A) →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La' h') (piGens K X π A)

theorem isListedPiece_of_dominates_of_chart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hchart : ListDominationOnChart K F X π) (hL0ba : ListedPieceOfGoodStarCover K F X π) : ListedPieceOfDominates K F X π := by
  intro hS ff V La La' hP hL' hdom
  refine hL0ba hS ff V La' hL' (fun R hR => ?_)
  obtain ⟨A, hRA, h, h', htr, htr', hcond⟩ := hdom R hR
  exact ⟨A, h', htr', hRA, hchart hS ff V La La' hP.1 hL' A h h' htr htr' hcond (hP.2 A h htr)⟩

theorem isListedPiece_of_leOn_of_chart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hchart : ListDominationOnChart K F X π) (hL0ba : ListedPieceOfGoodStarCover K F X π) : ListedPieceOfListLE K F X π :=
  isListedPiece_of_leOn_of_monotone K F X π (isListedPiece_of_dominates_of_chart K F X π hchart hL0ba)

end Foliation.AllRanks.Global.LocalGoodness
