import Foliation.AllRanks.Local.Splitting.FlatModuleSplitStep

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

abbrev ModulePiece (A : AlgebroidData k Ω) (q : ℕ) : Type u :=
  Σ d : ℕ, Matrix (Fin d) (Fin q) Ω × (Fin A.ρ → Matrix (Fin d) (Fin d) Ω) × (Fin A.ρ → Ω)

def pieceModule {A : AlgebroidData k Ω} {q : ℕ} (z : ModulePiece A q) : AlgebroidModule A := ⟨z.1, fun j => z.2.2.1 j - z.2.2.2 j • 1⟩

def IsGoodPiece {K : IntermediateField k Ω} (F : MonomialFrame K) {A : AlgebroidData k Ω} (M : AlgebroidModule A) (z : ModulePiece A M.rank) : Prop :=
  0 < z.1 ∧ (∀ j, entrywiseDeriv (A.basisAnchor j) z.2.1 + z.2.1 * M.connMatrix j = z.2.2.1 j * z.2.1) ∧
    (∀ j, ((z.1 : ℕ) : Ω) * z.2.2.2 j = (z.2.2.1 j).trace) ∧
    (∀ i j, ∑ m, A.structConst i j m * z.2.2.2 m = A.basisAnchor i (z.2.2.2 j) - A.basisAnchor j (z.2.2.2 i)) ∧
    (pieceModule z).IsFlat ∧ (∀ X s, ¬ ModuleSees F (pieceModule z) X s)

def IsGoodPieceList {K : IntermediateField k Ω} (F : MonomialFrame K) {A : AlgebroidData k Ω} (M : AlgebroidModule A) (L : List (ModulePiece A M.rank)) : Prop :=
  (∀ z ∈ L, IsGoodPiece F M z) ∧ (L.map fun z => z.1).sum = M.rank ∧
    (⨆ z ∈ L, Submodule.span Ω (Set.range z.2.1)) = ⊤

def decompositionOfPieces {A : AlgebroidData k Ω} (M : AlgebroidModule A) (L : List (ModulePiece A M.rank)) : TurrittinDecomp M :=
  ⟨L.length, fun a => (L.get a).1, fun a => (L.get a).2.1, fun a => (L.get a).2.2.1, fun a => (L.get a).2.2.2⟩

theorem sum_get {α : Type u} (L : List α) (f : α → ℕ) : ∑ a : Fin L.length, f (L.get a) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    show ∑ a : Fin (L.length + 1), f ((x :: L).get a) = _
    rw [Fin.sum_univ_succ]; simp [ih]

theorem decompositionOfPieces_isTurrittin {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} (M : AlgebroidModule A) (L : List (ModulePiece A M.rank))
    (hG : IsGoodPieceList F M L) : (decompositionOfPieces M L).IsTurrittin F := by
  classical
  obtain ⟨hok, hsum, hsp⟩ := hG
  have hok' : ∀ a : Fin L.length, IsGoodPiece F M (L.get a) := fun a => hok _ (List.get_mem L a)
  have hspan : Submodule.span Ω (Set.range (fun p : (Σ a : Fin (decompositionOfPieces M L).numPieces, Fin ((decompositionOfPieces M L).pieceDim a)) =>
      (decompositionOfPieces M L).pieceBasis p.1 p.2)) = ⊤ := by
    rw [eq_top_iff, ← hsp]
    refine iSup₂_le fun z hz => ?_
    obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hz
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨a, i⟩, rfl⟩
  refine ⟨fun a => (hok' a).1, ?_, hspan, fun a j => (hok' a).2.1 j, fun a j => (hok' a).2.2.1 j,
    fun a i j => (hok' a).2.2.2.1 i j, fun a => (hok' a).2.2.2.2.1, fun a => (hok' a).2.2.2.2.2⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
  rw [Fintype.card_sigma, Module.finrank_fin_fun]
  simp only [Fintype.card_fin]
  rw [← hsum]
  exact sum_get L (fun z => z.1)

end Foliation.AllRanks.Local.Splitting
