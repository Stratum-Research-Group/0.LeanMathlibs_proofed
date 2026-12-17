import Foliation.Curves.Local.ThickTowers.CyclicBlocks

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure SplittingHypotheses {K : IntermediateField k Ω} (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop where

  isStandardFramedSetup : IsStandardFramedSetup K F

  differentialFormFacts : DifferentialFormFacts K F

  exists_thickTower : ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ T.stageField F T.numBlocks = S.tieField ∧ ∀ j t, T.generator j t ∈ K

  exists_relAlgClosure_eq : ∃ E : IntermediateField k Ω, E ≤ K ∧ S.tieField = relAlgClosure E

  splitting_mem_boundedDerivations : S.splitDerivation ∈ Curves.Local.Derivations.boundedDerivations k Ω

  splitting_mapsTo : ∀ a ∈ S.tieField, S.splitDerivation a ∈ S.tieField

  derivationOrder_splitting_eq : derivationOrder S.splitDerivation = (S.φ' : EReal)

  μ0_pos : 0 < S.μ0

def BlockConditionsUpTo {K : IntermediateField k Ω} (F : MonomialFrame K) (L : IntermediateField k Ω) (φ' : ℝ)
    (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  ∀ l < m,

    (∀ t : Fin (C.length l), C.elem l t ∈ algClosureInCompletion K) ∧ IsBreadthBlock K (C.levelField L l) (C.block l) ∧

    (∀ t : Fin (C.length l), breadth (C.levelField L l) (C.elem l t) = ((C.breadth φ' l t : ℝ) : EReal)) ∧

    IsValuationOrthogonal (C.levelField L l) (fun t : Fin (C.length l) => boundedDifferential (C.levelField L l) (C.elem l t)) ∧
    (∀ t : Fin (C.length l), differentialVal (C.levelField L l) (boundedDifferential (C.levelField L l) (C.elem l t)) = ((C.breadth φ' l t : ℝ) : EReal)) ∧

    (∀ t : Fin (C.length l), C.coeff l t ∈ residueCoordAlgClosure F ∧ (C.coeff l t ≠ 0 → ((C.length l : ℝ) - t) * φ' ∈ divisibleValueGroup K)) ∧

    0 < C.μ l ∧ 0 < C.ε l

def SplittingStructureUpTo (K : IntermediateField k Ω) (F : MonomialFrame K) (S : CyclicBlockSetting K) (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  BlockConditionsUpTo F S.tieField S.φ' C m ∧ CyclicLieEstimate F S.tieField S.splitDerivation S.φ' C C.μ C.ε m

variable {K : IntermediateField k Ω}

def BoundsSurviveSplittingChange (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  SplittingHypotheses F S → ∀ (C : CyclicBlockData Ω) (m : ℕ), SplittingStructureUpTo K F S C m →
    ∀ β : Derivation k Ω Ω, β ∈ boundedDerivationsKilling S.tieField → ((S.φ' + S.μ0 : ℝ) : EReal) ≤ derivationOrder β →
      CyclicLieEstimate F S.tieField (S.splitDerivation + β) S.φ' C (fun l => min (C.μ l) (S.μ0 / 2))
                       (fun l => min (C.ε l) (S.μ0 / 2)) m

def LieDerivativeValuationBound (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  SplittingHypotheses F S → ∀ (C : CyclicBlockData Ω) (m : ℕ), SplittingStructureUpTo K F S C m →
    ∀ δ ∈ spanDifferentials S.tieField (C.levelField S.tieField m), ∀ a : ℝ, (a : EReal) ≤ differentialVal S.tieField δ →
      (a : EReal) + (S.φ' : EReal) + C.muMin m ≤
        differentialVal (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation δ))

def GradedOperatorExistsUnique (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  SplittingHypotheses F S → ∀ (C : CyclicBlockData Ω) (m : ℕ), SplittingStructureUpTo K F S C m →
    (∀ l : ℝ, ∃! N : GradedPiece (C.levelField S.tieField m) l →+ GradedPiece (C.levelField S.tieField m) (l + S.φ'), IsGradedLieOperator F S C m l N) ∧
    ∀ (l : ℝ) (g : Ω), g ≠ 0 →
      ∀ (N : GradedPiece (C.levelField S.tieField m) l →+ GradedPiece (C.levelField S.tieField m) (l + S.φ'))
        (N' : GradedPiece (C.levelField S.tieField m) (l + addValReal g) →+ GradedPiece (C.levelField S.tieField m) (l + addValReal g + S.φ')),
      IsGradedLieOperator F S C m l N → IsGradedLieOperator F S C m (l + addValReal g) N' →
      ∀ (ω' ρ : BoundedDifferentials (C.levelField S.tieField m)) (hω' : (l : EReal) ≤ differentialVal (C.levelField S.tieField m) ω')
        (hρ : ((l + S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) ρ), N (gradedPieceMk hω') = gradedPieceMk hρ →
      ∀ hin : ((l + addValReal g : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (g • ω'),
        ∃ hout : ((l + addValReal g + S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (S.splitDerivation g • ω' + g • ρ),
          N' (gradedPieceMk hin) = gradedPieceMk hout

def NextBlockExists (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  SplittingHypotheses F S → ∀ (C : CyclicBlockData Ω) (m : ℕ), SplittingStructureUpTo K F S C m →
    (∀ z ∈ K, breadth (C.levelField S.tieField m) z = ⊤) ∨
      ∃ C' : CyclicBlockData Ω, C.AgreesBelow C' m ∧ SplittingStructureUpTo K F S C' (m + 1)

theorem splittingStructureUpTo_zero (F : MonomialFrame K) (S : CyclicBlockSetting K) (C : CyclicBlockData Ω) : SplittingStructureUpTo K F S C 0 :=
  ⟨fun l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩

end

end Foliation.AllRanks.Local.DenseTowers
