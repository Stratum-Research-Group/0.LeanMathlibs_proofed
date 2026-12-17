import Foliation.Curves.Local.ThickTowers.CyclicBlocks

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure SplittingDatum (K : IntermediateField k Ω) where
  baseField : IntermediateField k Ω
  splitting : Derivation k Ω Ω
  μ0 : ℝ

structure SplittingDatum.IsStandard {K : IntermediateField k Ω} (F : MonomialFrame K) (S : SplittingDatum K) : Prop where
  std : IsStandardFramedSetup K F
  omegaFacts : DifferentialFormFacts K F
  exists_thick_tower : ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ T.stageField F T.numBlocks = S.baseField
  eq_relAlgClosure_subfield : ∃ E : IntermediateField k Ω, E ≤ K ∧ S.baseField = relAlgClosure E
  splitting_mem_boundedDerivations : S.splitting ∈ Curves.Local.Derivations.boundedDerivations k Ω
  splitting_mapsTo_baseField : ∀ a ∈ S.baseField, S.splitting a ∈ S.baseField
  phi_splitting_nonneg : (0 : EReal) ≤ derivationOrder S.splitting
  μ0_pos : 0 < S.μ0

structure CyclicBlockData (Ω : Type u) where
  blockSize : ℕ → ℕ
  elem : ℕ → ℕ → Ω
  β : ℕ → ℝ
  coeff : ℕ → ℕ → ℕ → Ω
  μ : ℕ → ℝ
  ε : ℕ → ℝ

namespace CyclicBlockData

variable (C : CyclicBlockData Ω)

def blockFamily (l : ℕ) : Fin (C.blockSize l) → Ω := fun t => C.elem l t

def level (L : IntermediateField k Ω) : ℕ → IntermediateField k Ω
  | 0 => L
  | l + 1 => relAlgClosureAdjoin (level L l) (Set.range (C.blockFamily l))

def nextComb (l t : ℕ) : Ω := ∑ s ∈ Finset.range (C.blockSize l), C.coeff l t s * C.elem l s

def infMu (m : ℕ) : EReal := ⨅ (l : ℕ) (_ : l < m), ((C.μ l : ℝ) : EReal)

def AgreeBelow (C C' : CyclicBlockData Ω) (m : ℕ) : Prop :=
  ∀ l < m, C'.blockSize l = C.blockSize l ∧ C'.elem l = C.elem l ∧ C'.β l = C.β l ∧ C'.coeff l = C.coeff l ∧
    C'.μ l = C.μ l ∧ C'.ε l = C.ε l

end CyclicBlockData

def BlockConditionsWithCoeff {K : IntermediateField k Ω} (F : MonomialFrame K) (L : IntermediateField k Ω) (C : CyclicBlockData Ω) (m : ℕ) :
    Prop :=
  ∀ l < m,
    IsBreadthBlock K (C.level L l) (C.blockFamily l) ∧
    (∀ t : Fin (C.blockSize l), breadth (C.level L l) (C.elem l t) = ((C.β l : ℝ) : EReal)) ∧
    IsValuationOrthogonal (C.level L l) (fun t : Fin (C.blockSize l) => boundedDifferential (C.level L l) (C.elem l t)) ∧
    (∀ t : Fin (C.blockSize l), differentialVal (C.level L l) (boundedDifferential (C.level L l) (C.elem l t)) = ((C.β l : ℝ) : EReal)) ∧
    (∀ t s : ℕ, C.coeff l t s ∈ residueCoordAlgClosure F) ∧
    0 < C.μ l ∧ 0 < C.ε l

def LieNextBound {K : IntermediateField k Ω} (_F : MonomialFrame K) (L : IntermediateField k Ω)
    (E : Derivation k Ω Ω) (C : CyclicBlockData Ω) (μ ε : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ l < m, ∀ t < C.blockSize l, ∀ ω : BoundedDifferentials L,
    ω - boundedDifferential L (C.elem l t) ∈ spanDifferentials L (C.level L l) →
    ((C.β l - ε l : ℝ) : EReal) < differentialVal L ω →
    ((C.β l + μ l : ℝ) : EReal) ≤
      differentialVal (C.level L l) (restrictForm L (C.level L l) (lieDerivative L E ω) - boundedDifferential (C.level L l) (C.nextComb l t))

def BlockAndLieNextConditions (K : IntermediateField k Ω) (F : MonomialFrame K) (S : SplittingDatum K) (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  BlockConditionsWithCoeff F S.baseField C m ∧ LieNextBound F S.baseField S.splitting C C.μ C.ε m

variable {K : IntermediateField k Ω}

def LieNextBoundPerturbation (F : MonomialFrame K) (S : SplittingDatum K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), BlockAndLieNextConditions K F S C m →
    ∀ β : Derivation k Ω Ω, β ∈ boundedDerivationsKilling S.baseField → ((S.μ0 : ℝ) : EReal) ≤ derivationOrder β →
      LieNextBound F S.baseField (S.splitting + β) C (fun l => min (C.μ l) (S.μ0 / 2)) (fun l => min (C.ε l) (S.μ0 / 2)) m

def LieDerivativeResBound (F : MonomialFrame K) (S : SplittingDatum K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), BlockAndLieNextConditions K F S C m →
    ∀ δ ∈ spanDifferentials S.baseField (C.level S.baseField m), ∀ a : ℝ, (a : EReal) ≤ differentialVal S.baseField δ →
      (a : EReal) + C.infMu m ≤ differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting δ))

def IsGradedLieOperator (_F : MonomialFrame K) (S : SplittingDatum K) (C : CyclicBlockData Ω) (m : ℕ) (l : ℝ)
    (N : GradedPiece (C.level S.baseField m) l →+ GradedPiece (C.level S.baseField m) l) : Prop :=
  ∀ (ω' : BoundedDifferentials (C.level S.baseField m)) (hω' : (l : EReal) ≤ differentialVal (C.level S.baseField m) ω') (ω : BoundedDifferentials S.baseField),
    restrictForm S.baseField (C.level S.baseField m) ω = ω' → (∀ i < m, ((l - C.μ i / 2 : ℝ) : EReal) < differentialVal S.baseField ω) →
    ∃ h2 : ((l : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting ω)),
      N (gradedPieceMk hω') = gradedPieceMk h2

def GradedLieOperatorExistsUnique (F : MonomialFrame K) (S : SplittingDatum K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), BlockAndLieNextConditions K F S C m →
    (∀ l : ℝ, ∃! N : GradedPiece (C.level S.baseField m) l →+ GradedPiece (C.level S.baseField m) l, IsGradedLieOperator F S C m l N) ∧
    ∀ (l : ℝ) (g : Ω), g ≠ 0 →
      ∀ (N : GradedPiece (C.level S.baseField m) l →+ GradedPiece (C.level S.baseField m) l)
        (N' : GradedPiece (C.level S.baseField m) (l + addValReal g) →+ GradedPiece (C.level S.baseField m) (l + addValReal g)),
      IsGradedLieOperator F S C m l N → IsGradedLieOperator F S C m (l + addValReal g) N' →
      ∀ (ω' ρ : BoundedDifferentials (C.level S.baseField m)) (hω' : (l : EReal) ≤ differentialVal (C.level S.baseField m) ω')
        (hρ : ((l : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m) ρ), N (gradedPieceMk hω') = gradedPieceMk hρ →
      ∀ hin : ((l + addValReal g : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m) (g • ω'),
        ∃ hout : ((l + addValReal g : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m) (S.splitting g • ω' + g • ρ),
          N' (gradedPieceMk hin) = gradedPieceMk hout

theorem blockAndLieNextConditions_zero (F : MonomialFrame K) (S : SplittingDatum K) (C : CyclicBlockData Ω) : BlockAndLieNextConditions K F S C 0 :=
  ⟨fun l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩

end

end Foliation.AllRanks.Local.TerminalTower
