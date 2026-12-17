import Foliation.Curves.Local.ThickTowers.DifferentialForms

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure CyclicBlockSetting (K : IntermediateField k Ω) where

  tieField : IntermediateField k Ω

  splitDerivation : Derivation k Ω Ω

  φ' : ℝ

  μ0 : ℝ

structure CyclicBlockSetting.IsStandard {K : IntermediateField k Ω} (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop where

  std : IsStandardFramedSetup K F

  omegaFacts : DifferentialFormFacts K F

  tieField_isTowerTop : ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ T.stageField F T.numBlocks = S.tieField ∧ ∀ j t, T.generator j t ∈ K

  exists_le_tieField_eq_relAlgClosure : ∃ E : IntermediateField k Ω, E ≤ K ∧ S.tieField = relAlgClosure E

  splitDerivation_mem_boundedDerivations : S.splitDerivation ∈ Derivations.boundedDerivations k Ω

  splitDerivation_mapsTo_tieField : ∀ a ∈ S.tieField, S.splitDerivation a ∈ S.tieField

  phi_splitDerivation : derivationOrder S.splitDerivation = (S.φ' : EReal)

  continuousExtensionMapsTo_splitDerivation : ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (S.splitDerivation h) (S.splitDerivation h')

  μ0_pos : 0 < S.μ0

structure CyclicBlockData (Ω : Type u) where

  length : ℕ → ℕ

  elem : ℕ → ℕ → Ω

  β : ℕ → ℝ

  coeff : ℕ → ℕ → Ω

  μ : ℕ → ℝ

  ε : ℕ → ℝ

namespace CyclicBlockData

variable (C : CyclicBlockData Ω)

def block (l : ℕ) : Fin (C.length l) → Ω := fun t => C.elem l t

def levelField (L : IntermediateField k Ω) : ℕ → IntermediateField k Ω
  | 0 => L
  | l + 1 => relAlgClosureAdjoin (levelField L l) (Set.range (C.block l))

def breadth (φ' : ℝ) (l t : ℕ) : ℝ := C.β l + t * φ'

def cyclicSuccessor {K : IntermediateField k Ω} (F : MonomialFrame K) (φ' : ℝ) (l t : ℕ) : Ω :=
  if t + 1 < C.length l then C.elem l (t + 1)
  else ∑ s ∈ Finset.range (C.length l), C.coeff l s * F.valuePow (((C.length l : ℝ) - s) * φ') * C.elem l s

def muMin (m : ℕ) : EReal := ⨅ (l : ℕ) (_ : l < m), ((C.μ l : ℝ) : EReal)

def AgreesBelow (C C' : CyclicBlockData Ω) (m : ℕ) : Prop :=
  ∀ l < m, C'.length l = C.length l ∧ C'.elem l = C.elem l ∧ C'.β l = C.β l ∧ C'.coeff l = C.coeff l ∧
    C'.μ l = C.μ l ∧ C'.ε l = C.ε l

end CyclicBlockData

def IsValuationOrthogonal (L : IntermediateField k Ω) {s : ℕ} (ω : Fin s → BoundedDifferentials L) : Prop :=
  ∀ h : Fin s → Ω, differentialVal L (∑ t, h t • ω t) = ⨅ t, (addVal (h t) + differentialVal L (ω t))

def CyclicBlockBreadthConditions {K : IntermediateField k Ω} (F : MonomialFrame K) (L : IntermediateField k Ω) (φ' : ℝ)
    (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  ∀ l < m,

    (∀ t : Fin (C.length l), C.elem l t ∈ K) ∧ IsBreadthBlock K (C.levelField L l) (C.block l) ∧

    (∀ t : Fin (C.length l), breadth (C.levelField L l) (C.elem l t) = ((C.breadth φ' l t : ℝ) : EReal)) ∧

    IsValuationOrthogonal (C.levelField L l) (fun t : Fin (C.length l) => boundedDifferential (C.levelField L l) (C.elem l t)) ∧
    (∀ t : Fin (C.length l), differentialVal (C.levelField L l) (boundedDifferential (C.levelField L l) (C.elem l t)) = ((C.breadth φ' l t : ℝ) : EReal)) ∧

    (∀ t : Fin (C.length l), C.coeff l t ∈ residueCoordAlgClosure F ∧ (C.coeff l t ≠ 0 → ((C.length l : ℝ) - t) * φ' ∈ divisibleValueGroup K)) ∧

    0 < C.μ l ∧ 0 < C.ε l

def CyclicLieEstimate {K : IntermediateField k Ω} (F : MonomialFrame K) (L : IntermediateField k Ω)
    (E : Derivation k Ω Ω) (φ' : ℝ) (C : CyclicBlockData Ω) (μ ε : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ l < m, ∀ t < C.length l, ∀ ω : BoundedDifferentials L,
    ω - boundedDifferential L (C.elem l t) ∈ spanDifferentials L (C.levelField L l) →
    ((C.breadth φ' l t - ε l : ℝ) : EReal) < differentialVal L ω →
    ((C.breadth φ' l t + φ' + μ l : ℝ) : EReal) ≤
      differentialVal (C.levelField L l) (restrictForm L (C.levelField L l) (lieDerivative L E ω) - boundedDifferential (C.levelField L l) (C.cyclicSuccessor F φ' l t))

def CyclicBlockStructure (K : IntermediateField k Ω) (F : MonomialFrame K) (S : CyclicBlockSetting K) (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  CyclicBlockBreadthConditions F S.tieField S.φ' C m ∧ CyclicLieEstimate F S.tieField S.splitDerivation S.φ' C C.μ C.ε m

variable {K : IntermediateField k Ω}

def CyclicLieEstimateStableUnderSplittingChange (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), CyclicBlockStructure K F S C m →
    ∀ β : Derivation k Ω Ω, β ∈ boundedDerivationsKilling S.tieField → ((S.φ' + S.μ0 : ℝ) : EReal) ≤ derivationOrder β →
      CyclicLieEstimate F S.tieField (S.splitDerivation + β) S.φ' C (fun l => min (C.μ l) (S.μ0 / 2))
                       (fun l => min (C.ε l) (S.μ0 / 2)) m

def LieBoundOnLevelDifferentials (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), CyclicBlockStructure K F S C m →
    ∀ δ ∈ spanDifferentials S.tieField (C.levelField S.tieField m), ∀ a : ℝ, (a : EReal) ≤ differentialVal S.tieField δ →
      (a : EReal) + (S.φ' : EReal) + C.muMin m ≤
        differentialVal (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation δ))

def IsGradedLieOperator (F : MonomialFrame K) (S : CyclicBlockSetting K) (C : CyclicBlockData Ω) (m : ℕ) (l : ℝ)
    (N : GradedPiece (C.levelField S.tieField m) l →+ GradedPiece (C.levelField S.tieField m) (l + S.φ')) : Prop :=
  ∀ (ω' : BoundedDifferentials (C.levelField S.tieField m)) (hω' : (l : EReal) ≤ differentialVal (C.levelField S.tieField m) ω') (ω : BoundedDifferentials S.tieField),
    restrictForm S.tieField (C.levelField S.tieField m) ω = ω' → (∀ i < m, ((l - C.μ i / 2 : ℝ) : EReal) < differentialVal S.tieField ω) →
    ∃ h2 : ((l + S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation ω)),
      N (gradedPieceMk hω') = gradedPieceMk h2

def GradedLieOperatorExistsUnique (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), CyclicBlockStructure K F S C m →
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

def NextCyclicBlockExists (F : MonomialFrame K) (S : CyclicBlockSetting K) : Prop :=
  S.IsStandard F → ∀ (C : CyclicBlockData Ω) (m : ℕ), CyclicBlockStructure K F S C m →
    (∀ z ∈ K, breadth (C.levelField S.tieField m) z = ⊤) ∨
      ∃ C' : CyclicBlockData Ω, C.AgreesBelow C' m ∧ CyclicBlockStructure K F S C' (m + 1)

theorem cyclicBlockStructure_zero (F : MonomialFrame K) (S : CyclicBlockSetting K) (C : CyclicBlockData Ω) : CyclicBlockStructure K F S C 0 :=
  ⟨fun l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩

theorem spanDifferentials_self_eq_bot (L : IntermediateField k Ω) : spanDifferentials L L = ⊥ := by
  rw [spanDifferentials, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  exact boundedDifferential_eq_zero_of_mem hx

theorem muMin_zero (C : CyclicBlockData Ω) : C.muMin 0 = ⊤ := by
  simp [CyclicBlockData.muMin]

end

end Foliation.Curves.Local.ThickTowers
