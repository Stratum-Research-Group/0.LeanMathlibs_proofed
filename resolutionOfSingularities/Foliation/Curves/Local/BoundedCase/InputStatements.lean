import Foliation.Curves.Local.BoundedCase.DerivationRestriction
import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements
import Foliation.Curves.Local.NormalModule.ChartFrameDecomposition
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def continuousExtension {K : IntermediateField k Ω} (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) :
    Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : algClosureInCompletion K, θ a = ((D a : algClosureInCompletion K) : Ω) then h.choose
  else 0

noncomputable def frameCoeffsOfDerivation {K : IntermediateField k Ω} (F : MonomialFrame K) (θ : Derivation k Ω Ω) :
    Fin F.valueRank ⊕ Fin F.residueTrdeg → Ω
  | .inl i => θ (F.valueCoord i) / F.valueCoord i
  | .inr j => θ (F.residueCoord j)

noncomputable def towerField {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) :
    IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ Set.range T.elemAt)

variable (K : IntermediateField k Ω) (F : MonomialFrame K)

def PhiBaseFieldEqInfFrameCoeffs : Prop :=
  IsStandardFramedSetup K F → ∀ θ ∈ Derivations.boundedDerivations k Ω, θ ≠ 0 → (∀ h ∈ completionIn K, θ h ∈ completionIn K) →
    derivationOrderOn (frameFieldAlgClosure F) (fun h => θ h) = ⨅ e, addVal (frameCoeffsOfDerivation F θ e)

def AdaptedTowerExists : Prop :=
  IsStandardFramedSetup K F → ∀ θ ∈ Derivations.boundedDerivations k Ω, θ ≠ 0 → (∀ h ∈ completionIn K, θ h ∈ completionIn K) →
    (derivationOrderOn (frameFieldAlgClosure F) (fun h => θ h) = derivationOrder θ → derivationOrder θ = 0) →
    ∃ A : AdaptedTowerData F θ, IsAdaptedTower A

def IntegralTranscendenceBasisExists : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → (∀ p, T.elemAt p ∈ K) →
    ∃ (n : ℕ) (z : Fin n → Ω), (∀ l, z l ∈ K) ∧ (∀ l, ‖z l‖ ≤ 1) ∧
      AlgebraicIndependent (towerField F T) z ∧
      ∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin (towerField F T) (Set.range z)) a

def TopFieldEqOfNoDenseBlock : Prop :=
  ∀ S : NormalModule.DenseBlockData F, S.IsStandard → S.trdeg = 0 → S.towerTopField = algClosureInCompletion K

def MaxThickChartExists : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → ∃ c : TowerChart F T, c.IsTowerChart

def CoeffValuationBoundExists : Prop :=
  ∀ S : NormalModule.DenseBlockData F, S.IsStandard → ∃ C : ℝ, S.IsCoeffBound C

def ContinuousExtensionOfBounded : Prop :=
  IsStandardFramedSetup K F → ∀ D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), RestrictsToNonzeroDerivation K D → IsBoundedDerivation D →
    continuousExtension D ∈ Derivations.boundedDerivations k Ω ∧ (∀ a : algClosureInCompletion K, continuousExtension D a = ((D a : algClosureInCompletion K) : Ω)) ∧
      ∀ h ∈ completionIn K, continuousExtension D h ∈ completionIn K

end Foliation.Curves.Local.BoundedCase
