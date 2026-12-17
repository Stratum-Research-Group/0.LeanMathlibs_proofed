import Foliation.Curves.Local.NormalModule.DenseBlockData
import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.BoundedCase.ConstantsArithmetic

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def frameCoeffs (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Fin F.valueRank ⊕ Fin F.residueTrdeg → Ω
  | .inl i => derivationToFun D (F.valueCoord i) / F.valueCoord i
  | .inr j => derivationToFun D (F.residueCoord j)

def KillsBaseField (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop := ∀ e, frameCoeffs F D e = 0

def IsNormalised (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop :=
  KillsBaseField F D ∨ ((∀ e, ‖frameCoeffs F D e‖ ≤ 1) ∧ ∃ e, ‖frameCoeffs F D e‖ = 1)

noncomputable def maxFrameCoeffIndex (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (h : Nonempty (Fin F.valueRank ⊕ Fin F.residueTrdeg)) : Fin F.valueRank ⊕ Fin F.residueTrdeg :=
  (Finite.exists_max (fun e => ‖frameCoeffs F D e‖)).choose

noncomputable def maxFrameCoeff (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Ω := by
  classical exact if h : ∃ e, frameCoeffs F D e ≠ 0 then frameCoeffs F D (maxFrameCoeffIndex F D ⟨h.choose⟩) else 1

noncomputable def toAlgClosureInCompletion (K : IntermediateField k Ω) (a : Ω) : algClosureInCompletion K := by
  classical exact if h : a ∈ algClosureInCompletion K then ⟨a, h⟩ else 1

noncomputable def normalise (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) :
    Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
  (toAlgClosureInCompletion K (maxFrameCoeff F D))⁻¹ • D

noncomputable def phiBaseField (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : EReal :=
  ⨅ e, addVal (frameCoeffs F D e)

inductive ExponentCase
  | phiEqBaseField
  | exponentBelowPhi
  | exponentEqPhi
  | exponentAbovePhi
  deriving DecidableEq

open Classical in

noncomputable def caseExponents (cs : ExponentCase) {c2 : ℕ} (G : Fin c2 → Ω) (pL0 : EReal)
    (rhoMin C σ NStar s0 φ γT γ : ℝ) : Finset ℝ :=
  ({rhoMin - C - σ - γ, NStar - γ} : Finset ℝ) ∪ (if s0 ≠ 0 then {|s0|} else ∅) ∪
  match cs with
  | .phiEqBaseField => (Finset.univ.filter (fun i => G i ≠ 0)).image (fun i => addValReal (G i))
  | .exponentBelowPhi => (Finset.univ.filter (fun i => G i ≠ 0)).image (fun i => addValReal (G i) - s0) ∪
      (if pL0 ≠ ⊤ then {pL0.toReal - s0} else ∅)
  | .exponentEqPhi => (Finset.univ.filter (fun i => G i ≠ 0)).image (fun i => addValReal (G i) - s0) ∪
      (if pL0 ≠ ⊤ then {pL0.toReal - s0} else ∅) ∪ (if φ < γT then {γT - φ} else ∅)
  | .exponentAbovePhi => (Finset.univ.filter (fun i => G i ≠ 0)).image (fun i => addValReal (G i) - γ) ∪ {s0 - γ} ∪
      (if pL0 ≠ ⊤ then {pL0.toReal - γ} else ∅)

def GammaOnlyAtLevelZero {T : BlockTower Ω} (Q : ℝ → RequirementRules T) : Prop :=
  ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
    (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j

end Foliation.Curves.Local.BoundedCase
