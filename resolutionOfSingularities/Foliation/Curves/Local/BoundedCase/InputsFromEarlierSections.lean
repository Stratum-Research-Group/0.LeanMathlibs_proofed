import Foliation.Curves.Local.BoundedCase.GoodChartExistence
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleStatements
import Foliation.Curves.Local.NormalModule.BasisChangeCompanion

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable (K : IntermediateField k Ω) (F : MonomialFrame K)

def EvalLiesInTopField : Prop :=
  ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense),
    S.IsCoeffBound C → (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
    ∀ e : S.FlatCoordIndex, S.denseEval zd C (S.coeff e) ∈ S.towerTopField

def liftBasisIndex (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) :
    Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ (T.snoc z).Index :=
  Sum.map id (Sum.map id (T.castSuccIdx z))

def BasisFieldsCompatibleWithTruncation : Prop :=
  ∀ (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω), (T.snoc z).IsBlockTower F → ∀ c : TowerChart F (T.snoc z), c.IsTowerChart →
    (∀ (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : Ω), s ∈ T.stageField F T.numBlocks →
      derivationToFun (c.basisDerivation (liftBasisIndex K F T z e)) s = derivationToFun (c.restrict.basisDerivation e) s) ∧
    (∀ (q : Fin n) (s : Ω), s ∈ T.stageField F T.numBlocks → derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) s = 0)

end Foliation.Curves.Local.BoundedCase
