import Foliation.AllRanks.Local.RuleLists.UnitCoordinateUniformLeadingCoeff

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def ExistsUniformUnitChartOfTangent : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (a : Fin S.dim → ℤ) (X : Derivation k E E), IsLogDerivation S X → IsHomogeneousDerivation S a X →
    frameVector S X ∉ boundedFrameVectors S → (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) →
    ∀ (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E),
      (∀ s ∈ Mon, MemRingOutsidePrime S s) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) →
      (∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) →
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ s ∈ Mon, IsIntegral S.affineRing (s * S.regularParams i)) →
      (∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) →
      ∃ S' : StrictHenselianSetting k Ω E, IsGradedStandard S' ∧ SameBaseData S S' ∧
      ∃ L : TowerChartList S', L.IsValid ∧ L.monomials = Mon ∧ L.positiveValues = Pos ∧ L.divisors = Div ∧
      ∀ Dn : S'.extendedTower.Index → Ω → Ω,
        (∀ (p : S'.extendedTower.Index) (a : Ω),
          Dn p a ∈ Algebra.adjoin k ((S'.lowerTowerField p.1.val : Set Ω) ∩
            (Set.range S'.frame.valueCoord ∪ Set.range S'.frame.residueCoord ∪ {v | ∃ q : S'.extendedTower.Index, q.1.val < p.1.val ∧ S'.extendedTower.elemAt q = v})) ∧
          Dn p a ≠ 0 ∧ (IsAlgebraic (S'.lowerTowerField p.1.val) a →
            IsIntegral (Algebra.adjoin k (Set.range S'.frame.valueCoord ∪ Set.range S'.frame.residueCoord ∪
              {v | ∃ q : S'.extendedTower.Index, q.1.val < p.1.val ∧ S'.extendedTower.elemAt q = v})) (Dn p a * a))) →
      ∃ Cq : Ω → ℝ, S'.IsCentreBoundAdmissible Cq ∧
      ∃ (c : TowerChart S'.frame S'.extendedTower) (M : Fin S'.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S'.residueField) ∧
        MeetsTowerChartRules S' { L with towerDenominator := Dn } Cq c M ∧
      ∃ γ : ℝ, γ ∈ c.lattice ∧ MemMonomialMulLogDerivations (S'.chartScaledHenselization c M) (S'.chartBoundary c M) (S'.liftedMonomial γ) X ∧
      ∃ u1 : E, IsSliceCoordinate S' c M u1 ∧ IsUnitInSubalgebra (S'.chartScaledHenselization c M) (S'.liftedMonomial (-γ) * X u1)

end Foliation.AllRanks.Local.LieAlgebroid
