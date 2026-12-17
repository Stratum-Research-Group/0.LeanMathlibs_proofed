import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def lowerTowerGenerators (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) : Set Ω :=
  Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v}

def IsLeadingCoeffOfIrreducible (S : StrictHenselianSetting k Ω E) (Dn : S.extendedTower.Index → Ω → Ω) : Prop :=
  ∀ (p : S.extendedTower.Index) (a : Ω), IsAlgebraic (S.lowerTowerField p.1.val) a →
    ∃ Q : Polynomial (Algebra.adjoin k (lowerTowerGenerators S p)), Irreducible Q ∧ Polynomial.aeval a Q = 0 ∧
      Dn p a = (Q.leadingCoeff : Ω)

def TowerChartListChoicesExistWithLeadingCoeff : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S →
    ∀ (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E) (genA nd : Finset E) (sI : Fin S.dim → E) (g1 : E)
      (dco : E → Fin S.dim → E) (scaled : Finset E),
      (∀ s ∈ Mon, MemRingOutsidePrime S s) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) →
      (∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) →
      ((genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing) →
      ((∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b) →
      (∀ i, MemRingOutsidePrime S (sI i) ∧ IsIntegral S.affineRing (sI i * S.regularParams i)) →
      (g1 ∈ Mon ∧ MemRingOutsidePrime S g1 ∧ 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) →
      (∀ dd ∈ Div, dd = ∑ i, S.regularParams i * dco dd i ∧ ∀ i, dco dd i ∈ S.kummerNormalization ∧ dco dd i ∈ scaled) →
      (∀ h ∈ scaled, h ∈ S.strictHenselization) →
      ∃ (C M0 : ℝ) (S0 : Finset Ω) (Dn : S.extendedTower.Index → Ω → Ω) (Mx : ℕ),
        (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, Dn, Mx⟩ : TowerChartList S).IsValid ∧ IsLeadingCoeffOfIrreducible S Dn

end Foliation.AllRanks.Local.RuleLists
