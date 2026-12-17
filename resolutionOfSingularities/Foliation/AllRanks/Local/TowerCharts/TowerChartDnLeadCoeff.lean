import Foliation.AllRanks.Local.TowerCharts.TowerChartDefs
import Foliation.AllRanks.Local.RuleLists.ListLeadingCoefficient

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (c : TowerChart S.frame S.extendedTower) (h : IsLeadingCoeffOfIrreducible S L.towerDenominator)
    (halg : ∀ p : S.extendedTower.Index, IsAlgebraic (S.lowerTowerField p.1.val) (c.center p)) : DnIsLeadCoeff S L c := by
  intro p
  obtain ⟨Q, hQ, hQa, hlc⟩ := h p (c.center p) (halg p)
  exact ⟨Q, hQ, hQa, hlc.symm⟩

def SliceChartExistsWithDnLC : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (a : Fin S.dim → ℤ) (X : Derivation k E E), IsLogDerivation S X → IsHomogeneousDerivation S a X →
    frameVector S X ∉ boundedFrameVectors S →
    ∀ (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E),
      (∀ s ∈ Mon, MemRingOutsidePrime S s) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) →
      (∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) →
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ s ∈ Mon, IsIntegral S.affineRing (s * S.regularParams i)) →
      (∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) →
      ∃ S' : StrictHenselianSetting k Ω E, IsGradedStandard S' ∧ SameBaseData S S' ∧
      ∃ L : TowerChartList S', L.IsValid ∧ IsLeadingCoeffOfIrreducible S' L.towerDenominator ∧ L.monomials = Mon ∧ L.positiveValues = Pos ∧ L.divisors = Div ∧
      ∃ Cq : Ω → ℝ, S'.IsCentreBoundAdmissible Cq ∧
      ∃ (c : TowerChart S'.frame S'.extendedTower) (M : Fin S'.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S'.residueField) ∧ MeetsTowerChartRules S' L Cq c M ∧
      ∃ γ : ℝ, γ ∈ c.lattice ∧ MemMonomialMulLogDerivations (S'.chartScaledHenselization c M) (S'.chartBoundary c M) (S'.liftedMonomial γ) X ∧
      ∃ u1 : E, IsSliceCoordinate S' c M u1 ∧ IsUnitInSubalgebra (S'.chartScaledHenselization c M) (S'.liftedMonomial (-γ) * X u1)

theorem sliceChartExists_of_withDnLC (h : SliceChartExistsWithDnLC (k := k) (Ω := Ω) (E := E)) : UnboundedDerivationHasUnitCoordinate (k := k) (Ω := Ω) (E := E) := by
  intro S hS a X h1 h2 h3 Mon Pos Div h4 h5 h6 h7 h8
  obtain ⟨S', hS', hsd, L, hL, -, hmon, hpos, hdiv, rest⟩ := h S hS a X h1 h2 h3 Mon Pos Div h4 h5 h6 h7 h8
  exact ⟨S', hS', hsd, L, hL, hmon, hpos, hdiv, rest⟩

end Foliation.AllRanks.Local.TowerCharts
