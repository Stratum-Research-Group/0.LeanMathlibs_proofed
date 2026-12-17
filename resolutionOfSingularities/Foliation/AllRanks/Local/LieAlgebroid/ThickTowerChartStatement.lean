import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockReduction
import Foliation.Curves.Local.BoundedCase.GoodChartStatements

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def fieldBelowBlock {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ {v | ∃ p : T.Index, p.1.val < j ∧ T.elemAt p = v})

def HasCentredUnitCharts (K : IntermediateField k Ω) (F : MonomialFrame K) (T : BlockTower Ω) (δ : Derivation k Ω Ω) (φ s : EReal)
    (m0 : ℕ) : Prop :=
  ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧ φ < (γ : EReal) ∧
      (γ : EReal) < s ∧
      (∃ mp : ℕ, 0 < mp ∧ m0 ∣ mp ∧
        (∀ i, (mp : ℤ) • c.exponent i ∈ AddSubgroup.closure (Set.range fun j => addValReal (F.valueCoord j))) ∧
        ∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) ∧
      ∃ θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), (∀ h : T.stageField F T.numBlocks, (θ h : Ω) = F.valuePow (-γ) * δ (h : Ω)) ∧
        θ ∈ c.logDerivations ∧
        ∃ p : T.Index, F.valuePow (-γ) * δ (c.normalizedCoord p) ∈ c.stageRing T.numBlocks ∧ F.valuePow (-γ) * δ (c.normalizedCoord p) ≠ 0 ∧
          (F.valuePow (-γ) * δ (c.normalizedCoord p))⁻¹ ∈ c.stageRing T.numBlocks ∧
          (c.center p ≠ 0 → ∀ a' ∈ Curves.LocalToGlobal.StrictHenselianSetting.conjugates (fieldBelowBlock F T p.1.val) (c.center p), a' ≠ c.center p →
            addValReal (c.center p - a') ≤ c.radius p)

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting Statement.RationalCharts Slicing

def ExistsThickTowerWithCentredUnitCharts : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch → bd.toAlgebroid.IsLieRinehart → bd.firstNormalModule.IsFlat → bd.secondNormalModule.IsFlat →
    ∀ (g : Fin ρ → Ω) (X : Derivation k E E), (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      IsHomogeneousDerivation D 0 X → IsFoliationLogDerivation D X → HasResidueCoordinates D ch.basis X g → IsResidueDerivation D X (bd.toAlgebroid.anchor g) →

      bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g → CyclicSlopesExceedPhi bd.toAlgebroid bd.firstNormalModule g →
      ∀ s : EReal, bd.toAlgebroid.anchorOrder g < s → s ≤ bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g →
      ∃ (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω), IsMaxThickTowerWithDenseBlock D.residueField ch.frameOfResidueField T z T' ∧
        HasCentredUnitCharts D.residueField ch.frameOfResidueField T' (bd.toAlgebroid.anchor g) (bd.toAlgebroid.anchorOrder g) s D.rootOrder

end Foliation.AllRanks.Local.LieAlgebroid
