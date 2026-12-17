import Foliation.AllRanks.Local.TerminalCase.Statement.CoordinateData
import Foliation.AllRanks.Local.LieAlgebroid.GeometricObjects
import Foliation.Statement.CodimOneInputsLocalStep

universe u

namespace Foliation.AllRanks.Local.TerminalCase.Statement

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting LieAlgebroid Statement.RationalCharts Matrix

def GaloisFixedBasisOfBridge : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    (∀ g : Fin ρ → Ω, g ≠ 0 → tauSeminorm ch.frameOfResidueField T₁ T₂ g ≤ bd.toAlgebroid.anchorOrder g) →
    ∃ (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
      (T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)),
      IsUnit P.det ∧
      (∃ (T : BlockTower Ω) (z : Fin ch.firstNormalRank → Ω) (Rf : TowerChart ch.frameOfResidueField T),
        Statement.IsStandardDenseData (⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField) ∧
        ∀ l, ∑ m, P l m • ch.firstNormalBasis m =
          (⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField).liftToNormal ((⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField).relativeDifferentialDense l)) ∧
      (∀ g : Fin ρ → Ω, tauSeminorm ch.frameOfResidueField T₁' T₂ g = tauSeminorm ch.frameOfResidueField T₁ T₂ g) ∧
      (TerminalCoordData.mk bd.toAlgebroid ⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ bd.secondNormalModule T₁' T₂ ch.basisDegreeClass ch.complementDegreeClass).IsTerminalData
        ch.frameOfResidueField

end Foliation.AllRanks.Local.TerminalCase.Statement
