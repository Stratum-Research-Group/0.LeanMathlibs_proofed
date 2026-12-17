import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting LieAlgebroid Statement Curves.LocalToGlobal GradedData TowerCharts Statement.RationalCharts Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

noncomputable def bridgeTerminalData {D : UniformizationData k Ω E} {ρ : ℕ} (ch : FrameAndBasisChoice D ρ) (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength)
    (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
    (T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)) (T₂ : TurrittinDecomp bd.secondNormalModule) :
    TerminalCoordData k Ω (LieAlgebroid.KummerGradingGroup D) :=
  TerminalCoordData.mk bd.toAlgebroid ⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ bd.secondNormalModule T₁' T₂ ch.basisDegreeClass ch.complementDegreeClass

def IsBridgeOutput {D : UniformizationData k Ω E} {ρ : ℕ} (ch : FrameAndBasisChoice D ρ) (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength) (T₁ : TurrittinDecomp bd.firstNormalModule)
    (T₂ : TurrittinDecomp bd.secondNormalModule) (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
    (T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)) : Prop :=
  IsUnit P.det ∧
    (∃ (T : BlockTower Ω) (z : Fin ch.firstNormalRank → Ω) (Rf : TowerChart ch.frameOfResidueField T),
      Statement.IsStandardDenseData (⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField) ∧
      ∀ l, ∑ m, P l m • ch.firstNormalBasis m =
        (⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField).liftToNormal ((⟨0, T, ch.firstNormalRank, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData ch.frameOfResidueField).relativeDifferentialDense l)) ∧
    (∀ g : Fin ρ → Ω, tauSeminorm ch.frameOfResidueField T₁' T₂ g = tauSeminorm ch.frameOfResidueField T₁ T₂ g) ∧
    (TerminalCoordData.mk bd.toAlgebroid ⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ bd.secondNormalModule T₁' T₂ ch.basisDegreeClass ch.complementDegreeClass).IsTerminalData
      ch.frameOfResidueField

noncomputable def terminalBlockData {D : UniformizationData k Ω E} (F : MonomialFrame D.residueField) (Ty : BlockTower Ω) (g : Ty.Index → ℝ) (R0 : TowerChart F Ty)
    {c2 : ℕ} (z : Fin c2 → Ω) : Curves.Local.NormalModule.DenseBlockData F :=
  ⟨0, rescaledTower F Ty g, c2, z, rescaledChart R0 g⟩

structure IsBlockAndParameterChange {D : UniformizationData k Ω E} {ρ : ℕ} (ch : FrameAndBasisChoice D ρ) (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength)
    (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
    {T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)} {T₂ : TurrittinDecomp bd.secondNormalModule}
    (Ty : BlockTower Ω) (g : Ty.Index → ℝ) (R0 : TowerChart ch.frameOfResidueField Ty) (L : StableLattices (bridgeTerminalData ch bd P T₁' T₂))
    (znew : Fin ch.firstNormalRank → Ω) (T' : BlockTower Ω) (nnew : Fin ch.complementLength → E) (bnew : Fin ch.complementLength → Fin D.numBoundary → ℤ)
    (Z : RefinedBases (bridgeTerminalData ch bd P T₁' T₂)) : Prop where
  isC4Tower : IsMaxThickTowerWithDenseBlock D.residueField ch.frameOfResidueField (rescaledTower ch.frameOfResidueField Ty g) znew T'
  derivationFree : Statement.IsStandardDenseData (terminalBlockData ch.frameOfResidueField Ty g R0 znew)
  preimage_dz_eq : ∀ i, (terminalBlockData ch.frameOfResidueField Ty g R0 znew).liftToNormal ((terminalBlockData ch.frameOfResidueField Ty g R0 znew).relativeDifferentialDense i) =
    ∑ l, Z.refinedBasis₁ i l • ∑ m, P l m • ch.firstNormalBasis m
  preimageCoeff_mem_khat : ∀ i l, Z.refinedBasis₁ i l ∈ completionIn D.residueField
  isZNOut : Z.IsRefinedBases (K := D.residueField) L
  isParCompl : IsHomogeneousParameterCompletion D nnew bnew
  degree_eq : ∀ l, gradingDegree D (bnew l) = L.adaptedDegree₂ l
  residueClass_spec : ∀ i, ∃ b : Fin ch.complementLength → E, (∀ l, b l ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (nnew i - ∑ l, b l * ch.complement l) ∧
    ∀ l, IsResidue D (b l) (Z.refinedBasis₂ i l)

open Classical in

def ExistsBlockAndParameterChange : Prop :=
  ∀ (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), CharZero k → ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    (∀ g : Fin ρ → Ω, g ≠ 0 → tauSeminorm ch.frameOfResidueField T₁ T₂ g ≤ bd.toAlgebroid.anchorOrder g) →
    ∀ (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
      (T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)), IsBridgeOutput ch bd T₁ T₂ P T₁' →
    ∀ fr : TerminalFrame (bridgeTerminalData ch bd P T₁' T₂), fr.IsTerminalFrame ch.frameOfResidueField →
    ∀ (Ty : BlockTower Ω) (g : Ty.Index → ℝ), Ty.IsMaximalThick ch.frameOfResidueField →
      (∀ p, g p ∈ AddSubmonoid.closure (Set.range fr.frameExponent) ∧ ch.frameOfResidueField.valuePow (-(g p)) * Ty.elemAt p ∈ D.residueField) →
    ∀ R0 : TowerChart ch.frameOfResidueField Ty, R0.IsTowerChart → (∀ i, fr.frameExponent i ∈ R0.lattice) →
    ∀ L : StableLattices (bridgeTerminalData ch bd P T₁' T₂), L.IsStableLattices ch.frameOfResidueField fr →
    ∃ (znew : Fin ch.firstNormalRank → Ω) (T' : BlockTower Ω) (nnew : Fin ch.complementLength → E) (bnew : Fin ch.complementLength → Fin D.numBoundary → ℤ)
      (Z : RefinedBases (bridgeTerminalData ch bd P T₁' T₂)), IsBlockAndParameterChange ch bd P Ty g R0 L znew T' nnew bnew Z

structure SettingMatches (S : StrictHenselianSetting k Ω E) (D : UniformizationData k Ω E) (F : MonomialFrame D.residueField) (T : BlockTower Ω) {nz : ℕ}
    (z : Fin nz → Ω) (T' : BlockTower Ω) {e' : ℕ} (nl : Fin e' → E) : Prop where
  field_eq : S.residueField = D.residueField
  frame_heq : HEq S.frame F
  tower_eq : S.thickTower = T
  blockLength_eq : S.denseBlockLength = nz
  block_heq : HEq S.denseBlock z
  extendedTower_eq : S.extendedTower = T'
  numParams_eq : S.dim = D.numBoundary + e'
  param_completion : ∀ l : Fin e', boundaryNat S (D.numBoundary + l) = nl l

def ExistsSettingForData : Prop :=
  ∀ (n ρ : ℕ) (D : UniformizationData k Ω E), CharZero k → D.IsValid n ρ → D.StandingConventions →
    ∀ F : MonomialFrame D.residueField, IsStandardFramedSetup D.residueField F →
    ∀ (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω), IsMaxThickTowerWithDenseBlock D.residueField F T z T' →
    ∀ (e' : ℕ) (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ), IsHomogeneousParameterCompletion D nl bl →
    ∃ S : StrictHenselianSetting k Ω E, IsGradedStandard S ∧ SameTowerData S D ∧ SettingMatches S D F T z T' nl

open Classical in

def ExistsTerminalDataOverSetting : Prop :=
  ∀ (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), CharZero k → ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    (∀ g : Fin ρ → Ω, g ≠ 0 → tauSeminorm ch.frameOfResidueField T₁ T₂ g ≤ bd.toAlgebroid.anchorOrder g) →
    ∀ (P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω)
      (T₁' : TurrittinDecomp (⟨ch.firstNormalRank, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ : AlgebroidModule bd.toAlgebroid)), IsBridgeOutput ch bd T₁ T₂ P T₁' →
    ∀ fr : TerminalFrame (bridgeTerminalData ch bd P T₁' T₂), fr.IsTerminalFrame ch.frameOfResidueField →
    ∀ (abar : Fin ρ → Fin ch.frameOfResidueField.valueRank → Ω) (bbar : Fin ρ → Fin ch.frameOfResidueField.residueTrdeg → Ω), RescaledDerivationData ch.frameOfResidueField ρ fr.frameExponent fr.frameAnchor abar bbar →
    ∀ (Ty : BlockTower Ω) (g : Ty.Index → ℝ) (τ₀ η₀ : ℝ), TerminalTowerConclusion ch.frameOfResidueField ρ fr.frameExponent fr.frameAnchor abar bbar Ty g τ₀ η₀ →
    ∀ R0 : TowerChart ch.frameOfResidueField Ty, R0.IsTowerChart → R0.totalGap < ((min η₀ 1 : ℝ) : EReal) → (∀ i, fr.frameExponent i ∈ R0.lattice) →
      (∀ p, ch.frameOfResidueField.valuePow (-(g p)) * R0.center p ∈ henselizationField D.residueField) →
    ∀ L : StableLattices (bridgeTerminalData ch bd P T₁' T₂), L.IsStableLattices ch.frameOfResidueField fr →
    ∀ (znew : Fin ch.firstNormalRank → Ω) (T' : BlockTower Ω) (nnew : Fin ch.complementLength → E) (bnew : Fin ch.complementLength → Fin D.numBoundary → ℤ)
      (Z : RefinedBases (bridgeTerminalData ch bd P T₁' T₂)), IsBlockAndParameterChange ch bd P Ty g R0 L znew T' nnew bnew Z →
    ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → SameTowerData S D → SettingMatches S D ch.frameOfResidueField (rescaledTower ch.frameOfResidueField Ty g) znew T' nnew →
    ∃ TS : TerminalSettingData S (LieAlgebroid.KummerGradingGroup D), TS.IsTerminalSettingData ∧ extendedFoliation S.functionField TS.foliation = extendedFoliation D.K D.F ∧
      ∃ e : Fin TS.ρ ≃ Fin ρ, ∀ j, TS.derivBasis j = ch.basis (e j) ∧ TS.anchor j = bd.anchor (e j)

end Foliation.AllRanks.Local.TerminalCase
