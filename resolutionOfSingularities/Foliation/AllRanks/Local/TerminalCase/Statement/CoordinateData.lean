import Foliation.AllRanks.Local.Splitting.AlgebroidModules
import Foliation.AllRanks.Local.Statement.ValuativeDerivations

universe u

namespace Foliation.AllRanks.Local.TerminalCase.Statement

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsCoeffwiseGaloisImage (K : IntermediateField k Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) {n : Type} (X X' : n → Ω) : Prop :=
  ∀ j, ContinuousExtensionMapsTo K σ (X j) (X' j)

def characterActionByDegree {Ξ : Type} [AddCommGroup Ξ] (ch : Multiplicative Ξ →* Ωˣ) {n : Type} (deg : n → Ξ) (X : n → Ω) :
    n → Ω :=
  fun j => ((ch (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω) * X j

def SameRowLattice {q : ℕ} (P P' : Matrix (Fin q) (Fin q) Ω) : Prop :=
  IsUnit P'.det ∧ IsIntegralMatrix (P' * P⁻¹) ∧ IsIntegralMatrix (P * P'⁻¹)

noncomputable def monomialDiagonal {K : IntermediateField k Ω} (F : MonomialFrame K) {q : ℕ} (lam : Fin q → ℝ) :
    Matrix (Fin q) (Fin q) Ω :=
  Matrix.diagonal (fun i => F.valuePow (lam i))

noncomputable def exponentSpread {q : ℕ} (lam : Fin q → ℝ) : ℝ := ⨆ i, ⨆ j, |lam i - lam j|

noncomputable def exponentMax {q : ℕ} (lam : Fin q → ℝ) : ℝ := ⨆ i, lam i

structure TerminalCoordData (k Ω : Type u) [Field k] [NormedField Ω] [Algebra k Ω] (Ξ : Type) where

  algebroid : AlgebroidData k Ω

  module₁ : AlgebroidModule algebroid

  module₂ : AlgebroidModule algebroid

  decomp₁ : TurrittinDecomp module₁

  decomp₂ : TurrittinDecomp module₂

  degree : Fin algebroid.ρ → Ξ

  degreeModule₂ : Fin module₂.rank → Ξ

namespace TerminalCoordData

variable {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ)

noncomputable def tauSeminorm {K : IntermediateField k Ω} (F : MonomialFrame K) (X : Fin D.algebroid.ρ → Ω) : EReal :=
  Splitting.tauSeminorm F D.decomp₁ D.decomp₂ X

noncomputable def boundaryLogCoeff {K : IntermediateField k Ω} (F : MonomialFrame K) (X : Fin D.algebroid.ρ → Ω) (l : Fin F.valueRank) : Ω :=
  D.algebroid.anchor X (F.valueCoord l) / F.valueCoord l

noncomputable def transcendentalCoordCoeff {K : IntermediateField k Ω} (F : MonomialFrame K) (X : Fin D.algebroid.ρ → Ω) (q : Fin F.residueTrdeg) : Ω :=
  D.algebroid.anchor X (F.residueCoord q)

def IsTauLatticeBasis {K : IntermediateField k Ω} (F : MonomialFrame K) (P : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω) : Prop :=
  IsUnit P.det ∧ ∀ X : Fin D.algebroid.ρ → Ω, (0 ≤ D.tauSeminorm F X ↔ MemRowLattice P X)

structure IsTerminalData {K : IntermediateField k Ω} (F : MonomialFrame K) : Prop where
  isAlgebroid : D.algebroid.IsLieRinehart
  flat₁ : D.module₁.IsFlat
  flat₂ : D.module₂.IsFlat
  noNilpotent : IsotropyActsNonNilpotently D.module₂
  decomp₁_isTurrittin : D.decomp₁.IsTurrittin F
  decomp₂_isTurrittin : D.decomp₂.IsTurrittin F
  structConst_mem_khat : ∀ a b m, D.algebroid.structConst a b m ∈ completionIn K
  boundaryCoeff_mem_khat : ∀ a i, D.algebroid.boundaryCoeff a i ∈ completionIn K
  connMatrix₁_mem_khat : ∀ j l l', D.module₁.connMatrix j l l' ∈ completionIn K
  connMatrix₂_mem_khat : ∀ j l l', D.module₂.connMatrix j l l' ∈ completionIn K
  anchor_commutes_galois : ∀ j, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D.algebroid.basisAnchor j h) (D.algebroid.basisAnchor j h')
  anchor_eq_zero_of_degree_ne_zero : ∀ j, D.degree j ≠ 0 → D.algebroid.basisAnchor j = 0 ∧ ∀ i, D.algebroid.boundaryCoeff j i = 0
  structConst_homogeneous : ∀ a b m, D.algebroid.structConst a b m ≠ 0 → D.degree m = D.degree a + D.degree b
  connMatrix₁_eq_zero_of_degree_ne_zero : ∀ j, D.degree j ≠ 0 → D.module₁.connMatrix j = 0
  connMatrix₂_homogeneous : ∀ j l l', D.module₂.connMatrix j l l' ≠ 0 → D.degreeModule₂ l' = D.degreeModule₂ l + D.degree j
  tauSeminorm_le_anchorOrder : ∀ X : Fin D.algebroid.ρ → Ω, X ≠ 0 → D.tauSeminorm F X ≤ D.algebroid.anchorOrder X

end TerminalCoordData

structure TerminalFrame {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) where
  frameExponent : Fin D.algebroid.ρ → ℝ
  frameMatrix : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω
  frameDegree : Fin D.algebroid.ρ → Ξ

namespace TerminalFrame

variable {Ξ : Type} [AddCommGroup Ξ] {D : TerminalCoordData k Ω Ξ} (fr : TerminalFrame D)

noncomputable def scaledFrameMatrix {K : IntermediateField k Ω} (F : MonomialFrame K) : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω :=
  fun j => F.valuePow (fr.frameExponent j) • fr.frameMatrix j

noncomputable def frameAnchor (j : Fin D.algebroid.ρ) : Derivation k Ω Ω := D.algebroid.anchor (fr.frameMatrix j)

noncomputable def scaledFrameAnchor {K : IntermediateField k Ω} (F : MonomialFrame K) (j : Fin D.algebroid.ρ) : Derivation k Ω Ω :=
  D.algebroid.anchor (fr.scaledFrameMatrix F j)

noncomputable def logDerivOfMonomial {K : IntermediateField k Ω} (F : MonomialFrame K) (j : Fin D.algebroid.ρ) (g : ℝ) : Ω :=
  fr.scaledFrameAnchor F j (F.valuePow g) / F.valuePow g

structure IsTerminalFrame {K : IntermediateField k Ω} (F : MonomialFrame K) : Prop where
  frameExponent_mem_divisibleValueGroup : ∀ j, fr.frameExponent j ∈ divisibleValueGroup K
  frameMatrix_mem_field : ∀ j l, fr.frameMatrix j l ∈ K
  frameMatrix_det_isUnit : IsUnit fr.frameMatrix.det
  frameMatrix_homogeneous : ∀ j l, fr.frameMatrix j l ≠ 0 → D.degree l = fr.frameDegree j
  scaledFrameMatrix_isLatticeBasis : D.IsTauLatticeBasis F (fr.scaledFrameMatrix F)

end TerminalFrame

structure StableLattices {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) where
  latticeBasis₁ : Matrix (Fin D.module₁.rank) (Fin D.module₁.rank) Ω
  latticeBasis₂ : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω
  adaptedBasis₁ : Matrix (Fin D.module₁.rank) (Fin D.module₁.rank) Ω
  adaptedExponent₁ : Fin D.module₁.rank → ℝ
  adaptedBasis₂ : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω
  adaptedExponent₂ : Fin D.module₂.rank → ℝ
  adaptedDegree₂ : Fin D.module₂.rank → Ξ

namespace StableLattices

variable {Ξ : Type} [AddCommGroup Ξ] [DecidableEq Ξ] {D : TerminalCoordData k Ω Ξ} (L : StableLattices D)

noncomputable def exponentBound : ℝ := exponentSpread L.adaptedExponent₁ + exponentSpread L.adaptedExponent₂ + 1

structure IsStableLattices {K : IntermediateField k Ω} (F : MonomialFrame K) (fr : TerminalFrame D) : Prop where
  latticeBasis₁_det_isUnit : IsUnit L.latticeBasis₁.det
  latticeBasis₂_det_isUnit : IsUnit L.latticeBasis₂.det
  latticeBasis₁_isGaloisStableLattice : IsGaloisStableLattice K L.latticeBasis₁
  latticeBasis₂_isGaloisStableLattice : IsGaloisStableLattice K L.latticeBasis₂
  latticeBasis₂_graded : IsGradedLattice D.degreeModule₂ L.latticeBasis₂
  latticeBasis₁_connection_integral : ∀ j, IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₁.connMatrixAt (fr.scaledFrameMatrix F j)) L.latticeBasis₁)
  latticeBasis₂_connection_integral : ∀ j, IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₂.connMatrixAt (fr.scaledFrameMatrix F j)) L.latticeBasis₂)
  adaptedBasis₁_mem_kh : ∀ i l, L.adaptedBasis₁ i l ∈ henselizationField K
  adaptedBasis₂_mem_kh : ∀ i l, L.adaptedBasis₂ i l ∈ henselizationField K
  adaptedBasis₂_homogeneous : ∀ i l, L.adaptedBasis₂ i l ≠ 0 → D.degreeModule₂ l = L.adaptedDegree₂ i
  adaptedExponent₁_mem_divisibleValueGroup : ∀ i, L.adaptedExponent₁ i ∈ divisibleValueGroup K
  adaptedExponent₂_mem_divisibleValueGroup : ∀ i, L.adaptedExponent₂ i ∈ divisibleValueGroup K
  latticeBasis₁_sameRowLattice_adapted : SameRowLattice L.latticeBasis₁ (monomialDiagonal F L.adaptedExponent₁ * L.adaptedBasis₁)
  latticeBasis₂_sameRowLattice_adapted : SameRowLattice L.latticeBasis₂ (monomialDiagonal F L.adaptedExponent₂ * L.adaptedBasis₂)

end StableLattices

structure RefinedBases {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) where
  refinedBasis₁ : Matrix (Fin D.module₁.rank) (Fin D.module₁.rank) Ω
  refinedBasis₂ : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω

namespace RefinedBases

variable {Ξ : Type} [AddCommGroup Ξ] [DecidableEq Ξ] {D : TerminalCoordData k Ω Ξ} (Z : RefinedBases D)

structure IsRefinedBases {K : IntermediateField k Ω} (L : StableLattices D) : Prop where
  refinedBasis₁_close_adapted : ∃ ep : Matrix (Fin D.module₁.rank) (Fin D.module₁.rank) Ω, (∀ i j, ((L.exponentBound : ℝ) : EReal) < addVal (ep i j)) ∧ Z.refinedBasis₁ = (1 + ep) * L.adaptedBasis₁
  refinedBasis₂_mem_field : ∀ i l, Z.refinedBasis₂ i l ∈ K
  refinedBasis₂_homogeneous : ∀ i l, Z.refinedBasis₂ i l ≠ 0 → D.degreeModule₂ l = L.adaptedDegree₂ i
  refinedBasis₂_close_adapted : ∃ ep : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω, (∀ i j, ((L.exponentBound : ℝ) : EReal) < addVal (ep i j)) ∧ Z.refinedBasis₂ = (1 + ep) * L.adaptedBasis₂

end RefinedBases

noncomputable def rescaledTower {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) (g : T.Index → ℝ) : BlockTower Ω :=
  ⟨T.numBlocks, T.blockLen, fun j t => F.valuePow (-(g ⟨j, t⟩)) * T.generator j t⟩

noncomputable def rescaledChart {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (g : T.Index → ℝ) :
    TowerChart F (rescaledTower F T g) :=
  { c.toBaseChart with center := fun p => F.valuePow (-(g p)) * c.center p, radius := fun p => c.radius p - g p }

end Foliation.AllRanks.Local.TerminalCase.Statement
