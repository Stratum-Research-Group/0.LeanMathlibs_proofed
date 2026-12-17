import Foliation.AllRanks.Local.Statement.ConnectionMatrices
import Foliation.Curves.Local.NormalModule.LieDerivativeConnection

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsIntegralVector {n : Type} (w : n → Ω) : Prop := ∀ i, ‖w i‖ ≤ 1

def IsInMaximalIdealVector {n : Type} (w : n → Ω) : Prop := ∀ i, ‖w i‖ < 1

def EntriesValueGt {m n : Type} (A : Matrix m n Ω) (c : EReal) : Prop := ∀ i j, c < addVal (A i j)

def EntriesValueGe {m n : Type} (A : Matrix m n Ω) (c : EReal) : Prop := ∀ i j, c ≤ addVal (A i j)

def IsIntegralPoly (p : Polynomial Ω) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1

def PolyResidueEq (p p' : Polynomial Ω) : Prop := ∀ n, ‖(p - p').coeff n‖ < 1

def IsCoprimeResidue (p₁ p₂ : Polynomial Ω) : Prop :=
  ∃ a b : Polynomial Ω, IsIntegralPoly a ∧ IsIntegralPoly b ∧ PolyResidueEq (a * p₁ + b * p₂) 1

def MemRowLattice {q : ℕ} (P : Matrix (Fin q) (Fin q) Ω) (w : Fin q → Ω) : Prop := IsIntegralVector (w ᵥ* P⁻¹)

def IsLatticeInterBasis {q d : ℕ} (P : Matrix (Fin q) (Fin q) Ω) (M' : Submodule Ω (Fin q → Ω))
    (E : Matrix (Fin d) (Fin q) Ω) : Prop :=
  (∀ i, E i ∈ M') ∧ LinearIndependent Ω E ∧ (∀ i, MemRowLattice P (E i)) ∧
    ∀ w ∈ M', MemRowLattice P w → ∃ c : Fin d → Ω, IsIntegralVector c ∧ w = c ᵥ* E

def nablaVec (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (w : Fin q → Ω) : Fin q → Ω :=
  (fun j => D (w j)) + w ᵥ* B

def IsNablaStable (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (M' : Submodule Ω (Fin q → Ω)) : Prop :=
  ∀ w ∈ M', nablaVec D B w ∈ M'

def IsCyclicVectorData (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (v α : Fin q → Ω) : Prop :=
  LinearIndependent Ω (fun i : Fin q => (nablaVec D B)^[(i : ℕ)] v) ∧
    (nablaVec D B)^[q] v = -∑ j : Fin q, α j • (nablaVec D B)^[(j : ℕ)] v

open Classical in

noncomputable def cyclicSlope {q : ℕ} (α : Fin q → Ω) : EReal :=
  ⨅ j : Fin q, if α j = 0 then (⊤ : EReal) else ((addValReal (α j) / ((q : ℝ) - (j : ℕ)) : ℝ) : EReal)

noncomputable def minEigenvalueVal {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) : EReal :=
  ⨅ (μ : Ω) (_ : B.charpoly.IsRoot μ), addVal μ

def XModuleSees {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) {q : ℕ}
    (B : Matrix (Fin q) (Fin q) Ω) (s : ℝ) : Prop :=
  IsAdmissibleLevel F D s ∧
    ((D ≠ 0 ∧ ∃ v α : Fin q → Ω, IsCyclicVectorData D B v α ∧ cyclicSlope α = ((s : ℝ) : EReal)) ∨
      (D = 0 ∧ minEigenvalueVal B = ((s : ℝ) : EReal)))

noncomputable def scaledCompanionBasis {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) {q : ℕ}
    (B : Matrix (Fin q) (Fin q) Ω) (v : Fin q → Ω) (s₀ : ℝ) : Matrix (Fin q) (Fin q) Ω :=
  fun i => F.valuePow (-(((i : ℕ) : ℝ) * s₀)) • (nablaVec D B)^[(i : ℕ)] v

noncomputable def scaledCompanionDiag {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) (s₀ : ℝ) (i : ℕ) : Ω :=
  D (F.valuePow (-((i : ℝ) * s₀))) / F.valuePow (-((i : ℝ) * s₀))

noncomputable def scaledCompanionMatrix {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) {q : ℕ}
    (α : Fin q → Ω) (s₀ : ℝ) : Matrix (Fin q) (Fin q) Ω :=
  fun i j =>
    (if (j : ℕ) = (i : ℕ) + 1 then F.valuePow s₀ else 0) +
    (if (i : ℕ) + 1 = q then -(α j * F.valuePow (-(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀))) else 0) +
    (if i = j then scaledCompanionDiag F D s₀ (i : ℕ) else 0)

structure AlgebroidData (k Ω : Type u) [Field k] [NormedField Ω] [Algebra k Ω] where

  ρ : ℕ

  numBoundary : ℕ

  basisAnchor : Fin ρ → Derivation k Ω Ω

  structConst : Fin ρ → Fin ρ → Fin ρ → Ω

  boundaryCoeff : Fin ρ → Fin numBoundary → Ω

namespace AlgebroidData

variable (A : AlgebroidData k Ω)

noncomputable def anchor (X : Fin A.ρ → Ω) : Derivation k Ω Ω := ∑ j, X j • A.basisAnchor j

def boundaryCoeffApply (X : Fin A.ρ → Ω) (i : Fin A.numBoundary) : Ω := ∑ j, X j * A.boundaryCoeff j i

noncomputable def bracket (X Y : Fin A.ρ → Ω) : Fin A.ρ → Ω :=
  fun m => (∑ a, ∑ b, X a * Y b * A.structConst a b m) + A.anchor X (Y m) - A.anchor Y (X m)

noncomputable def anchorOrder (X : Fin A.ρ → Ω) : EReal := derivationOrder (A.anchor X)

noncomputable def anchorOrderOnBase {K : IntermediateField k Ω} (F : MonomialFrame K) (X : Fin A.ρ → Ω) : EReal :=
  derivationOrderOn (frameFieldAlgClosure F) (fun a => A.anchor X a)

noncomputable def horizontalOrder {K : IntermediateField k Ω} (F : MonomialFrame K) (X : Fin A.ρ → Ω) : EReal :=
  min (A.anchorOrderOnBase F X) (⨅ i : Fin A.numBoundary, addVal (A.boundaryCoeffApply X i))

def MemIsotropy (X : Fin A.ρ → Ω) : Prop := A.anchor X = 0 ∧ ∀ i, A.boundaryCoeffApply X i = 0

structure IsLieRinehart : Prop where
  basisAnchor_mem : ∀ a, A.basisAnchor a ∈ Curves.Local.Derivations.boundedDerivations k Ω
  structConst_self : ∀ a m, A.structConst a a m = 0
  structConst_antisymm : ∀ a b m, A.structConst b a m = -A.structConst a b m
  basisAnchor_bracket : ∀ a b, ⁅A.basisAnchor a, A.basisAnchor b⁆ = ∑ m, A.structConst a b m • A.basisAnchor m
  boundaryCoeff_bracket : ∀ a b i, ∑ m, A.structConst a b m * A.boundaryCoeff m i = A.basisAnchor a (A.boundaryCoeff b i) - A.basisAnchor b (A.boundaryCoeff a i)
  jacobi : ∀ a b c m,
    ((∑ e, A.structConst a b e * A.structConst e c m) - A.basisAnchor c (A.structConst a b m)) +
    ((∑ e, A.structConst b c e * A.structConst e a m) - A.basisAnchor a (A.structConst b c m)) +
    ((∑ e, A.structConst c a e * A.structConst e b m) - A.basisAnchor b (A.structConst c a m)) = 0

end AlgebroidData

structure AlgebroidModule (A : AlgebroidData k Ω) where
  rank : ℕ
  connMatrix : Fin A.ρ → Matrix (Fin rank) (Fin rank) Ω

namespace AlgebroidModule

variable {A : AlgebroidData k Ω} (M : AlgebroidModule A)

def IsFlat : Prop :=
  ∀ a b, entrywiseDeriv (A.basisAnchor a) (M.connMatrix b) - entrywiseDeriv (A.basisAnchor b) (M.connMatrix a) + M.connMatrix b * M.connMatrix a - M.connMatrix a * M.connMatrix b =
    ∑ m, A.structConst a b m • M.connMatrix m

def connMatrixAt (X : Fin A.ρ → Ω) : Matrix (Fin M.rank) (Fin M.rank) Ω := ∑ j, X j • M.connMatrix j

def twist (be : Fin A.ρ → Ω) : AlgebroidModule A := ⟨M.rank, fun j => M.connMatrix j - be j • (1 : Matrix (Fin M.rank) (Fin M.rank) Ω)⟩

end AlgebroidModule

def ModuleSees {K : IntermediateField k Ω} (F : MonomialFrame K) {A : AlgebroidData k Ω} (M : AlgebroidModule A) (X : Fin A.ρ → Ω) (s : ℝ) : Prop :=
  X ≠ 0 ∧ XModuleSees F (A.anchor X) (M.connMatrixAt X) s

def IsotropyActsNonNilpotently {A : AlgebroidData k Ω} (M : AlgebroidModule A) : Prop :=
  ∀ Y : Fin A.ρ → Ω, A.MemIsotropy Y → IsNilpotent (M.connMatrixAt Y) → Y = 0

structure TurrittinDecomp {A : AlgebroidData k Ω} (M : AlgebroidModule A) where
  numPieces : ℕ
  pieceDim : Fin numPieces → ℕ
  pieceBasis : (a : Fin numPieces) → Matrix (Fin (pieceDim a)) (Fin M.rank) Ω
  pieceMatrix : (a : Fin numPieces) → Fin A.ρ → Matrix (Fin (pieceDim a)) (Fin (pieceDim a)) Ω
  twistForm : Fin numPieces → Fin A.ρ → Ω

namespace TurrittinDecomp

variable {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)

def piece (a : Fin T.numPieces) : AlgebroidModule A := ⟨T.pieceDim a, fun j => T.pieceMatrix a j - T.twistForm a j • (1 : Matrix _ _ Ω)⟩

def twistFormApply (a : Fin T.numPieces) (X : Fin A.ρ → Ω) : Ω := ∑ j, X j * T.twistForm a j

noncomputable def minTwistFormVal (X : Fin A.ρ → Ω) : EReal := ⨅ a : Fin T.numPieces, addVal (T.twistFormApply a X)

structure IsTurrittin {K : IntermediateField k Ω} (F : MonomialFrame K) : Prop where
  pieceDim_pos : ∀ a, 0 < T.pieceDim a
  linearIndependent : LinearIndependent Ω (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2)
  span_eq_top : Submodule.span Ω (Set.range (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2)) = ⊤
  nabla_pieceBasis : ∀ a j, entrywiseDeriv (A.basisAnchor j) (T.pieceBasis a) + T.pieceBasis a * M.connMatrix j = T.pieceMatrix a j * T.pieceBasis a
  trace_pieceMatrix : ∀ a j, ((T.pieceDim a : ℕ) : Ω) * T.twistForm a j = (T.pieceMatrix a j).trace
  cocycle : ∀ a i j, ∑ m, A.structConst i j m * T.twistForm a m = A.basisAnchor i (T.twistForm a j) - A.basisAnchor j (T.twistForm a i)
  piece_isFlat : ∀ a, (T.piece a).IsFlat
  piece_not_sees : ∀ a, ∀ X : Fin A.ρ → Ω, ∀ s : ℝ, ¬ ModuleSees F (T.piece a) X s

end TurrittinDecomp

noncomputable def tauSeminorm {K : IntermediateField k Ω} (F : MonomialFrame K) {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A}
    (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂) (X : Fin A.ρ → Ω) : EReal :=
  min (A.horizontalOrder F X) (min (T₁.minTwistFormVal X) (T₂.minTwistFormVal X))

def HasConnMatrixAboveAnchorOrder {A : AlgebroidData k Ω} (M : AlgebroidModule A) (X : Fin A.ρ → Ω) : Prop :=
  ∃ P : Matrix (Fin M.rank) (Fin M.rank) Ω, IsUnit P.det ∧ EntriesValueGt (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P) (A.anchorOrder X)

def BothConnMatricesAboveAnchorOrder {K : IntermediateField k Ω} (F : MonomialFrame K) {A : AlgebroidData k Ω} (N₁ N₂ : AlgebroidModule A) (X : Fin A.ρ → Ω) : Prop :=
  A.anchorOrder X < A.horizontalOrder F X ∧ HasConnMatrixAboveAnchorOrder N₁ X ∧ HasConnMatrixAboveAnchorOrder N₂ X

structure AlgebroidSymmetry {A : AlgebroidData k Ω} (N₁ N₂ : AlgebroidModule A) where
  fieldAut : Ω ≃ₐ[k] Ω
  algebroidMatrix : Matrix (Fin A.ρ) (Fin A.ρ) Ω
  moduleMatrix₁ : Matrix (Fin N₁.rank) (Fin N₁.rank) Ω
  moduleMatrix₂ : Matrix (Fin N₂.rank) (Fin N₂.rank) Ω

namespace AlgebroidSymmetry

variable {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (S : AlgebroidSymmetry N₁ N₂)

def actAlgebroid (X : Fin A.ρ → Ω) : Fin A.ρ → Ω := (fun j => S.fieldAut (X j)) ᵥ* S.algebroidMatrix

def actModule₁ (w : Fin N₁.rank → Ω) : Fin N₁.rank → Ω := (fun j => S.fieldAut (w j)) ᵥ* S.moduleMatrix₁

def actModule₂ (w : Fin N₂.rank → Ω) : Fin N₂.rank → Ω := (fun j => S.fieldAut (w j)) ᵥ* S.moduleMatrix₂

structure IsSymmetry {K : IntermediateField k Ω} (F : MonomialFrame K) : Prop where
  fieldAut_isometry : ∀ a : Ω, ‖S.fieldAut a‖ = ‖a‖
  algebroidMatrix_unit : IsUnit S.algebroidMatrix.det
  moduleMatrix₁_unit : IsUnit S.moduleMatrix₁.det
  moduleMatrix₂_unit : IsUnit S.moduleMatrix₂.det
  anchor_act : ∀ X h, A.anchor (S.actAlgebroid X) (S.fieldAut h) = S.fieldAut (A.anchor X h)
  bracket_act : ∀ X Y, A.bracket (S.actAlgebroid X) (S.actAlgebroid Y) = S.actAlgebroid (A.bracket X Y)
  anchorOrder_act : ∀ X, A.anchorOrder (S.actAlgebroid X) = A.anchorOrder X
  anchorOrderOnBase_act : ∀ X, A.anchorOrderOnBase F (S.actAlgebroid X) = A.anchorOrderOnBase F X
  horizontalOrder_act : ∀ X, A.horizontalOrder F (S.actAlgebroid X) = A.horizontalOrder F X
  nabla_actModule₁ : ∀ X w, nablaVec (A.anchor (S.actAlgebroid X)) (N₁.connMatrixAt (S.actAlgebroid X)) (S.actModule₁ w) =
    S.actModule₁ (nablaVec (A.anchor X) (N₁.connMatrixAt X) w)
  nabla_actModule₂ : ∀ X w, nablaVec (A.anchor (S.actAlgebroid X)) (N₂.connMatrixAt (S.actAlgebroid X)) (S.actModule₂ w) =
    S.actModule₂ (nablaVec (A.anchor X) (N₂.connMatrixAt X) w)

end AlgebroidSymmetry

def IsResidueSplitting {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) {q : ℕ}
    (B P : Matrix (Fin q) (Fin q) Ω) (s : ℝ) (P₁ P₂ : Polynomial Ω)
    (M₁ M₂ : Submodule Ω (Fin q → Ω)) : Prop :=
  IsCompl M₁ M₂ ∧ IsNablaStable D B M₁ ∧ IsNablaStable D B M₂ ∧
    (∀ w, MemRowLattice P w → ∃ w₁ ∈ M₁, ∃ w₂ ∈ M₂, MemRowLattice P w₁ ∧ MemRowLattice P w₂ ∧ w = w₁ + w₂) ∧
    ∀ (Mi : Submodule Ω (Fin q → Ω)) (Pi : Polynomial Ω), (Mi = M₁ ∧ Pi = P₁) ∨ (Mi = M₂ ∧ Pi = P₂) →
      (∀ w ∈ Mi, MemRowLattice P w →
        IsInMaximalIdealVector ((w ᵥ* P⁻¹) ᵥ* Polynomial.aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi)) ∧
      (∀ c : Fin q → Ω, IsIntegralVector c → IsInMaximalIdealVector (c ᵥ* Polynomial.aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi) →
        ∃ w ∈ Mi, MemRowLattice P w ∧ IsInMaximalIdealVector (w ᵥ* P⁻¹ - c))

end Foliation.AllRanks.Local.Splitting
