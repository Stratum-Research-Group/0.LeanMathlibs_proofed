import Foliation.Statement.RationalCharts
import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable section

structure SameTowerData (S : StrictHenselianSetting k Ω E) (D : Statement.RationalCharts.UniformizationData k Ω E) : Prop where
  K_eq : D.K = S.functionField
  A_eq : D.A = S.affineRing
  pT_iff : ∀ z : E, (∃ a : D.A, (a : E) = z ∧ a ∈ D.supportPrime) ↔ (∃ a : S.affineRing, (a : E) = z ∧ a ∈ S.centrePrime)
  r'_eq : D.numBoundary = S.numRoots
  m_eq : D.rootOrder = S.rootDegree
  n_eq : ∀ (i : Fin D.numBoundary) (l : Fin S.dim), (i : ℕ) = (l : ℕ) → D.n i = S.regularParams l
  ρ_eq : ∀ a : D.A, D.ρ a = S.residueEval (a : E)

open Classical in

def ListsMatch (S : StrictHenselianSetting k Ω E) (D : Statement.RationalCharts.UniformizationData k Ω E) (L : TowerChartList S) : Prop :=
  L.monomials = D.monomials.image (fun a : D.A => (a : E)) ∧ L.positiveValues = D.positiveValues ∧ L.divisors = D.divisorEquations.image (fun a : D.A => (a : E))

abbrev TowerCoordIdx (S : StrictHenselianSetting k Ω E) := S.extendedTower.Index ⊕ Fin (S.dim - S.numRoots)

def toSubalgebraOrZero (H : Subalgebra k E) (z : E) : H := by
  classical exact if h : z ∈ H then ⟨z, h⟩ else 0

def boundaryNat (S : StrictHenselianSetting k Ω E) (i : ℕ) : E := if h : i < S.dim then S.regularParams ⟨i, h⟩ else 0

def scaledBoundaryNat (S : StrictHenselianSetting k Ω E) (M : Fin S.dim → ℝ) (i : ℕ) : E := if h : i < S.dim then S.scaledParam M ⟨i, h⟩ else 0

def expNat (S : StrictHenselianSetting k Ω E) (M : Fin S.dim → ℝ) (i : ℕ) : ℝ := if h : i < S.dim then M ⟨i, h⟩ else 0

def towerCoordU (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : TowerCoordIdx S → E
  | .inl p => S.residueEvalInv (c.normalizedCoord p)
  | .inr l => scaledBoundaryNat S M (S.numRoots + l)

def towerCoordY (S : StrictHenselianSetting k Ω E) : TowerCoordIdx S → E
  | .inl p => S.towerCoordLift p
  | .inr l => boundaryNat S (S.numRoots + l)

def towerCoordCentre (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : TowerCoordIdx S → E
  | .inl p => S.residueEvalInv (c.center p)
  | .inr _ => 0

def towerCoordExp (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : TowerCoordIdx S → ℝ
  | .inl p => c.radius p
  | .inr l => expNat S M (S.numRoots + l)

def towerCoordIdxOfFin (S : StrictHenselianSetting k Ω E) (p : Fin (Fintype.card (TowerCoordIdx S))) : TowerCoordIdx S := (Fintype.equivFin (TowerCoordIdx S)).symm p

def towerChartOfRationalType (S : StrictHenselianSetting k Ω E) (D : Statement.RationalCharts.UniformizationData k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    Statement.RationalCharts.RationalChart D where
  κ := IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω))
  d := S.frame.residueTrdeg
  transcendenceBasis := S.transcendentalCoordLift
  R := S.chartScaledHenselization c M
  r := S.frame.valueRank
  c := Fintype.card (TowerCoordIdx S)
  monomialParam i := toSubalgebraOrZero _ (S.chartMonomialCoord c i)
  boundaryParam i := toSubalgebraOrZero _ (scaledBoundaryNat S M i)
  u p := toSubalgebraOrZero _ (towerCoordU S c M (towerCoordIdxOfFin S p))
  toAmbient := eps
  chartRootOrder := mp
  x := S.monomialCoordLift
  monomialExponent := qx
  boundaryExponent := nexp
  y p := towerCoordY S (towerCoordIdxOfFin S p)
  center p := towerCoordCentre S c (towerCoordIdxOfFin S p)
  radiusExponent := rh
  numCenterParams := je
  centerParam := e
  centerPoly := P

def lowerTowerSet (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) : Set Ω :=
  Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v}

def DnIsLeadCoeff (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (c : TowerChart S.frame S.extendedTower) : Prop :=
  ∀ p : S.extendedTower.Index, ∃ Q : Polynomial (Algebra.adjoin k (lowerTowerSet S p)), Irreducible Q ∧
    Polynomial.aeval (c.center p) Q = 0 ∧ ((Q.leadingCoeff : Algebra.adjoin k (lowerTowerSet S p)) : Ω) = L.towerDenominator p (c.center p)

def ClearsExponentDenominators (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (mp : ℕ) : Prop :=
  0 < mp ∧ S.rootDegree ∣ mp ∧ ∀ i, (mp : ℤ) • c.exponent i ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))

def TowerChartExists : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ,
      (∀ d i, Mf d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ Mf d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ Mf d i) →
    ∀ Q : RequirementRules S.extendedTower, Q.IsAdmissible S.frame →
      ∃ c : TowerChart S.frame S.extendedTower, c.IsTowerChart ∧ Q.Meets c ∧ MeetsTowerChartRules S L Cq c (Mf c.dataPairs) ∧
        ∃ mp : ℕ, ClearsExponentDenominators S c mp ∧ ∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp

def TowerChartResidueFieldEnlargementExists : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
      ∃ c' : TowerChart S.frame S.extendedTower, c'.exponent = c.exponent ∧ c'.center = c.center ∧ c'.radius = c.radius ∧ c.residueField ≤ c'.residueField ∧ c'.IsTowerChart ∧
        MeetsTowerChartRules S L Cq c' M ∧ (∀ Q : RequirementRules S.extendedTower, Q.Meets c → Q.Meets c') ∧ S.chartScaledHenselization c M ≤ S.chartScaledHenselization c' M ∧
        ∃ mp : ℕ, ClearsExponentDenominators S c' mp ∧ ∃ ζ ∈ c'.residueField, IsPrimitiveRoot ζ mp

def TowerChartIsRationalType : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (D : Statement.RationalCharts.UniformizationData k Ω E), SameTowerData S D →
    ∀ (L : TowerChartList S), L.IsValid → ListsMatch S D L → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
    DnIsLeadCoeff S L c → ∀ mp : ℕ, ClearsExponentDenominators S c mp → (∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) →
    ∃ (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
      (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
      (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
      (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))),
      (∀ z, eps z = S.residueEval (z : E)) ∧ (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsOfRationalType

def TowerChartLocalizationIndEtale : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
      (∀ x : S.chartScaledHenselization c M, S.residueEval (x : E) = 0 ↔ x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M) ∧
      ∃ h : S.kummerNormalization ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel,
        @Algebra.LocalIndEtale S.kummerNormalization (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

end

end Foliation.AllRanks.Local.TowerCharts
