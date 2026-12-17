import Foliation.AllRanks.Local.TowerCharts.TowerChartCondQ

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def TowerChartIsHensOrigin : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (D : Statement.RationalCharts.UniformizationData k Ω E), SameTowerData S D →
    ∀ (L : TowerChartList S), L.IsValid → ListsMatch S D L → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
    DnIsLeadCoeff S L c → ∀ mp : ℕ, ClearsExponentDenominators S c mp → (∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) →
    ∀ (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
      (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
      (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
      (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))),
      Statement.RationalCharts.IsHenselizationAtOrigin (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).κ
        (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).R (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars

def RootsAreUpConjugates (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))) : Prop :=
  ∀ (p : Fin (Fintype.card (TowerCoordIdx S))) (q : S.extendedTower.Index), towerCoordIdxOfFin S p = .inl q → c.center q ≠ 0 →
    ∀ a' ∈ ((P p).map (algebraMap (Algebra.adjoin k (Set.range (e p))) E)).roots,
      ∃ b ∈ conjugates (S.lowerTowerField q.1.val) (c.center q), a' = S.residueEvalInv b

def TowerChartCondBExists : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (D : Statement.RationalCharts.UniformizationData k Ω E), SameTowerData S D →
    ∀ (L : TowerChartList S), L.IsValid → ListsMatch S D L → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M),
    DnIsLeadCoeff S L c → ∀ mp : ℕ, ClearsExponentDenominators S c mp → (∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) →
    ∃ (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
      (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
      (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))),
      (∀ p i, ∃ q : S.CoordIndex, e p i = S.residueCoordLift q) ∧
      (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp (scaledGamCoeff S c mp)
        (expLatticeCoeff S c M D.numBoundary) rh je e P).CoordinateCondition ∧ RootsAreUpConjugates S c je e P

def TowerChartIsRationalWithRoots : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (D : Statement.RationalCharts.UniformizationData k Ω E), SameTowerData S D →
    ∀ (L : TowerChartList S), L.IsValid → ListsMatch S D L → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
    DnIsLeadCoeff S L c → ∀ mp : ℕ, ClearsExponentDenominators S c mp → (∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) →
    ∃ (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
      (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
      (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
      (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))),
      (∀ z, eps z = S.residueEval (z : E)) ∧ (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsOfRationalType ∧
        RootsAreUpConjugates S c je e P

theorem towerChartIsRationalType_of_withRoots (h : TowerChartIsRationalWithRoots (k := k) (Ω := Ω) (E := E)) : TowerChartIsRationalType (k := k) (Ω := Ω) (E := E) := by
  intro S hSG D hD L hL hLL Cq hCq c M hM hm hDn mp hmp hζ
  obtain ⟨eps, qx, nexp, rh, je, e, P, h1, h2, -⟩ := h S hSG D hD L hL hLL Cq hCq c M hM hm hDn mp hmp hζ
  exact ⟨eps, qx, nexp, rh, je, e, P, h1, h2⟩

end Foliation.AllRanks.Local.TowerCharts
