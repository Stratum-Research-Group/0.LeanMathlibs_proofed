import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCaseOverSetting
import Foliation.AllRanks.Local.LieAlgebroid.RuleListScaledPart
import Foliation.AllRanks.Local.LieAlgebroid.UniformUnitChartOfTangentStatement
import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCase
import Foliation.AllRanks.Local.GradedData.GradedFrameDerivations

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem ruleList_finite (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (X : Derivation k E E) (hX : IsLogDerivation S X) :
    ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll ∧
      ∃ sc : Finset E, (∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, h ∈ sc) ∧ ∀ h ∈ sc, h ∈ S.strictHenselization := by
  classical
  obtain ⟨fpc, aij, Bco, eli, elll, hE⟩ :=
    (gradedFrameDerivationsExist S hSG).2.2.1 X ⟨1, S.strictHenselization.one_mem, X, hX, (one_smul _ _).symm⟩
  refine ⟨fpc, aij, Bco, eli, elll, hE, Finset.univ.image (fun p => S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p))) ∪
      Finset.univ.image (fun x : S.CoordIndex × Fin S.dim => fpc x.1 x.2) ∪
      Finset.univ.image (fun i => S.residueEvalInv (Statement.derivParamLogResidue S X i)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => aij x.1 x.2) ∪
      Finset.univ.image (fun l => S.residueEvalInv (Statement.derivParamResidue S X l)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => Bco x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => eli x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim × Fin S.dim => elll x.1 x.2.1 x.2.2), ?_, ?_⟩
  · intro h hh
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases hh with ⟨p, rfl⟩ | ⟨p, i, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, l', rfl⟩ |
      ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩
    · left; left; left; left; left; left; left; exact ⟨p, rfl⟩
    · left; left; left; left; left; left; right; exact ⟨p, i, rfl⟩
    · left; left; left; left; left; right; exact ⟨i, rfl⟩
    · left; left; left; left; right; exact ⟨i, j, rfl⟩
    · left; left; left; right; exact ⟨l, rfl⟩
    · left; left; right; exact ⟨l, l', rfl⟩
    · left; right; exact ⟨l, i, rfl⟩
    · right; exact ⟨l, l', l'', rfl⟩
  · intro h hh
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hh
    rcases hh with ((((((⟨p, rfl⟩ | ⟨p, i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨l, rfl⟩) | ⟨l, l', rfl⟩) |
      ⟨l, i, rfl⟩) | ⟨l, l', l'', rfl⟩
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.1 p i
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.2.1 i j
    · exact up_mem_Osh_of_isStandardRings _
    · exact liftFieldAlgClosure_subset_Osh_of_isStandardRings (hE.2.2.2.2.2.2.2 l l')
    · exact hE.2.2.2.2.2.1 l i
    · exact hE.2.2.2.2.2.2.1 l l' l''

theorem exists_ruleList_given (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E)
    (hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s) (hPos : ∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ)
    (hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) (hg : ∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos)
    (sc : Finset E) (hsc : ∀ h ∈ sc, h ∈ S.strictHenselization) :
    ∃ L : TowerChartList S, L.IsValid ∧ L.monomials = Mon ∧ L.positiveValues = Pos ∧ L.divisors = Div ∧ ∀ h ∈ sc, h ∈ L.scaledList := by
  classical
  have hS := hSG.toIsStandardRings
  obtain ⟨genA, hgenA⟩ := hS.affineRing_fg
  have hgenA' : (genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing :=
    ⟨fun x hx => hgenA ▸ Algebra.subset_adjoin hx, hgenA⟩
  choose na nb hna hnb hnab using hS.residueCoordLift_fraction
  let nd : Finset E := Finset.univ.image (fun p => (na p : E)) ∪ Finset.univ.image (fun p => (nb p : E))
  have hnd : (∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b := by
    refine ⟨fun s hs => ?_, fun p => ⟨na p, ?_, nb p, ?_, hnab p⟩⟩
    · simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨na p, rfl, hna p⟩
      · exact ⟨nb p, rfl, hnb p⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  choose sI hsI using exists_memRingOutsidePrime_mul_param_isIntegral hS
  obtain ⟨g0, hg0, hgpos, hgP⟩ := hg
  have hg1 : g0 ∈ Mon ∧ MemRingOutsidePrime S g0 ∧ 0 < realValuation S g0 ∧ realValuation S g0 ∈ Pos := ⟨hg0, hMon g0 hg0, hgpos, hgP⟩
  let scaled : Finset E := Div.biUnion (fun dd => Finset.univ.image (cofactors S dd)) ∪ sc
  have hdco : ∀ dd ∈ Div, dd = ∑ i, S.regularParams i * cofactors S dd i ∧ ∀ i, cofactors S dd i ∈ S.kummerNormalization ∧ cofactors S dd i ∈ scaled := by
    intro dd hdd
    obtain ⟨a, rfl, ha⟩ := hDiv dd hdd
    obtain ⟨h1, h2⟩ := cofactors_spec S hS a ha
    refine ⟨h1, fun i => ⟨h2 i, ?_⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hdd, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hscaled : ∀ h ∈ scaled, h ∈ S.strictHenselization := by
    intro h hh
    rcases Finset.mem_union.1 hh with hh | hh
    · obtain ⟨dd, hdd, hh⟩ := Finset.mem_biUnion.1 hh
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hh
      exact hS.kummerNormalization_le ((hdco dd hdd).2 i).1
    · exact hsc h hh
  obtain ⟨C, M0, S0, Mx, -, hOK, -⟩ :=
    exists_scaledList_of_finsets S hSG Mon Pos Div genA nd sI g0 (cofactors S) scaled hMon hPos hDiv hgenA' hnd hsI hg1 hdco
      hscaled ∅ (fun h hh => absurd hh (Finset.notMem_empty h)) 0
  exact ⟨⟨Mon, Pos, Div, genA, nd, sI, g0, cofactors S, scaled, C, M0, S0, chosenLeadingCoeff S, Mx⟩, hOK, rfl, rfl, rfl,
    fun h hh => Finset.mem_union_right _ hh⟩

theorem sameBaseData_refl (S : StrictHenselianSetting k Ω E) : SameBaseData S S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
    fun i i' h _ => by rw [show i' = i from Fin.ext h.symm]⟩

theorem slicingChartUniform_of_complementCoeff_ne_zero (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (X : Derivation k E E) (hX : IsLogDerivation S X)
    (hA : ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0)
    (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E)
    (hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s) (hPos : ∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ)
    (hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) (hg : ∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) :
    ∃ L : TowerChartList S, L.IsValid ∧ L.monomials = Mon ∧ L.positiveValues = Pos ∧ L.divisors = Div ∧
      ∀ Dn : S.extendedTower.Index → Ω → Ω,
        (∀ (p : S.extendedTower.Index) (a : Ω),
          Dn p a ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩
            (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ∧
          Dn p a ≠ 0 ∧ (IsAlgebraic (S.lowerTowerField p.1.val) a →
            IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
              {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) (Dn p a * a))) →
      ∃ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq ∧
      ∃ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) ∧
        MeetsTowerChartRules S { L with towerDenominator := Dn } Cq c M ∧
      ∃ γ : ℝ, γ ∈ c.lattice ∧ MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) (S.liftedMonomial γ) X ∧
      ∃ u1 : E, IsSliceCoordinate S c M u1 ∧ IsUnitInSubalgebra (S.chartScaledHenselization c M) (S.liftedMonomial (-γ) * X u1) := by
  obtain ⟨fpc, aij, Bco, eli, elll, hE, sc, hsc1, hsc2⟩ := ruleList_finite S hSG X hX
  obtain ⟨L, hL, hLM, hLP, hLD, hLsc⟩ := exists_ruleList_given S hSG Mon Pos Div hMon hPos hDiv hg sc hsc2
  refine ⟨L, hL, hLM, hLP, hLD, fun Dn hDn => ?_⟩
  have hL' : ({ L with towerDenominator := Dn } : TowerChartList S).IsValid := { hL with towerDenominator_spec := hDn }
  obtain ⟨c, M, hMΓ, hR, -, γ, hγ, hlam, l, hl, hu⟩ :=
    exists_chart_unit_of_derivParam_tail_ne_zero hSG { L with towerDenominator := Dn } hL' (frameNegValuationSum S) (isCentreBoundAdmissible_frameNegValuationSum hSG.toIsStandardRings)
      X hX fpc aij Bco eli elll hE (fun h hh => hLsc h (hsc1 h hh)) hA
  exact ⟨_, isCentreBoundAdmissible_frameNegValuationSum hSG.toIsStandardRings, c, M, hMΓ, hR, γ, hγ, hlam, S.scaledParam M l, Or.inl ⟨l, hl, rfl⟩, hu⟩

theorem slicingChartUniform_of_complementCoeffs_vanish (hb : ExistsUniformUnitChartOfTangent (k := k) (Ω := Ω) (E := E)) :
    UnboundedDerivationHasUnitCoordinateUniform (k := k) (Ω := Ω) (E := E) := by
  intro S hSG a X hX hXh hnc Mon Pos Div hMon hPos hDiv hsI hg
  by_cases hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0
  · exact hb S hSG a X hX hXh hnc hT Mon Pos Div hMon hPos hDiv hsI hg
  · push Not at hT
    exact ⟨S, hSG, sameBaseData_refl S, slicingChartUniform_of_complementCoeff_ne_zero S hSG X hX hT Mon Pos Div hMon hPos hDiv hg⟩

end Foliation.AllRanks.Local.LieAlgebroid
