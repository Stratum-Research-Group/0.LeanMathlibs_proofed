import Foliation.Statement.CodimOneInputsSharpened
import Foliation.Curves.Local.ThickTowers.AdaptedChartWithData
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.Curves.Local.ThickTowers.SmallChartAndDefect
import Foliation.Curves.Local.BoundedCase.SnocCharts
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def _root_.Foliation.CodimOne.CurvesInputs.staticChartRules (T : BlockTower Ω) (S : Finset Ω) (es : Finset ℝ) (cs : Finset Ω) : RequirementRules T :=
  ⟨fun j _ => if j = T.numBlocks then S else ∅, fun j _ => if j = 0 then es else ∅, fun _ _ => ∅,
    fun j _ => if j = 0 then cs else ∅⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.staticChartRules_isAdmissible {F : MonomialFrame K} {T : BlockTower Ω} (S : Finset Ω) (es : Finset ℝ) (cs : Finset Ω)
    (hS : (↑S : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks)) (hes : ∀ e ∈ es, e ∈ divisibleValueGroup K)
    (hcs : (↑cs : Set Ω) ⊆ residueCoordAlgClosure F) : (CodimOne.CurvesInputs.staticChartRules T S es cs).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro j d
    simp only [CodimOne.CurvesInputs.staticChartRules]
    split_ifs with hj
    · subst hj; exact hS
    · simp
  · intro j d e he
    simp only [CodimOne.CurvesInputs.staticChartRules] at he
    split_ifs at he
    · exact hes e he
    · simp at he
  · intro j d e he; simp [CodimOne.CurvesInputs.staticChartRules] at he
  · intro j d
    simp only [CodimOne.CurvesInputs.staticChartRules]
    split_ifs
    · exact hcs
    · simp

theorem _root_.Foliation.CodimOne.CurvesInputs.subset_of_staticChartRules_meets {F : MonomialFrame K} {T : BlockTower Ω} {S : Finset Ω} {es : Finset ℝ} {cs : Finset Ω}
    {c : TowerChart F T} (h : (CodimOne.CurvesInputs.staticChartRules T S es cs).Meets c) :
    (↑S : Set Ω) ⊆ c.stageRing T.numBlocks ∧ (∀ e ∈ es, e ∈ c.lattice) ∧ (↑cs : Set Ω) ⊆ c.residueField := by
  refine ⟨?_, ?_, ?_⟩
  · have := (h T.numBlocks le_rfl).1
    simpa [CodimOne.CurvesInputs.staticChartRules] using this
  · intro e he
    have := (h 0 (Nat.zero_le _)).2.1 e
    simp only [CodimOne.CurvesInputs.staticChartRules, if_true] at this
    exact this he
  · have := (h 0 (Nat.zero_le _)).2.2.2
    simpa [CodimOne.CurvesInputs.staticChartRules] using this

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_eta_le_of_rho_le {F : MonomialFrame K} {T : BlockTower Ω} (c0 c : TowerChart F T) (h : ∀ p, c0.radius p ≤ c.radius p) :
    c.totalGap ≤ c0.totalGap := by
  unfold TowerChart.totalGap
  refine Finset.sum_le_sum fun p _ => ?_
  exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (h p))

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_adaptedChart_eta_lt (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.StrongGoodChartExistsSmallEta K F := by
  intro hStd D A hAd Dsh hDsh e₀ he₀ η₁ hη₁ Q hQ hind
  classical
  have hC := chartFacts_of_std K F hStd
  have hT : A.tower.IsBlockTower F := A.isMaxThick.1
  have hTh : A.tower.IsThick F := A.isMaxThick.2.1
  obtain ⟨R1, hR1, η₀, hη, -, hlt, -⟩ := exists_chart_eta_lt hStd hC.exists_chart_meeting_requirements A.tower hT hTh hη₁
  obtain ⟨Sk, hSk⟩ := hR1.isBaseChart.residueField_fg
  set S : Finset Ω := Finset.univ.image R1.normalizedCoord with hSdef
  set es : Finset ℝ := Finset.univ.image R1.exponent with hesdef
  set cs : Finset Ω := Sk ∪ Finset.univ.image F.residueCoord with hcsdef
  have hS : (↑S : Set Ω) ⊆ normLeOneIn (A.tower.stageField F A.tower.numBlocks) := by
    intro x hx
    simp only [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ((hC.truncations_regularLocal A.tower hT R1 hR1).2 A.tower.numBlocks le_rfl).1 (R1.u_mem_R p p.1.2)
  have hes : ∀ e ∈ es, e ∈ divisibleValueGroup K := by
    intro e he
    simp only [hesdef, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    exact hR1.isBaseChart.exponent_mem i
  have hcs : (↑cs : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro x hx
    apply hR1.isBaseChart.residueField_le
    show x ∈ R1.residueField
    rw [hSk]
    simp only [hcsdef, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, Finset.mem_coe] at hx
    rcases hx with hx | ⟨j, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  let Q' : ℝ → RequirementRules A.tower := fun γ => (Q γ).union (CodimOne.CurvesInputs.staticChartRules A.tower S es cs)
  have hQ' : ∀ γ, (Q' γ).IsAdmissible F := fun γ =>
    RequirementRules.union_isAdmissible (hQ γ) (CodimOne.CurvesInputs.staticChartRules_isAdmissible S es cs hS hes hcs)
  have hind' : ∀ γ γ' j, 1 ≤ j → (Q' γ).required j = (Q' γ').required j ∧ (Q' γ).latticeExponents j = (Q' γ').latticeExponents j ∧
      (Q' γ).maxIdealExponents j = (Q' γ').maxIdealExponents j ∧ (Q' γ).residueConstants j = (Q' γ').residueConstants j := by
    intro γ γ' j hj
    obtain ⟨h1, h2, h3, h4⟩ := hind γ γ' j hj
    simp only [Q', RequirementRules.union, h1, h2, h3, h4, and_self]
  obtain ⟨R, γ, hbody⟩ := (Statement.thickTowerConclusion_iff_exists_chartSplitting A Dsh e₀ Q').1
    (adaptedChartWithData_exists K F hStd D A hAd Dsh hDsh e₀ he₀ Q' hQ' hind')
  obtain ⟨⟨hR, hγΓ, hγL, hγ1, hγ2, hmeet, hrest⟩, hplus⟩ := hbody
  obtain ⟨hSR, hesR, hcsR⟩ := CodimOne.CurvesInputs.subset_of_staticChartRules_meets (RequirementRules.meets_union_right hmeet)
  have hu : ∀ p, R1.normalizedCoord p ∈ R.stageRing A.tower.numBlocks := fun p => hSR (by simp [hSdef])
  have hLat : R1.lattice ≤ R.lattice := by
    show AddSubgroup.closure (Set.range R1.exponent) ≤ R.lattice
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hesR _ (by simp [hesdef])
  have hkap : R1.residueField ≤ R.residueField := by
    rw [hSk, IntermediateField.adjoin_le_iff]
    rintro x (⟨j, rfl⟩ | hx)
    · exact hcsR (by simp [hcsdef])
    · exact hcsR (by simp [hcsdef, hx])
  have hρ := (hC.lattice_change_of_chart A.tower hT hTh R1 R hR1 hR hu hLat hkap).1
  refine ⟨R, γ, ?_, ?_⟩
  · unfold Statement.StrongGoodChartFor IsGoodRescaling
    exact ⟨⟨hR, hγΓ, hγL, hγ1, hγ2, RequirementRules.meets_union_left hmeet, hrest⟩, hplus⟩
  · refine lt_of_le_of_lt (CodimOne.CurvesInputs.chart_eta_le_of_rho_le R1 R hρ) ?_
    rw [hη]
    exact EReal.coe_lt_coe_iff.2 hlt

end Foliation.Curves.Local.ThickTowers
