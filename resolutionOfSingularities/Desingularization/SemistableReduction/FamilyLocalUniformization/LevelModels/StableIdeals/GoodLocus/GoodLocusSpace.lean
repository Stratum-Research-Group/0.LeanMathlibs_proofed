import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.LevelFormIdeal
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem isUnitIn_algebraMap_of_valuation_lt_one {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {a b : g.Eb} (ha : g.vE a < 1) (hb0 : b ≠ 0)
    (hb : g.vE b ≤ 1) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K a)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K b) := by
  have hb' : 0 < g.vE b := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).2 hb0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hb' ha
  have hc : g.vE (a ^ k / b) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hk.le zero_le
  have ha0 : a ≠ 0 := fun h => hU.2.1 (by rw [h, map_zero])
  refine ⟨R.algebraMap_mem (⟨b, hb⟩ : g.vE.integer), (map_ne_zero _).2 hb0, ?_⟩
  have he : (algebraMap g.Eb K b)⁻¹ = algebraMap g.Eb K (a ^ k / b) * (algebraMap g.Eb K a)⁻¹ ^ k := by
    rw [← map_inv₀, ← map_inv₀, ← map_pow, ← map_mul]
    congr 1
    rw [inv_pow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero k ha0), one_mul]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨a ^ k / b, hc⟩ : g.vE.integer)) (R.pow_mem hU.2.2 _)

theorem mem_goodLocusOfFrame_of_not_isVertical (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety) (hv : ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A := by
  have hne : A.F.ϖ ≠ 0 := by
    intro h0
    have := A.F.nrm
    rw [h0, map_zero] at this
    simp at this
    exact (Real.exp_pos _).ne this
  have hlt : g.vE A.F.ϖ < 1 := by
    have h2 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero, ← A.F.nrm] at h2
    exact_mod_cast h2
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb A.K g.π) := by
    by_contra h
    exact hv ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, h⟩
  have hU' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_algebraMap_of_valuation_lt_one g.π_lt hne hlt.le hU
  refine ⟨hR, A.F.reg R hR ?_⟩
  rw [A.F.const R hR]
  exact Submodule.mem_span_singleton.2 ⟨⟨_, hU'.2.2⟩, inv_mul_cancel₀ hU'.2.1⟩

theorem normalizedBlowup_eq_self_of_one_mem (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] {K : Type u} [Field K] [Algebra kk K] {W : Desingularization.LogRegularModels.Model kk K} {J : Desingularization.LogRegularModels.IdealSheaf kk K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (h1 : ∀ S ∈ W, (1 : K) ∈ J S) : Desingularization.LogRegularModels.normalizedBlowup W J = W := by
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W J) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hW hJ).1
  refine Set.Subset.antisymm (fun S hS => ?_) (fun S hS => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_normalizedBlowup_of_one_mem kk hW hJ hS (h1 S hS))
  have hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) hNv hS
  obtain ⟨S₀, hS₀, -, -, -, -, -, -, hd⟩ := id hS
  have he : S = S₀ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).dom_eq hNv hS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_normalizedBlowup_of_one_mem kk hW hJ hS₀ (h1 S₀ hS₀)) hl ⟨le_rfl, subset_rfl⟩ hd
  rw [he]
  exact hS₀

theorem normalizedBlowup_model_eq_of_isIdealForm_one [Desingularization.PerfectBaseField kk] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety} {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰)
    (hdn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp (fun R => (R : Set A.K)) 𝔰) : Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 = sp.𝒳 := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_eq_self_of_one_mem kk sp.var h𝔰 fun S hS => ?_
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨R, hR, -, rfl⟩ := sp.vert S hS hv
    rw [(hdn.1 R hR).2]
    show L.incl 1 ∈ R
    rw [map_one]
    exact R.one_mem
  · refine hdn.2 S hS ?_
    by_contra hn
    exact hv ⟨sp.pin S hS, hn⟩

def goodLocusSpace {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) : Desingularization.LogRegularModels.Model kk L.formField :=
  {S ∈ sp.𝒳 | IsUnitIn S L.formUniformizer ∨ ∃ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, S = L.comapSubalgebra R}

theorem exists_isAffineChart_goodLocusSpace_of_isChartDefinedOver {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (A₁ : Subalgebra g.vE.integer A.K) (h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A₁)
    (h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₁ ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) (h3 : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A₁) :
    ∃ A' : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A' ∧ Desingularization.LogRegularModels.spec A' ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp ∧
      ∀ x : L.formField, x ∈ L.comapSubalgebra A₁ ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u := by
  obtain ⟨A', hA', hsub, hiff⟩ := sp.chart A₁ h1 (fun R hR => (h2 hR).1) h3
  refine ⟨A', hA', fun S hS => ⟨hsub hS, ?_⟩, hiff⟩
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨h4, -, -, -, h5, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.baseChangeLocalization_mem_spec_and_isVertical sp h3 hiff hS (hsub hS) hv
    exact Or.inr ⟨L.baseChangeLocalization S, h2 h4, h5.symm⟩
  · left
    by_contra hn
    exact hv ⟨sp.pin S (hsub hS), hn⟩

theorem isOpenSubspace_goodLocusSpace [Desingularization.PerfectBaseField kk] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 L.uniformizerIdeal)
    (hlev : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)) : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp) sp.𝒳 := by
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  refine ⟨fun S hS => hS.1, ?_⟩
  rintro S ⟨hS, hu | ⟨R, hR, rfl⟩⟩
  · have hop := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).unit_open (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar sp.var) hπ).1
    have hmem : S ∈ {R ∈ sp.𝒳 | (1 : L.formField) ∈ L.uniformizerIdeal R} :=
      ⟨hS, Submodule.mem_span_singleton.2 ⟨⟨_, hu.2.2⟩, inv_mul_cancel₀ hu.2.1⟩⟩
    obtain ⟨A', hA', hSA', hsub⟩ := hop.2 S hmem
    exact ⟨A', hA', hSA', fun T hT => ⟨(hsub hT).1, Or.inl (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_formUniformizer_of_one_mem_uniformizerIdeal L (sp.pin T (hsub hT).1) (hsub hT).2)⟩⟩
  · obtain ⟨s, -, hch, hU⟩ := hlev
    have hR' := hR
    rw [hU] at hR'
    obtain ⟨A₁, hA₁, hRA₁⟩ := Set.mem_iUnion₂.1 hR'
    have hsubG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₁ ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A := by
      rw [hU]
      exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA₁
    obtain ⟨A', hA', hsub, hiff⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isAffineChart_goodLocusSpace_of_isChartDefinedOver sp A₁ (hch A₁ hA₁).1 hsubG (hch A₁ hA₁).2
    refine ⟨A', hA', hVar.chart_mem sp.var (fun T hT => (hsub hT).1) hS ?_, hsub⟩
    intro a ha
    have h1 : a ∈ L.comapSubalgebra A₁ := (hiff a).2 ⟨a, ha, 1, A'.one_mem, ⟨1, one_mem _, by simp, by simp⟩,
      ⟨1, one_mem _, by simp, by simp⟩, by simp⟩
    obtain ⟨q, -, rfl⟩ := hRA₁
    exact Algebra.subset_adjoin (Or.inl h1)

noncomputable def goodLocusSpread [Desingularization.PerfectBaseField kk] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 L.uniformizerIdeal)
    (hlev : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)) : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) where
  𝒳 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp
  var := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).openVar _ _ _ sp.var (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOpenSubspace_goodLocusSpace sp hπ hlev)
    ⟨⊤, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).top sp.var, Or.inl ⟨trivial, L.formUniformizer_ne_zero_of_form, trivial⟩⟩
  pin := fun S hS => sp.pin S hS.1
  sub := fun R hR => ⟨sp.sub R hR.1, Or.inr ⟨R, hR, rfl⟩⟩
  lev := fun R hR => sp.lev R hR.1
  cov := hlev
  vert := by
    rintro S ⟨-, hu | ⟨R, hR, rfl⟩⟩ hv
    · exact absurd hu hv.2
    · refine ⟨R, hR, ?_, rfl⟩
      by_contra hn
      exact hv.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hn)
  loc := by
    rintro S ⟨hS, hu | ⟨R, hR, rfl⟩⟩ hO
    · obtain ⟨R, hR, rfl⟩ := sp.loc S hS hO
      refine ⟨R, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_goodLocusOfFrame_of_not_isVertical A hR fun hv => ?_, rfl⟩
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hv).2 hu
    · exact ⟨R, hR, rfl⟩
  chart := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isAffineChart_goodLocusSpace_of_isChartDefinedOver sp

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
