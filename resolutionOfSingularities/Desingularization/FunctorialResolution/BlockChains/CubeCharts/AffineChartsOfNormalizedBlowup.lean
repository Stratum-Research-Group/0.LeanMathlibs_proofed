import Desingularization.SemistableReduction.CubeCharts.AffineChartsOfNormalizedBlowup
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.PureTranscendentalSumSplit
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_isAffineChart_of_mem_normalizedBlowup (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) : ∃ B, Desingularization.LogRegularModels.IsAffineChart B ∧ A.F.G.IsInvariant B ∧ R ∈ Desingularization.LogRegularModels.spec B := by
  have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hL.model.isModel_blowup (hL.model.self A.F).1 hs
  obtain ⟨B, hB, hinv, hRB, -⟩ := (hL.model.var hmod).2.1 R hR
  exact ⟨B, hB, hinv, hRB⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_and_isLocalizationOf_cellChart (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) (hRS : RegularChartLogCoordCorrespondence k) (hGE : GaussExtensionProperties k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k)
    (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) (κ : Ac.K →ₐ[k] A₁.K) (γ : X.Γ) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = v (γ, b)) {s : Desingularization.LogRegularModels.IdealSheaf k A₁.K} {R : Subalgebra k A₁.K} (hs : A₁.IsStable s)
    (hR : IsCenterOnNormalizedBlowup A₁.F s η₁ R) (hP : IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdealAt X i₁ v γ)) R) {RX : Subalgebra k A₀.K} {px : A₀.K}
    (hRX : RX ∈ A₀.space) (hcX : η.HasCenter RX) (hπ : A₀.F.π RX = Desingularization.LogRegularModels.spanIn RX {px}) :
    (∀ f ∈ (X.C γ).R, κ f ∈ R) ∧
      (∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ Ac.F.G.IsInvariant A ∧ (X.C γ).R ∈ Desingularization.LogRegularModels.spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      Desingularization.LogRegularModels.radical (X.C γ).R {ic px} = Desingularization.LogRegularModels.radical (X.C γ).R {∏ i, (X.C γ).x i} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R := by
  classical
  obtain ⟨hrQ, hζg, hCn, hrad, -⟩ := X.cell γ
  obtain ⟨hζt, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isGaussExtension_mem_tube_and_isGaussPoint hGC hin hrQ hζg
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 :=
    fun a => lt_trans (Real.exp_pos _) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.cellRadius_mem_Ioo hin X a.1 a.2).1
  obtain ⟨hVk, hgk⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPureTranscendentalExtension_and_isGaussExtension_of_ne hGE hin.cube hcube γ κ hκ1 hκ2 (c := fun a => X.r a.1 a.2) hpos hζg hg
  have hrk : IsRestriction κ η₁ (X.ζ γ) := hgk.1
  have hμpos : ∀ b, 0 < (X.ζ γ).v (μ b) := fun b => by rw [hζg.2.2.1 b]; exact hpos (γ, b)
  have hRn : IsNormal R := (hL.base.pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPoint_of_mem hL (hL.normalizedBlowupChartDescription.var A₁.F.var hs.1.1).1 hR.1)).2.1
  have hkR : ∀ f ∈ (X.C γ).R, κ f ∈ R :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_of_isPrincipalAt_pullback_homogeneousIdeal hL hQ hin.cube hcube κ (fun b => v (γ, b)) hκ1 hκ2 (fun b => ⟨(γ, b), rfl⟩) hζg.1 hg.1 hrk
      hin.mem.1 hζt hμpos hR hRn X.st.1 hCn X.S X.J X.n X.hom hP
  obtain ⟨Rc, hRc, hdRc⟩ := exists_dominated_of_mem_normalizedBlowup hCn.1
  have hcRc : (X.ζ γ).HasCenter Rc := hasCenter_of_dominates hCn.2 hdRc
  obtain ⟨R₃, hR₃, hd₃, -, hc₃, -, hgc⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_lies_over_of_isCube hL hQ hin.cube hζg.1 hRc hcRc
  have e3 : R₃ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₃ hRX hc₃ hcX
  rw [e3] at hd₃ hgc
  have hpxRX : px ∈ RX := (hL.idls.at_pt (isOpenSubspace_self A₀.F.var) A₀.F.idl hRX).1
    (by rw [hπ]; exact Submodule.subset_span rfl)
  have hicRX : ∀ x ∈ RX, ic x ∈ (X.C γ).R := fun x hx => hdRc.1 (hd₃.1 ⟨x, hx, rfl⟩)
  have hμ : ∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R := by
    intro b
    obtain ⟨h1, -, h3, -⟩ := hgc px hπ b
    exact ⟨hdRc.1 h1, hdRc.1 (by simpa using h3)⟩
  have hπC : Ac.uniformizerIdeal (X.C γ).R = Desingularization.LogRegularModels.spanIn (X.C γ).R {ic px} :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.uniformizerIdeal_eq_spanIn_image_of_isCube hL hQ hin.cube hζg.1 hRX hcX hπ hRc hcRc (hL.valuation_point.cen_loc hCn.2) hdRc
  have hradC : Desingularization.LogRegularModels.radical (X.C γ).R {ic px} = Desingularization.LogRegularModels.radical (X.C γ).R {∏ i, (X.C γ).x i} := by
    rw [← radical_spanIn, ← hπC]; exact hrad
  refine ⟨hkR, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_isAffineChart_of_mem_normalizedBlowup hL Ac X.st.1 hCn.1, hicRX px hpxRX, hμ, hradC, ?_⟩
  set ι' := {x : X.Γ × ι // ¬ x.1 = γ}
  let eqv := Fintype.equivFin ι'
  let v' : Fin (Fintype.card ι') → A₁.K := fun i => v (eqv.symm i).1
  have hV' : IsPureTranscendentalExtension κ v' := isPureTranscendentalExtension_comp_equiv κ (fun a : ι' => v a.1) eqv.symm hVk
  have hV1 : IsPureTranscendentalExtension i₁ v := ⟨hcube.indep, hcube.gen⟩
  have hunit := (hGE.top hV1 hg hpos).2
  have hv' : ∀ a, Desingularization.LogRegularModels.IsUnitIn η₁.R (v' a) ∧ η₁.v (v' a) < 1 := by
    intro a
    refine ⟨hunit _, ?_⟩
    show η₁.v (v (eqv.symm a).1) < 1
    rw [hg.2.2.1]; exact (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.cellRadius_mem_Ioo hin X _ _).2
  obtain ⟨C', -, -, -, hloc', -⟩ := hRS.adj (X.C γ) κ v' hV' hrk hv'
  set G : Set A₁.K := κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v with hG
  have hE'E : Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v') ≤ Algebra.adjoin k G := by
    apply Algebra.adjoin_mono
    rintro x (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨_, rfl⟩
  have hvE : ∀ a, v a ∈ Algebra.adjoin k G := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  obtain ⟨R₁, RX', px', hR₁, hdR, hc₁', hRX', hcX', hhom', hne', hπ', hπR', hRXR₁', hw, hlocR'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_chart_data_of_isModelCenter hL hQ hcube hg.1 hin.mem.1 hR
  have hvR : ∀ a, v a ∈ R := fun a => hdR.1 (hw a).1
  have hER : Algebra.adjoin k G ≤ R := by
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hkR f hf
    · exact hvR a
  have hED : Algebra.adjoin k G ≤ C'.R := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨a, rfl⟩)
    · exact hloc'.1 (Algebra.subset_adjoin (Or.inl hx))
    · by_cases ha : a.1 = γ
      · obtain ⟨g, b⟩ := a
        simp only at ha
        subst ha
        rw [← hκ2 b]
        exact hloc'.1 (Algebra.subset_adjoin (Or.inl ⟨μ b, (hμ b).1, rfl⟩))
      · have : v a = v' (eqv ⟨a, ha⟩) := by simp [v']
        rw [this]
        exact hloc'.1 (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
  have hD : IsNormal C'.R := (hL.base.pt C'.pt).2.1
  have hDloc : ∀ x ∈ C'.R, ∃ a ∈ Algebra.adjoin k G, ∃ b ∈ Algebra.adjoin k G, Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc'.2 x hx
    refine ⟨a, hE'E ha, b, hE'E hb, isUnitIn_of_toFun_eq_one hR.2 (hER (hE'E hb)) (toFun_eq_one_of_isUnitIn C'.cen hbu), rfl⟩
  have hRXE : ∀ x ∈ RX, i₁ x ∈ Algebra.adjoin k G := fun x hx =>
    Algebra.subset_adjoin (Or.inl ⟨ic x, hicRX x hx, hκ1 x⟩)
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_finite_isLocalizationOf_adjoin_union hL hQ hcube hg.1 hRX hcX hπ hs.1 hR G C'.R hvE hRXE hER hED hD hDloc
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
