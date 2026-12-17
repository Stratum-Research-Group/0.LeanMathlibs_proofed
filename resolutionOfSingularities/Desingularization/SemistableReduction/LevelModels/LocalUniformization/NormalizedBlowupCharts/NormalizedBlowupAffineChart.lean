import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussExtensionComplement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf vk Ac.K} {J₀ : IdealSheaf vk A₀.K} {Q : Set (ι → ℝ)}

theorem exists_isAffineChart_of_mem_normalizedBlowup (hL : AlgebraicLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ normalizedBlowup A.variety s) : ∃ B, GlobalPrincipalization.IsAffineChart B ∧ A.F.G.IsHomogeneousSubalgebra B ∧ R ∈ spec B := by
  have hmod : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := hL.model.isModel_normalizedBlowup (hL.model.self A.F).1 hs
  obtain ⟨B, hB, hinv, hRB, -⟩ := (hL.model.var hmod).2.1 R hR
  exact ⟨B, hB, hinv, hRB⟩

theorem cellRing_map_mem_and_isLocalizationOf (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) (hRS : SemistableChartLogCoordinates vk) (hGE : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk)
    (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame vk} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) (κ : Ac.K →ₐ[k] A₁.K) (γ : X.Γ) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = v (γ, b)) {s : IdealSheaf vk A₁.K} {R : Subalgebra vk.integer A₁.K} (hs : A₁.IsStableIdeal s)
    (hR : IsCenterOnModel A₁.F s η₁ R) (hP : IsPrincipalAt (pullback A₁.variety (homogenizedIdeal X i₁ v γ)) R) {RX : Subalgebra vk.integer A₀.K} {px : A₀.K}
    (hRX : RX ∈ A₀.variety) (hcX : η.HasCenter RX) (hπ : A₀.F.π RX = span RX {px}) :
    (∀ f ∈ (X.C γ).R, κ f ∈ R) ∧
      (∃ A, GlobalPrincipalization.IsAffineChart A ∧ Ac.F.G.IsHomogeneousSubalgebra A ∧ (X.C γ).R ∈ spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      radical (X.C γ).R {ic px} = radical (X.C γ).R {algebraMap k Ac.K (X.C γ).ϖ * ∏ j, (X.C γ).x' j} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R := by
  classical
  obtain ⟨hrQ, hζg, hCn, hrad, -⟩ := X.cell γ
  obtain ⟨hζt, -⟩ := gaussExtension_mem_tube_and_isGaussPoint hGC hin hrQ hζg
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 :=
    fun a => lt_trans (Real.exp_pos _) (exp_neg_one_lt_radius_lt_one hin X a.1 a.2).1
  obtain ⟨hVk, hgk⟩ := isPurelyTranscendentalBy_and_isGaussExtension_compl hGE hin.cube hcube γ κ hκ1 hκ2 (c := fun a => X.r a.1 a.2) hpos hζg hg
  have hrk : IsRestriction κ η₁ (X.ζ γ) := hgk.1
  have hμpos : ∀ b, 0 < (X.ζ γ).v (μ b) := fun b => by rw [hζg.2.2.1 b]; exact hpos (γ, b)
  have hRn : IsNormal R := (hL.base.pt (isPoint_of_mem hL (hL.normalizedBlowup_properties.var A₁.F.var hs.1.1).1 hR.1)).2.1
  have hkR : ∀ f ∈ (X.C γ).R, κ f ∈ R :=
    map_mem_of_isCenterOnModel_of_isPrincipalAt hL hQ hin.cube hcube κ (fun b => v (γ, b)) hκ1 hκ2 (fun b => ⟨(γ, b), rfl⟩) hζg.1 hg.1 hrk
      hin.mem.1 hζt hμpos hR hRn X.st.1 hCn X.S X.J X.n X.hom hP
  obtain ⟨Rc, hRc, hdRc⟩ := exists_dominated_of_mem_normalizedBlowup hCn.1
  have hcRc : (X.ζ γ).HasCenter Rc := hasCenter_of_dominates hCn.2 hdRc
  obtain ⟨R₃, hR₃, hd₃, -, hc₃, -, hgc⟩ := exists_center_under_cube_point hL hQ hin.cube hζg.1 hRc hcRc
  have e3 : R₃ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₃ hRX hc₃ hcX
  rw [e3] at hd₃ hgc
  have hpxRX : px ∈ RX := (hL.idls.at_pt (isOpenSubspace_self A₀.F.var) A₀.F.idl hRX).1
    (by rw [hπ]; exact Submodule.subset_span rfl)
  have hicRX : ∀ x ∈ RX, ic x ∈ (X.C γ).R := fun x hx => hdRc.1 (hd₃.1 ⟨x, hx, rfl⟩)
  have hμ : ∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R := by
    intro b
    obtain ⟨h1, -, h3, -⟩ := hgc px hπ b
    exact ⟨hdRc.1 h1, hdRc.1 (by simpa using h3)⟩
  have hπC : Ac.boundaryIdeal (X.C γ).R = span (X.C γ).R {ic px} :=
    boundaryIdeal_eq_span_singleton_of_dominates_cube hL hQ hin.cube hζg.1 hRX hcX hπ hRc hcRc (hL.valuation_point.cen_loc hCn.2) hdRc
  have hradC : radical (X.C γ).R {ic px} = radical (X.C γ).R {algebraMap k Ac.K (X.C γ).ϖ * ∏ j, (X.C γ).x' j} := by
    rw [← radical_span, ← hπC]; exact hrad.2
  refine ⟨hkR, exists_isAffineChart_of_mem_normalizedBlowup hL Ac X.st.1 hCn.1, hicRX px hpxRX, hμ, hradC, ?_⟩
  set ι' := {x : X.Γ × ι // ¬ x.1 = γ}
  let eqv := Fintype.equivFin ι'
  let v' : Fin (Fintype.card ι') → A₁.K := fun i => v (eqv.symm i).1
  have hV' : IsPurelyTranscendentalBy κ v' := isPurelyTranscendentalBy_comp_equiv κ (fun a : ι' => v a.1) eqv.symm hVk
  have hV1 : IsPurelyTranscendentalBy i₁ v := ⟨hcube.indep, hcube.gen⟩
  have hunit := (hGE.top hV1 hg hpos).2
  have hv' : ∀ a, IsUnitIn η₁.R (v' a) ∧ η₁.v (v' a) < 1 := by
    intro a
    refine ⟨hunit _, ?_⟩
    show η₁.v (v (eqv.symm a).1) < 1
    rw [hg.2.2.1]; exact (exp_neg_one_lt_radius_lt_one hin X _ _).2
  obtain ⟨C', -, -, -, -, hloc', -⟩ := hRS.adj (X.C γ) κ v' hV' hrk hv'
  set G : Set A₁.K := κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v with hG
  have hE'E : Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v') ≤ Algebra.adjoin vk.integer G := by
    apply Algebra.adjoin_mono
    rintro x (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨_, rfl⟩
  have hvE : ∀ a, v a ∈ Algebra.adjoin vk.integer G := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  obtain ⟨R₁, RX', px', hR₁, hdR, hc₁', hRX', hcX', hhom', hne', hπ', hπR', hRXR₁', hw, hlocR'⟩ := exists_local_structure_of_isCenterOnModel hL hQ hcube hg.1 hin.mem.1 hR
  have hvR : ∀ a, v a ∈ R := fun a => hdR.1 (hw a).1
  have hER : Algebra.adjoin vk.integer G ≤ R := by
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hkR f hf
    · exact hvR a
  have hED : Algebra.adjoin vk.integer G ≤ C'.R := by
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
  have hDloc : ∀ x ∈ C'.R, ∃ a ∈ Algebra.adjoin vk.integer G, ∃ b ∈ Algebra.adjoin vk.integer G, IsUnitIn R b ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc'.2 x hx
    refine ⟨a, hE'E ha, b, hE'E hb, isUnitIn_of_toFun_eq_one hR.2 (hER (hE'E hb)) (toFun_eq_one_of_isUnitIn C'.cen hbu), rfl⟩
  have hRXE : ∀ x ∈ RX, i₁ x ∈ Algebra.adjoin vk.integer G := fun x hx =>
    Algebra.subset_adjoin (Or.inl ⟨ic x, hicRX x hx, hκ1 x⟩)
  exact exists_isLocalizationOf_adjoin_of_isNormal hL hQ hcube hg.1 hRX hcX hπ hs.1 hR G C'.R hvE hRXE hER hED hD hDloc
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
