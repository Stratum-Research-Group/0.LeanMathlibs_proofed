import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFrame
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealPresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupUnitIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.TaylorNormBounds
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem boundaryIdeal_eq_uniformizerIdeal (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : ∀ R ∈ A.F.X, A.F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K R := by
  intro R hR
  rw [A.F.const R hR]
  unfold Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal
  have hv : g.vE A.F.ϖ = g.vE g.π := NNReal.coe_injective (A.F.nrm.trans g.nrm.symm)
  have hπ0 : g.vE g.π ≠ 0 := by
    intro h; have := g.nrm; rw [h] at this; simp at this; exact (Real.exp_pos (-1)).ne' this.symm
  have hπne : g.π ≠ 0 := g.π_ne
  have hϖne : A.F.ϖ ≠ 0 := by intro h; rw [h, map_zero] at hv; exact hπ0 hv.symm
  set u : g.Eb := A.F.ϖ / g.π with hu
  have hvu : g.vE u = 1 := by rw [hu, map_div₀, hv, div_self hπ0]
  have hvu' : g.vE u⁻¹ = 1 := by rw [map_inv₀, hvu, inv_one]
  have hu1 : (⟨u, hvu.le⟩ : g.vE.integer) • (algebraMap g.Eb A.K g.π) = algebraMap g.Eb A.K A.F.ϖ := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb A.K u * algebraMap g.Eb A.K g.π = _
    rw [← map_mul, hu, div_mul_cancel₀ _ hπne]
  have hu2 : (⟨u⁻¹, hvu'.le⟩ : g.vE.integer) • (algebraMap g.Eb A.K A.F.ϖ) = algebraMap g.Eb A.K g.π := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb A.K u⁻¹ * algebraMap g.Eb A.K A.F.ϖ = _
    rw [← map_mul, hu, inv_div, div_mul_cancel₀ _ hϖne]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, ← hu1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← hu2]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)

theorem forAllLargeForms_presentationIsOfLevel_torusPresentation (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L A.c.tor := by
  obtain ⟨K₀, hK₀, hτ⟩ := A.c.tor.lev
  obtain ⟨L₀, hL₀⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.functionFieldForm_exists_and_finiteSubfieldCorrespondence.{u}.2 kk g A.K).2 K₀ hK₀
  have h0 : Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L₀ A.c.tor := by
    refine ⟨fun y d => ?_, ⟨1, by rw [map_one, A.c.isTor.1]⟩⟩
    have hy : L₀.incl y ∈ K₀ := hL₀ ▸ ⟨y, rfl⟩
    have := hτ _ hy d
    rw [← hL₀] at this
    exact this
  exact ⟨L₀, fun L hL => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists.{u} kk g A.K L₀ A.c.tor h0).1 L hL⟩

theorem exists_isTorusPresentation_isLevelFormPresentation (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (hp : Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L A.c.tor) (G' : Desingularization.LogRegularModels.TorusGrading kk L.formField A.j)
    (hgr : ∀ (l : Fin A.j → ℤ) (x : L.formField), x ∈ G'.pc l ↔ L.incl x ∈ A.F.G.pc l) :
    ∃ t : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G' t ∧ Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L A.c.tor t := by
  obtain ⟨p', hd⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists.{u} kk g A.K L A.c.tor hp).2
  refine ⟨p', ?_, hd⟩
  obtain ⟨hT, hε, hN, hid⟩ := A.c.isTor
  obtain ⟨N, τ', id0, T', ε', fixT'⟩ := p'
  obtain ⟨h, hTT, hεε, hco⟩ := hd
  dsimp only at h hTT hεε hco ⊢
  subst h
  have hmap : ∀ y : L.formField, MvPowerSeries.map L.incl (τ' y) = A.c.tor.τ (L.incl y) := by
    intro y; ext d; rw [MvPowerSeries.coeff_map, hco y d]; simp
  have hinj : Function.Injective (MvPowerSeries.map (σ := Fin A.c.tor.N) L.incl) := by
    intro a b hab; ext d
    have := congrArg (MvPowerSeries.coeff d) hab
    simp only [MvPowerSeries.coeff_map] at this
    exact L.incl.injective this
  refine ⟨L.incl.injective (by rw [hTT, hT, map_one]), fun i => (hεε i).trans (hε _), hN, fun l f hf => hinj ?_⟩
  simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C, hmap]
  exact hid l (L.incl f) ((hgr l f).1 hf)

end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem mem_subalgebra_of_mem_span_self {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) {T : Set K} (hT : T ⊆ R) :
    ∀ x ∈ (Submodule.span R T : Set K), x ∈ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hy

theorem isStableIdeal_one (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hT : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE)
    (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hIc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : A.IsStableIdeal (fun R => (R : Set A.K)) := by
  refine Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.isStableIdeal_of_isStrictlyStable hI hIc hT A (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.UnitIdealBlowups.isCoherentIdealSheaf_oneIdeal _) ?_ (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A)
  intro R hR x hx
  rw [A.F.const R hR] at hx
  have hϖ : algebraMap g.Eb A.K A.F.ϖ ∈ R := by
    have hv : g.vE A.F.ϖ ≤ 1 := by
      have h1 : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) ≤ 1 := by rw [A.F.nrm]; exact Real.exp_le_one_iff.2 (by norm_num)
      exact_mod_cast h1
    exact R.algebraMap_mem (⟨A.F.ϖ, hv⟩ : g.vE.integer)
  have hxR : x ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_subalgebra_of_mem_span_self R (Set.singleton_subset_iff.2 hϖ) x hx
  exact ⟨hxR, 1, by rw [pow_one]; exact Submodule.subset_span hxR⟩

theorem isIdealForm_oneIdeal {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) :
    Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 (Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal : Desingularization.LogRegularModels.IdealSheaf kk L.formField) ∧ Desingularization.LogRegularModels.IsCosupportedIn sp.𝒳 Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal L.uniformizerIdeal ∧
      Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp (fun R => (R : Set K)) Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := by
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _, fun S hS x hx => ?_, fun R _ => ⟨?_, rfl⟩, fun S _ _ => S.one_mem⟩
  · have hxS : x ∈ S := by
      unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.uniformizerIdeal Desingularization.LogRegularModels.spanIn at hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [Subalgebra.smul_def]; exact S.mul_mem r.2 (sp.pin S hS)
    exact ⟨hxS, 1, by rw [pow_one]; exact Submodule.subset_span hxS⟩
  · unfold Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    ext x
    constructor
    · intro hx
      have h1 : (1 : K) ∈ L.incl '' L.comapSet (R : Set K) := ⟨1, by simp [Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.comapSet], map_one _⟩
      have := Submodule.smul_mem (Submodule.span R (L.incl '' L.comapSet (R : Set K))) (⟨x, hx⟩ : R) (Submodule.subset_span h1)
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
      exact this
    · intro hx
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_subalgebra_of_mem_span_self R ?_ x hx
      rintro _ ⟨y, hy, rfl⟩; exact hy

end

theorem existsLevelFrame_of_eventuallyFrameSpreadsOut (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk] [CharP kk p] (hEventuallyFrameSpreadsOut : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u})
    (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hT : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE)
    (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hIc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFrame g := by
  intro A hne
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStableIdeal_one hB hV hK hT hI hIc A, ?_⟩
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1 (hEventuallyFrameSpreadsOut kk g A.K A.j A.F (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.boundaryIdeal_eq_uniformizerIdeal A) hne) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_presentationIsOfLevel_torusPresentation A)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨sp, F', hH, hX, hπ, hgr⟩, hp⟩ := h L hL
  obtain ⟨t, ht, hd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isTorusPresentation_isLevelFormPresentation A L hp F'.G hgr
  obtain ⟨hi, hc, hdn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIdealForm_oneIdeal L sp
  refine ⟨⟨F', hπ, hgr, t, ht, hd, sp, Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal, ⟨hH, hi, hc, hdn, ?_⟩⟩⟩
  rw [← hX]
  exact (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm.normalizedBlowup_one F' (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowupIsVariety kk p 0 hE)).symm

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
