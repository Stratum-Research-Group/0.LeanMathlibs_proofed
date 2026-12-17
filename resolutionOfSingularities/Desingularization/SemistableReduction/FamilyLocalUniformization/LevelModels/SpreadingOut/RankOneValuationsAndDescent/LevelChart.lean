import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AlgebraicOnLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AffineChartGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirectedCriterion
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLevelChart
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ChartAlgebraRadius
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem EtaleChartLift.forAllLargeForms_exists_isGoodLevelChart (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (hne : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K)) (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (hm : m ∈ A.c.M) (i : m.ι) :
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L,
      ∃ B, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsGoodLevelChart L D.F.X (m.A i) (m.p i) B ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i), L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B := by
  classical
  obtain ⟨hch, hsubX, hAlg, -⟩ := m.chart i
  obtain ⟨s₀, hs₀⟩ := hch.1
  obtain ⟨c₀, b₀, hc₀, hb₀, hcb⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_algebraMap_eq_radius_mul_mem_chartAlgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) A m hm i
  obtain ⟨F, hs₀F, hFA, hIsAlgebraicOn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.isAlgebraicOn_of_isLevelFormPresentation (m.p i) (m.A i) hAlg s₀ hs₀ c₀ b₀ hc₀ hb₀ hcb
  obtain ⟨L₁, -, hL₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected hne.some (insert (m.p i).T F)
  obtain ⟨L₂, h12, hL₂, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ (m.A i) hch.1 0
  refine ⟨L₂, fun L hL D => ?_⟩
  have hlev : ∀ x ∈ insert (m.p i).T F, ∃ y, L.incl y = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hL₁ x hx
    exact RingHom.mem_fieldRange.mp ((h12.trans hL).2 (RingHom.mem_fieldRange.mpr ⟨y, hy⟩))
  have hCL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (m.A i) := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g A.K L₂ L hL).1 _ hL₂
  have hX : D.F.X = D.spr.𝒳 := D.space_eq_spreadOut (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk)
  obtain ⟨B₀, hB₀c, hB₀s, hB₀m⟩ := D.spr.chart (m.A i) hch hsubX hCL
  obtain ⟨Ts, hTs⟩ := hlev _ (Finset.mem_insert_self _ _)
  have hT0 : (m.p i).T ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcb
    exact hc₀ ((map_eq_zero _).1 hcb)
  have hTs0 : Ts ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hTs
    exact hT0 hTs.symm
  have hpos : 0 < g.vE c₀ := by
    rw [pos_iff_ne_zero]
    exact (g.vE.ne_zero_iff).mpr hc₀
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hpos L.lt
  have hz : g.vE (L.ϖ ^ e / c₀) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ he.le zero_le
  have hbs : L.formUniformizer ^ e / Ts ∈ L.comapSubalgebra (m.A i) := by
    show L.incl (L.formUniformizer ^ e / Ts) ∈ m.A i
    have key : L.incl (L.formUniformizer ^ e / Ts) = algebraMap g.Eb A.K (L.ϖ ^ e / c₀) * b₀ := by
      rw [map_div₀, map_pow, L.embedding_formUniformizer_eq_uniformizer, hTs, map_div₀, map_pow, hcb]
      have hb0 : b₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hcb
        exact hc₀ ((map_eq_zero _).1 hcb)
      field_simp
    rw [key]
    exact mul_mem ((m.A i).algebraMap_mem (⟨_, hz⟩ : g.vE.integer)) hb₀
  obtain ⟨B₁, hc1, hs1, hm1, hF1, hgen, hunit, hpB⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_affineChart_isLocalizationAtUnits_adjoin_generatorSet L D.spr (m.A i) s₀ hs₀
    (fun x hx => hlev x (Finset.mem_insert_of_mem (hs₀F x hx))) B₀ hB₀c hB₀s hB₀m
    (insert (L.formUniformizer ^ e / Ts) ((insert (m.p i).T F).preimage L.incl L.incl.injective.injOn)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hbs
      · rcases Finset.mem_insert.1 (Finset.mem_preimage.1 hx) with h | h
        · show L.incl x ∈ m.A i
          rw [h]
          exact hAlg.1
        · exact hFA _ h)
  have hFB : ∀ x ∈ insert (m.p i).T F, ∃ r ∈ B₁, L.incl r = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := hlev x hx
    exact ⟨y, hF1 y (Finset.mem_insert_of_mem (Finset.mem_preimage.2 hx)), rfl⟩
  have hTsB : Ts ∈ B₁ := by
    obtain ⟨r, hr, hrT⟩ := hFB _ (Finset.mem_insert_self _ _)
    rwa [← L.incl.injective (hrT.trans hTs.symm)]
  have hT' : ∀ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) p' → p'.T = Ts := by
    rintro p' ⟨-, h, -⟩
    exact L.incl.injective (h.trans hTs.symm)
  have hrad : L.formUniformizer ^ e = Ts * (L.formUniformizer ^ e / Ts) := by field_simp
  refine ⟨B₁, ⟨hc1, by rw [hX]; exact hs1, hm1.le, fun x hx => (hm1 x).1 hx, ?_, ?_, ?_⟩, ?_⟩
  · intro R hR
    rw [hCL]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hR hy
  · intro p' hp'
    refine hIsAlgebraicOn L B₁ hm1.le hm1 (fun x hx => hFB x (Finset.mem_insert_of_mem hx)) hgen hunit hpB p' hp' ?_ ?_
    · rw [hT' p' hp']
      exact hTsB
    · rw [hT' p' hp']
      exact ⟨e, _, hF1 _ (Finset.mem_insert_self _ _), hrad⟩
  · intro p' hp'
    rw [hT' p' hp']
    exact ⟨hTsB, hTs0, e, _, hF1 _ (Finset.mem_insert_self _ _), hrad⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hCL hP]
    exact hm1.localizationAt_mem_spec (Ideal.comap_isPrime _ _)

theorem existsLevelChartOfChart (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g := by
  intro A hne
  have hd := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1
  have h1 : ∀ m ∈ {m | m ∈ A.c.M}, Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L, ∀ i : m.ι,
      ∃ B, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsGoodLevelChart L D.F.X (m.A i) (m.p i) B ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i), L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B := by
    intro m hm
    have := m.fin
    obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hne hd (Set.finite_univ (α := m.ι)) (fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.forAllLargeForms_exists_isGoodLevelChart A hne m hm i)
    exact ⟨L₀, fun L hL D i => h L hL i (Set.mem_univ i) D⟩
  obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hne hd (List.finite_toSet A.c.M) h1
  exact ⟨L₀, fun L hL D m hm i => h L hL m hm D i⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
