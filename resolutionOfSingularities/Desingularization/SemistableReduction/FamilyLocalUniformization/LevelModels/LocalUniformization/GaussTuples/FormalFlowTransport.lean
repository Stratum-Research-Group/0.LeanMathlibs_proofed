import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.MappedSeriesRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem transportedSeriesDatumExists_of_formalFlow (hFlowExtendsToGaussExtension : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension k Ω) (hAT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowTransportsAlongEmbedding k Ω) (hAF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.TransportedSeriesDatumExists k Ω := by
  intro _ _ _ hBig K N a n FF p nA ℓA X Y A hMonomialLocalUniformization hSg hlaw γ hγ hwit
  have hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val ![Y.u] ![Y.ru] := by
    have h1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.isGaussTuple_of_append_left Y.gauss
    refine ⟨h1.1, fun q d => ?_⟩
    have h2 := h1.2 (MvPolynomial.map (inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)).toRingHom q) d
    rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
    exact h2
  obtain ⟨A', hExt, -, hlaw', hSg', -, -⟩ := hFlowExtendsToGaussExtension hBig K A 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact ⟨Y.ru_pos, Y.ru_lt.le⟩) hG
  have hQ1 : ∀ f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f' : Ω) ∈ A'.Sg → ‖Y.Q f'‖ ≤ 1 := by
    intro f' hf'
    have h2 : (f' : Ω) ∈ (A'.Sg : Set Ω) := hf'
    rw [hSg'] at h2
    obtain ⟨f₀, hf₀, h1, hq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_localizationAtCenter Y A hSg h2
    have h3 : f₀ = f' := Subtype.ext hf₀
    subst h3
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_le_one_of_norm_sub_lt_one hq h1
  have hQl : ‖Y.Q A'.lawc‖ ≤ 1 := by
    obtain ⟨f₀, hf₀, h1, hq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_thirdChart Y ((X.h₃ true).le.1.1 hlaw)
    have h3 : f₀ = A'.lawc := Subtype.ext (hf₀.trans hlaw'.symm)
    subst h3
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_le_one_of_norm_sub_lt_one hq h1
  have hQc : ∀ f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f' : Ω) ∈ A'.Sg → ‖(f' : Ω)‖ < 1 → ‖Y.Q f'‖ < 1 := by
    intro f' hf' hlt
    have h2 : (f' : Ω) ∈ (A'.Sg : Set Ω) := hf'
    rw [hSg'] at h2
    obtain ⟨f₀, hf₀, -, hq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_localizationAtCenter Y A hSg h2
    have h3 : f₀ = f' := Subtype.ext hf₀
    subst h3
    have e : Y.Q f₀ = (Y.Q f₀ - (f₀ : Ω)) + f₀ := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hq hlt)
  obtain ⟨A₁, hTr, hSgT, -⟩ := hAT hBig (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) A' Y.Q hQ1 hQc hQl
  have hcap : A₁.cap = A.cap := hTr.1.trans hExt.1
  have hco : ∀ (f₀ : K) (f g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : Y.Q.fieldRange) (e : ℕ), (f : Ω) = f₀ →
      (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁.coeff e f' = Y.Q g := by
    intro f₀ f g f' e hf hg hf'
    rw [hTr.2 f f' e hf']
    congr 1
    apply Subtype.ext
    have hfi : f = inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) f₀ := Subtype.ext hf
    rw [hg, ← hExt.2.1 f₀ e, hfi]
    rfl
  have hth_pos : 0 < A₁.radius := (hAF hBig _ A₁).2.1 Y.full hMonomialLocalUniformization
  have hth_lt : A₁.radius < A.radius * γ := by
    have hthcap : A.radius ≤ A.cap := min_le_left _ _
    rcases lt_or_eq_of_le hthcap with hlt | heq
    · obtain ⟨f, e, t, ht, hft, hfm, hgm⟩ := hwit hlt
      have hnf : ¬ A₁.IsContractiveOnDisc t := by
        intro hfix
        let F : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) f
        let G : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := PowerSeries.coeff e (A'.τ F)
        have hGc : (G : Ω) = A.coeff e f := hExt.2.1 f e
        have h1 := hfix ⟨Y.Q F, F, rfl⟩ e
        rw [hTr.2 F ⟨Y.Q F, F, rfl⟩ e rfl] at h1
        have hQF : ‖Y.Q F‖₊ = ‖(f : Ω)‖₊ := by
          have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_eq_of_isMonomial Y F hfm
          ext; exact this
        have hQG : ‖Y.Q G‖₊ = ‖A.coeff e f‖₊ := by
          have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_eq_of_isMonomial Y G (hGc ▸ hgm)
          rw [hGc] at this
          ext; simpa using this
        have h1' : ‖Y.Q G‖₊ * t ^ e ≤ ‖Y.Q F‖₊ := h1
        rw [hQG, hQF] at h1'
        exact absurd (hft.trans_le h1') (lt_irrefl _)
      exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedCoefficients.radius_le_of_not_isContractiveOnDisc A₁ hnf).trans_lt ht
    · have h0 : 0 < A.radius := by rw [heq]; exact A.cap_pos
      calc A₁.radius ≤ A₁.cap := min_le_left _ _
        _ = A.radius := hcap.trans heq.symm
        _ < A.radius * γ := lt_mul_of_one_lt_right h0 hγ
  refine ⟨A₁, hcap, hth_pos, hth_lt, hco, ?_, ?_⟩
  · obtain ⟨B, hBaff, hBeq⟩ := A'.Sg_aff
    rw [hSgT B hBaff hBeq]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.localizationAtCenter_map_embedding_eq Y A hSg B hBaff (hBeq.symm.trans hSg')
  · intro f' hf'
    have hfix := hExt.2.2 ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.var_mem_adjoinParams Y⟩ ⟨0, rfl⟩
    refine PowerSeries.ext fun e => Subtype.ext ?_
    have h1 := hTr.2 ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.var_mem_adjoinParams Y⟩ f' e (by rw [hf', Y.Q_u _ rfl])
    show A₁.coeff e f' = _
    rw [h1, hfix, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rw [Y.Q_u _ rfl, hf']
    · simp

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
