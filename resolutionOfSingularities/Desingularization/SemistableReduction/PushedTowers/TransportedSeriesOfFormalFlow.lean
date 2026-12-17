import Desingularization.SemistableReduction.PushedTowers.ImageSeriesRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsTransportedSeriesDatum_of_formalFlow (hFormalFlowExtends : FormalFlowExtendsToGauss k Ω) (hAT : CoordinateFamilyTransport k Ω) (hAF : FormalFlowRadiusProperties k Ω) : ExistsTransportedSeriesDatum k Ω := by
  intro _ _ _ hBig K N a n FF p nA ℓA X Y A hLocalMonomialization hSg hlaw γ hγ hwit
  have hG : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := by
    have h1 := GaussTorusAction.isGaussTuple_of_append Y.gauss
    refine ⟨h1.1, fun q d => ?_⟩
    have h2 := h1.2 (MvPolynomial.map (inclusion (le_sup_left : K ≤ adjoinTuple K a)).toRingHom q) d
    rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
    exact h2
  obtain ⟨A', hExt, -, hlaw', hSg', -, -⟩ := hFormalFlowExtends hBig K A 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact ⟨Y.ru_pos, Y.ru_lt.le⟩) hG
  have hQ1 : ∀ f' : adjoinTuple K ![Y.u], (f' : Ω) ∈ A'.Sg → ‖Y.Q f'‖ ≤ 1 := by
    intro f' hf'
    have h2 : (f' : Ω) ∈ (A'.Sg : Set Ω) := hf'
    rw [hSg'] at h2
    obtain ⟨f₀, hf₀, h1, hq⟩ := NearlyInvariantElements.isIntegralNearlyInvariant_of_mem_localizationAtCenter Y A hSg h2
    have h3 : f₀ = f' := Subtype.ext hf₀
    subst h3
    exact NearlyInvariantElements.norm_le_one_of_norm_sub_lt_one hq h1
  have hQl : ‖Y.Q A'.lawc‖ ≤ 1 := by
    obtain ⟨f₀, hf₀, h1, hq⟩ := NearlyInvariantElements.isIntegralNearlyInvariant_of_mem_thirdChart Y ((X.h₃ true).le.1.1 hlaw)
    have h3 : f₀ = A'.lawc := Subtype.ext (hf₀.trans hlaw'.symm)
    subst h3
    exact NearlyInvariantElements.norm_le_one_of_norm_sub_lt_one hq h1
  obtain ⟨A₁, hTr, hSgT, -⟩ := hAT hBig (adjoinTuple K ![Y.u]) A' Y.Q hQ1 hQl
  have hcap : A₁.cap = A.cap := hTr.1.trans hExt.1
  have hco : ∀ (f₀ : K) (f g : adjoinTuple K ![Y.u]) (f' : Y.Q.fieldRange) (e : ℕ), (f : Ω) = f₀ →
      (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁.coeff e f' = Y.Q g := by
    intro f₀ f g f' e hf hg hf'
    rw [hTr.2 f f' e hf']
    congr 1
    apply Subtype.ext
    have hfi : f = inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f₀ := Subtype.ext hf
    rw [hg, ← hExt.2.1 f₀ e, hfi]
    rfl
  have hth_pos : 0 < A₁.radius := (hAF hBig _ A₁).2.1 Y.full hLocalMonomialization
  have hth_lt : A₁.radius < A.radius * γ := by
    have hthcap : A.radius ≤ A.cap := min_le_left _ _
    rcases lt_or_eq_of_le hthcap with hlt | heq
    · obtain ⟨f, e, t, ht, hft, hfm, hgm⟩ := hwit hlt
      have hnf : ¬ A₁.IsNormNonincreasingOnDisc t := by
        intro hfix
        let F : adjoinTuple K ![Y.u] := inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f
        let G : adjoinTuple K ![Y.u] := PowerSeries.coeff e (A'.τ F)
        have hGc : (G : Ω) = A.coeff e f := hExt.2.1 f e
        have h1 := hfix ⟨Y.Q F, F, rfl⟩ e
        rw [hTr.2 F ⟨Y.Q F, F, rfl⟩ e rfl] at h1
        have hQF : ‖Y.Q F‖₊ = ‖(f : Ω)‖₊ := by
          have := NearlyInvariantElements.norm_embedding_eq_of_isMonomial Y F hfm
          ext; exact this
        have hNormQEqCoeff : ‖Y.Q G‖₊ = ‖A.coeff e f‖₊ := by
          have := NearlyInvariantElements.norm_embedding_eq_of_isMonomial Y G (hGc ▸ hgm)
          rw [hGc] at this
          ext; simpa using this
        have h1' : ‖Y.Q G‖₊ * t ^ e ≤ ‖Y.Q F‖₊ := h1
        rw [hNormQEqCoeff, hQF] at h1'
        exact absurd (hft.trans_le h1') (lt_irrefl _)
      exact (BoundedCoefficients.radius_le_of_not_isNormNonincreasingOnDisc A₁ hnf).trans_lt ht
    · have h0 : 0 < A.radius := by rw [heq]; exact A.cap_pos
      calc A₁.radius ≤ A₁.cap := min_le_left _ _
        _ = A.radius := hcap.trans heq.symm
        _ < A.radius * γ := lt_mul_of_one_lt_right h0 hγ
  refine ⟨A₁, hcap, hth_pos, hth_lt, hco, ?_, ?_⟩
  · obtain ⟨B, hBaff, hBeq⟩ := A'.Sg_aff
    rw [hSgT B hBaff hBeq]
    exact NearlyInvariantElements.localizationAtCenter_map_embedding_eq Y A hSg B hBaff (hBeq.symm.trans hSg')
  · intro f' hf'
    have hfix := hExt.2.2 ⟨Y.u, NearlyInvariantElements.parameter_mem_adjoinTuple Y⟩ ⟨0, rfl⟩
    refine PowerSeries.ext fun e => Subtype.ext ?_
    have h1 := hTr.2 ⟨Y.u, NearlyInvariantElements.parameter_mem_adjoinTuple Y⟩ f' e (by rw [hf', Y.Q_u _ rfl])
    show A₁.coeff e f' = _
    rw [h1, hfix, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rw [Y.Q_u _ rfl, hf']
    · simp

end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
