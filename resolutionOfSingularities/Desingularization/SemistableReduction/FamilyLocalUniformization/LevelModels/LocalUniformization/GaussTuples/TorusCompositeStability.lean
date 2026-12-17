import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.ImageBaseField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

theorem torusStableAtLaterChart_of_stableAtOfTorusComposite (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hTS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω) (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties k Ω) (hFE : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.TorusStableAtLaterChart k Ω := by
  intro _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y M hM hMtr hGY b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁Q hT₁u hT₁b hT hS₁
    hFF1 hΘ hU hBt M₁ s'' u'' c'' C'' FF'' hc'' hGu hFF'' hTorC g hg
  have hFeq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_adjoinParams_eq_imageBaseField_append Y (u'' := u'') hT
  have hN : 0 < N := hS.2.2.2.2.2.1
  have hGacK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁).val (Fin.append a Y.c) 1 := hS₁.2.2.2.2.2.2
  have hEssK : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.NormPreservingTorusAction.essFiniteType_adjoinParams hS₁.1 T₁
  have hEssF := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.NormPreservingTorusAction.essFiniteType_adjoinParams hEssK u''
  have hGu' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) (Fin.append a Y.c)).val u'' c'' :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.isGaussTuple_of_le le_sup_right hGu
  have hGuA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) a).val u'' c'' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.isGaussTuple_of_le
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.adjoinParams_le le_sup_left (fun i => by
      simpa using Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) (Fin.append a Y.c) (Fin.castAdd X.e i))) hGu'
  have hcpos : ∀ i, 0 < c'' i := fun i => (hc'' i).1
  obtain ⟨hext, -⟩ := hFE hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) (N + X.e) (Fin.append a Y.c) hEssK hGacK
  obtain ⟨hGacF, -, -⟩ := hext s'' u'' c'' hcpos hGu'
  have hGaK := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.isGaussTuple_of_isGaussTuple_append _ hGacK
  obtain ⟨hextA, -⟩ := hFE hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) N a hEssK hGaK
  obtain ⟨-, -, htoriA⟩ := hextA s'' u'' c'' hcpos hGuA
  obtain ⟨-, hextC⟩ := hFE hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'') N a hEssF (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.isGaussTuple_of_isGaussTuple_append _ hGacF)
  have hL0K : ∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ := fun f hf => by
    rw [hT]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.mem_adjoinParams_of_mem _ b (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField_le_fieldRange Y hf)
  have hKF : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'' := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.mem_adjoinParams_of_mem _ u'' hf
  have huK : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ := by rw [hT]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.mem_adjoinParams_of_mem _ b (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.var_mem_fieldRange Y)
  have hbK : ∀ i, b i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ := fun i => by rw [hT]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams _ b i
  have hStable := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.isStable_of_isNormPreservingTorusAction hTS hStabilityProperties hB (L := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y)
    (bv := Fin.append ![Y.u] (Fin.append b u'')) (c := Y.c) hN hFeq C'' hGacF (fun i => ?_)
  · refine hStable g ⟨hg.1, hg.2.1, fun f hf => hg.2.2.1 f ?_, fun y hy => hg.2.2.2 y ?_⟩
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact ⟨x, rfl⟩
    · obtain ⟨i, rfl⟩ := hy
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simp
  refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
  · obtain rfl : i0 = 0 := Subsingleton.elim _ _
    obtain ⟨t₁, l, hfixL, hu, hbfix⟩ := hU
    obtain ⟨h1, h2, h3⟩ := hFF'' t₁
    refine ⟨(FF'' t₁).g, l, (FF'' t₁).iso, (FF'' t₁).map_param, fun f hf => ?_, fun i' => ?_, h3⟩
    · rw [h1 f (hL0K f hf)]; exact hfixL f hf
    · refine Fin.addCases (fun j0 => ?_) (fun j1 => ?_) i'
      · obtain rfl : j0 = 0 := Subsingleton.elim _ _
        rw [if_pos rfl]
        simp only [Fin.append_left, Matrix.cons_val_fin_one]
        rw [h1 _ huK]; exact hu
      · rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this)]
        simp only [Fin.append_right]
        refine Fin.addCases (fun j2 => ?_) (fun j3 => ?_) j1
        · rw [Fin.append_left, h1 _ (hbK j2), hbfix j2]
        · rw [Fin.append_right, h2]
  · refine Fin.addCases (fun i2 => ?_) (fun i3 => ?_) i1
    · obtain ⟨t₁, l, hfixQ, hbi, hbo⟩ := hBt i2
      obtain ⟨h1, h2, h3⟩ := hFF'' t₁
      refine ⟨(FF'' t₁).g, l, (FF'' t₁).iso, (FF'' t₁).map_param, fun f hf => ?_, fun i' => ?_, h3⟩
      · rw [h1 f (hL0K f hf)]; exact hfixQ f (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField_le_fieldRange Y hf)
      · refine Fin.addCases (fun j0 => ?_) (fun j1 => ?_) i'
        · obtain rfl : j0 = 0 := Subsingleton.elim _ _
          rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
          simp only [Fin.append_left, Matrix.cons_val_fin_one]
          rw [h1 _ huK]; exact hfixQ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.var_mem_fieldRange Y)
        · refine Fin.addCases (fun j2 => ?_) (fun j3 => ?_) j1
          · by_cases hj : j2 = i2
            · subst hj
              rw [if_pos rfl]
              simp only [Fin.append_right, Fin.append_left]
              rw [h1 _ (hbK j2)]; exact hbi
            · rw [if_neg (by intro h; exact hj (Fin.ext (by simpa using congrArg Fin.val h)))]
              simp only [Fin.append_right, Fin.append_left]
              rw [h1 _ (hbK j2)]; exact hbo j2 hj
          · have := i2.isLt
            rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
            simp only [Fin.append_right]
            exact h2 j3
    · obtain ⟨τ, ⟨l, hτK, hτu⟩, -⟩ := htoriA i3 hN
      obtain ⟨Φ', hΦ', -, -⟩ := hextC X.e Y.c hGacF τ
      have hagree : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'', Φ'.g f = τ.g f := fun f hf =>
        hΦ' f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.mem_henselization_of_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.mem_adjoinParams_of_mem _ a hf))
      have htorΦ : Φ'.IsTorusAction (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'' i3 := ⟨Fin.castAdd X.e l,
        fun f hf => by rw [hagree f (hKF f hf)]; exact hτK f hf,
        fun i' => by rw [hagree _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams _ u'' i'), hτu i', Fin.append_left]⟩
      refine ⟨Φ'.g, l, Φ'.iso, Φ'.map_param, fun f hf => ?_, fun i' => ?_, hTorC Φ' i3 htorΦ⟩
      · rw [hagree f (hKF f (hL0K f hf))]; exact hτK f (hL0K f hf)
      · refine Fin.addCases (fun j0 => ?_) (fun j1 => ?_) i'
        · obtain rfl : j0 = 0 := Subsingleton.elim _ _
          rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
          simp only [Fin.append_left, Matrix.cons_val_fin_one]
          rw [hagree _ (hKF _ huK)]; exact hτK _ huK
        · refine Fin.addCases (fun j2 => ?_) (fun j3 => ?_) j1
          · have := j2.isLt
            rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
            simp only [Fin.append_right, Fin.append_left]
            rw [hagree _ (hKF _ (hbK j2))]; exact hτK _ (hbK j2)
          · simp only [Fin.append_right]
            rw [hagree _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams _ u'' j3), hτu j3]
            simp only [Fin.natAdd_inj]
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
