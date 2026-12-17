import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.NormMulDiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ballFormsOfPushedNonTightExpansion_of_ballMoveTransfer (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.BallMoveTransfer k Ω true) (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.BallMoveTransfer k Ω false) (hRB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.BallFormsOfPushedNonTightExpansion k Ω := by
  classical
  intro _ _ _ hBig K p N n nA a FF ℓA X Y Z i A z hlet hB₀ hzm hzρ hνA hzν A₁ hA₁co hA₁Sg hA₁τ hA₁R hA₀ hu hb
    z₁ hz₁b hz₁n hz₁m hz₁f hα hβ R₀ hC₂R₀ hC₂m hR₀z₁ _hR₀f hBack A' hExt hA'Sg hA'R zR hzR
  have hzC₂ : ((z : K) : Ω) ∈ X.C₂.R := by
    obtain ⟨zν, hzν'⟩ := hzν
    rw [← hzν']
    exact mul_mem (show ((zν : K) : Ω) ∈ X.C₂.R from zν.2) (show ((X.νA : K) : Ω) ∈ X.C₂.R from X.νA.2)
  have hZsSg : insert Y.u (Set.range Z.b) ⊆ (A'.Sg : Set Ω) := by
    intro y hy
    rw [hA'Sg]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.mem_centerSubalgebra_of_mem _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b)) ≤ A.Sg ⊔ _) (Algebra.subset_adjoin hy))
  have hR0c : ∀ (f g : K) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (e : ℕ), (g : Ω) = A.coeff e f → (f' : Ω) = K.val f →
      A'.coeff e f' = K.val g := by
    intro f g f' e hg hf'
    have : f' = inclusion (le_sup_left.trans le_sup_left) f := Subtype.ext hf'
    rw [this, hExt.2.1 f e, ← hg]; rfl
  have hR0d : (A'.Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f : K => K.val f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b))) := by
    rw [hA'Sg, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.adjoin_image_axisRing_eq A]
  have h0T := hT hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have h0F := hF hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have hZsR₁ : insert Y.u (Set.range Z.b) ⊆ (Z.R₁.R : Set Ω) :=
    Set.insert_subset_iff.2 ⟨hu, by rintro _ ⟨j, rfl⟩; exact hb j⟩
  have hR1e : ∀ f' : Z.Qb.fieldRange, (f' : Ω) ∈ insert Y.u (Set.range Z.b) → A₁.τ f' = PowerSeries.C f' :=
    fun f' hf' => hA₁τ f' hf'
  have h1T := hT hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.embedding_mem_chart_ring Z f hf) (fun f hf => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.isMonomial_embedding_and_norm_eq Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  have h1F := hF hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.embedding_mem_chart_ring Z f hf) (fun f hf => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.isMonomial_embedding_and_norm_eq Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  simp only [↓reduceIte, Bool.false_eq_true] at h0T h1T h0F h1F
  have hz₁R₁ : z₁ ∈ Z.R₁.R := by obtain ⟨j, rfl⟩ := hz₁b; exact hb j
  have hz₁0 : z₁ ≠ 0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.ne_zero_of_isMonomial _ hz₁m
  have hz₁lt : ‖z₁‖ < 1 := by
    have : ‖z₁‖₊ < 1 := lt_of_le_of_lt hz₁n hzρ
    exact_mod_cast this
  have hZ1 : ∀ y ∈ insert Y.u (Set.range Z.b), ∃ f : Z.Qb.fieldRange, (f : Ω) = y ∧ A₁.τ f = PowerSeries.C f ∧
      y ∈ Z.R₁.R := by
    intro y hy
    rcases hy with rfl | ⟨j, rfl⟩
    · exact ⟨⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.var_mem_fieldRange_extensionEmbedding Z⟩, rfl, hA₁τ _ (Or.inl rfl), hu⟩
    · exact ⟨⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.gaussVar_mem_fieldRange_extensionEmbedding Z j⟩, rfl, hA₁τ _ (Or.inr ⟨j, rfl⟩), hb j⟩
  obtain ⟨hRBα, -, hRBβ⟩ := hRB hBig Z.Qb.fieldRange A₁ Z.R₁ ⟨z₁, hz₁R₁⟩ (insert Y.u (Set.range Z.b)) hA₁R hz₁0
    hz₁lt hz₁f hz₁m hA₀ hZ1
  have hz0 : ((z : K) : Ω) ≠ 0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.ne_zero_of_isMonomial _ hzm
  have hzRm : R₀.IsMonomial (zR : Ω) := by rw [hzR]; exact hR₀z₁
  have hzRZ : (zR : Ω) ∈ insert Y.u (Set.range Z.b) := by rw [hzR]; exact Set.mem_insert_of_mem _ hz₁b
  have hQz := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.embedding_mem_chart_ring Z z hzC₂
  have hQzm := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.isMonomial_embedding_and_norm_eq Z z hzm
  obtain ⟨ez, hez⟩ : ∃ ez : R₀.R, (ez : Ω) = K.val z := ⟨⟨_, hC₂R₀ hzC₂⟩, rfl⟩
  have hezm : R₀.IsMonomial (ez : Ω) := by rw [hez]; exact hC₂m _ hzm
  obtain ⟨qz, hqz⟩ : ∃ qz : Z.R₁.R, (qz : Ω) = (Y.Q.comp (inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]))) z :=
    ⟨⟨_, hQz.1⟩, rfl⟩
  have hqzm : Z.R₁.IsMonomial (qz : Ω) := by rw [hqz]; exact hQzm.1
  have pt : ∀ π, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π → ∃ π₁, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧ π₁ ⟨z₁, hz₁R₁⟩ = π zR ∧
      (∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π' ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsTranslateAlongLetterLine X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsTranslateAlongLetterLine X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')) ∧
      ‖π ez‖ = ‖((z : K) : Ω)‖ ∧ ‖π zR‖ = ‖z₁‖ ∧ ‖π₁ qz‖ = ‖((z : K) : Ω)‖ ∧ π ez ≠ 0 ∧
      ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ ∧
      ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
    intro π hπ
    obtain ⟨π₁, hπ₁, hag, hcmp⟩ := hBack π hπ
    have hnz : ‖π ez‖ = ‖((z : K) : Ω)‖ := by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.norm_apply_of_isMonomial R₀ hπ ez hezm, hez]; rfl
    have hnzR : ‖π zR‖ = ‖z₁‖ := by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.norm_apply_of_isMonomial R₀ hπ zR hzRm, hzR]
    have hnq : ‖π₁ qz‖ = ‖((z : K) : Ω)‖ := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.norm_apply_of_isMonomial Z.R₁ hπ₁ qz hqzm, hqz]; exact hQzm.2
    have hpz0 : π ez ≠ 0 := by intro h; rw [h, norm_zero] at hnz; exact hz0 (norm_eq_zero.1 hnz.symm)
    have h0 : ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ := by
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_apply_sub_lt_of_isMonomial R₀ hπ ez hezm; rw [hez] at this; exact this
    have h1 : ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_apply_sub_lt_of_isMonomial Z.R₁ hπ₁ qz hqzm; rw [hqz] at this; exact this
    exact ⟨π₁, hπ₁, hag zR ⟨z₁, hz₁R₁⟩ hzRZ hzR, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩
  refine ⟨fun π hπ c'' hc'' => ?_, fun hcap => ?_⟩
  · obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, -, -⟩ := pt π hπ
    have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.nnnorm_mul_div_le X.ρA hc''.le hnzR hnz hz0 hz₁n
    have hc' : ‖c'' * π₁ qz / π ez‖ < 1 := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_mul_div_eq_of_norm_eq_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc''
    obtain ⟨π₁', hπ₁', hmv₁⟩ := hRBα hα π₁ hπ₁ _ hc'
    have hax₁ := h1T ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
      (by rw [hag1]; ring) hmv₁
    obtain ⟨π', hπ', hax₀⟩ := (hcmp _ hcρ).2 ⟨π₁', hπ₁', hax₁⟩
    exact ⟨π', hπ', h0F zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hax₀⟩
  · obtain ⟨S₁, hS₁1, hS₁⟩ := (hRBβ hα).1 (hβ hcap)
    refine ⟨S₁.image (fun s => s * ((z : K) : Ω) / Y.Q (inclusion le_sup_left z)), ?_, ?_⟩
    · intro s hs
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hs
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_mul_div_eq_of_norm_eq_num_ne_zero hz0 hQzm.2]; exact hS₁1 s₁ hs₁
    · rintro π hπ c'' hc1 havoid ⟨π', hπ', hmv⟩
      obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩ := pt π hπ
      have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.nnnorm_mul_div_le X.ρA hc1.le hnzR hnz hz0 hz₁n
      have hax₀ := h0T zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hmv
      obtain ⟨π₁', hπ₁', hax₁⟩ := (hcmp _ hcρ).1 ⟨π', hπ', hax₀⟩
      have hmv₁ := h1F ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
        (by rw [hag1]; ring) hax₁
      refine hS₁ π₁ hπ₁ _ ?_ ?_ ⟨π₁', hπ₁', hmv₁⟩
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_mul_div_eq_of_norm_eq_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc1
      · intro s hs
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_mul_div_sub_eq_one hz0 hQzm.2 h0 h1 hc1 (havoid _ (Finset.mem_image_of_mem _ hs))

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
