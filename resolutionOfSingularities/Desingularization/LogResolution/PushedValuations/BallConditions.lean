import Desingularization.LogResolution.PushedValuations.QuotientNorms
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.MovedGroundAffineModel
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement.NearUnitEstimates
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ballConditions_of_flowTranslateTransfer (hT : FlowTranslateTransfer k Ω true) (hF : FlowTranslateTransfer k Ω false) (hRB : RingFormIffBallForm k Ω) : BallConditionsOfLooseTranslation k Ω := by
  classical
  intro κg _ _ _ hBig K p N n nA a FF ℓA X Y Z i A z hlet hB₀ hzm hzρ hνA hzν A₁ hA₁co hA₁Sg hA₁τ hA₁R hA₀ hu hb
    z₁ hz₁b hz₁n hz₁m hα hβ R₀ hC₂R₀ hC₂m hR₀z₁ hBack A' hExt hA'Sg hA'R zR hzR
  have hzC₂ : ((z : K) : Ω) ∈ X.C₂.R := by
    obtain ⟨zν, hzν'⟩ := hzν
    rw [← hzν']
    exact mul_mem (show ((zν : K) : Ω) ∈ X.C₂.R from zν.2) (show ((X.νA : K) : Ω) ∈ X.C₂.R from X.νA.2)
  have hZsSg : insert Y.u (Set.range Z.b) ⊆ (A'.Sg : Set Ω) := by
    intro y hy
    rw [hA'Sg]
    exact NearUnitEstimates.mem_centerSubalgebra_of_mem _ ((le_sup_right : Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ A.Sg ⊔ _) (Algebra.subset_adjoin hy))
  have hR0c : ∀ (f g : K) (f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : ℕ), (g : Ω) = A.coeff e f → (f' : Ω) = K.val f →
      A'.coeff e f' = K.val g := by
    intro f g f' e hg hf'
    have : f' = inclusion (le_sup_left.trans le_sup_left) f := Subtype.ext hf'
    rw [this, hExt.2.1 f e, ← hg]; rfl
  have hR0d : (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => K.val f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k (insert Y.u (Set.range Z.b))) := by
    rw [hA'Sg, adjoin_image_localSubalgebra A]
  have h0T := hT κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have h0F := hF κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have hZsR₁ : insert Y.u (Set.range Z.b) ⊆ (Z.R₁.R : Set Ω) :=
    Set.insert_subset_iff.2 ⟨hu, by rintro _ ⟨j, rfl⟩; exact hb j⟩
  have hR1e : ∀ f' : Z.Qb.fieldRange, (f' : Ω) ∈ insert Y.u (Set.range Z.b) → A₁.τ f' = PowerSeries.C f' :=
    fun f' hf' => hA₁τ f' hf'
  have h1T := hT κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => embedding_mem_chart_centerRing Z f hf) (fun f hf => (embedding_isMonomial_chart Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  have h1F := hF κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => embedding_mem_chart_centerRing Z f hf) (fun f hf => (embedding_isMonomial_chart Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  simp only [↓reduceIte, Bool.false_eq_true] at h0T h1T h0F h1F
  have hz₁R₁ : z₁ ∈ Z.R₁.R := by obtain ⟨j, rfl⟩ := hz₁b; exact hb j
  have hz₁0 : z₁ ≠ 0 := ne_zero_of_isMonomial _ hz₁m
  have hz₁lt : ‖z₁‖ < 1 := by
    have : ‖z₁‖₊ < 1 := lt_of_le_of_lt hz₁n hzρ
    exact_mod_cast this
  have hZ1 : ∀ y ∈ insert Y.u (Set.range Z.b), ∃ f : Z.Qb.fieldRange, (f : Ω) = y ∧ A₁.τ f = PowerSeries.C f ∧
      y ∈ Z.R₁.R := by
    intro y hy
    rcases hy with rfl | ⟨j, rfl⟩
    · exact ⟨⟨_, gaussVariable_mem_fieldRange_extendedPoint Z⟩, rfl, hA₁τ _ (Or.inl rfl), hu⟩
    · exact ⟨⟨_, gaussVars_mem_fieldRange_extendedPoint Z j⟩, rfl, hA₁τ _ (Or.inr ⟨j, rfl⟩), hb j⟩
  have hA₁G : A₁.IsAffineOver Y.pushedGround := by
    obtain ⟨B₀, hB₀a, hSgB₀, hB₀D⟩ := hB₀
    have hKL : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
    have hu' : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
    have hSL : insert Y.u (Set.range Z.b) ⊆ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b : Set Ω) := by
      rintro y (rfl | ⟨j, rfl⟩)
      · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) hu'
      · exact (le_sup_right : adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
    have hfix : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ insert Y.u (Set.range Z.b) → Z.Qb f = f := by
      intro f hf
      rcases hf with hf | ⟨j, hj⟩
      · rw [Z.Qb_Q ⟨Y.u, hu'⟩ f hf.symm, Y.Q_u ⟨Y.u, hu'⟩ rfl, hf]
      · rw [Z.Qb_b j f hj.symm, hj]
    have hS1 : ∀ s ∈ insert Y.u (Set.range Z.b), normValuation Ω s ≤ 1 := by
      rintro s (rfl | ⟨j, rfl⟩)
      · exact (Y.nnnorm_gaussVariable.trans_lt Y.ru_lt).le
      · exact ((Z.gauss.1 j).trans_lt (Z.r_mem j).2).le
    have hB₀2 : ∀ f : K, (f : Ω) ∈ B₀ → (f : Ω) ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 (hB₀D.1 hf)
    have hbd : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (Y.Q (inclusion le_sup_left f)) ≤ 1 :=
      fun f hf => Z.R₁.valuation_le_one (embedding_mem_chart_centerRing Z f (hB₀2 f hf)).1
    have hunit : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (f : Ω) = 1 → normValuation Ω (Y.Q (inclusion le_sup_left f)) = 1 := by
      intro f hf h1
      have h3 : (f : Ω) ∈ X.C₃.R := (X.h₃ true).le.1.1 (hB₀2 f hf)
      have hs := AlmostInvariance.norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨f, h3⟩ (inclusion le_sup_left f) rfl
      have hn1 : ‖(f : Ω)‖ = 1 := by
        have : ‖(f : Ω)‖₊ = 1 := h1
        rw [← coe_nnnorm, this, NNReal.coe_one]
      have hn : ‖Y.Q (inclusion le_sup_left f)‖ = ‖(f : Ω)‖ :=
        AlmostInvariance.norm_eq_of_norm_sub_lt (by rw [hn1]; exact hs)
      have : ‖Y.Q (inclusion le_sup_left f)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnnorm, hn, hn1, NNReal.coe_one]
      exact this
    obtain ⟨B, hBa, hBe⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.exists_isAffineModel_movedGround_centerLocalization hKL (Y.Q.comp (inclusion le_sup_left)) Z.Qb
      (fun f => Z.Qb_Q (inclusion le_sup_left f) (inclusion hKL f) rfl) hSL hfix hS1 hBig.normValuation_algebraMap_eq_one
      (fun x hx => hB₀a.le_toSubalgebra hx) (Z.isAffineModel_adjoinTuple hB₀a) hbd hunit A.Sg hSgB₀ A₁.Sg hA₁Sg
    rw [Z.movedGround_extendedPoint] at hBa
    exact ⟨B, hBa, hBe⟩
  obtain ⟨hRBα, -, hRBβ⟩ := hRB Y.pushedGround hBig Z.Qb.fieldRange A₁ Z.R₁ ⟨z₁, hz₁R₁⟩ (insert Y.u (Set.range Z.b)) hA₁G hA₁R hz₁0
    hz₁lt hz₁m hA₀ hZ1
  have hz0 : ((z : K) : Ω) ≠ 0 := ne_zero_of_isMonomial _ hzm
  have hzRm : R₀.IsMonomial (zR : Ω) := by rw [hzR]; exact hR₀z₁
  have hzRZ : (zR : Ω) ∈ insert Y.u (Set.range Z.b) := by rw [hzR]; exact Set.mem_insert_of_mem _ hz₁b
  have hQz := embedding_mem_chart_centerRing Z z hzC₂
  have hQzm := embedding_isMonomial_chart Z z hzm
  obtain ⟨ez, hez⟩ : ∃ ez : R₀.R, (ez : Ω) = K.val z := ⟨⟨_, hC₂R₀ hzC₂⟩, rfl⟩
  have hezm : R₀.IsMonomial (ez : Ω) := by rw [hez]; exact hC₂m _ hzm
  obtain ⟨qz, hqz⟩ : ∃ qz : Z.R₁.R, (qz : Ω) = (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) z :=
    ⟨⟨_, hQz.1⟩, rfl⟩
  have hqzm : Z.R₁.IsMonomial (qz : Ω) := by rw [hqz]; exact hQzm.1
  have pt : ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧ π₁ ⟨z₁, hz₁R₁⟩ = π zR ∧
      (∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')) ∧
      ‖π ez‖ = ‖((z : K) : Ω)‖ ∧ ‖π zR‖ = ‖z₁‖ ∧ ‖π₁ qz‖ = ‖((z : K) : Ω)‖ ∧ π ez ≠ 0 ∧
      ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ ∧
      ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
    intro π hπ
    obtain ⟨π₁, hπ₁, hag, hcmp⟩ := hBack π hπ
    have hnz : ‖π ez‖ = ‖((z : K) : Ω)‖ := by rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall R₀ hπ ez hezm, hez]; rfl
    have hnzR : ‖π zR‖ = ‖z₁‖ := by rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall R₀ hπ zR hzRm, hzR]
    have hnq : ‖π₁ qz‖ = ‖((z : K) : Ω)‖ := by
      rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall Z.R₁ hπ₁ qz hqzm, hqz]; exact hQzm.2
    have hpz0 : π ez ≠ 0 := by intro h; rw [h, norm_zero] at hnz; exact hz0 (norm_eq_zero.1 hnz.symm)
    have h0 : ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ := by
      have := norm_sub_lt_of_isInUnitBall_isMonomial R₀ hπ ez hezm; rw [hez] at this; exact this
    have h1 : ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
      have := norm_sub_lt_of_isInUnitBall_isMonomial Z.R₁ hπ₁ qz hqzm; rw [hqz] at this; exact this
    exact ⟨π₁, hπ₁, hag zR ⟨z₁, hz₁R₁⟩ hzRZ hzR, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩
  refine ⟨fun π hπ c'' hc'' => ?_, fun hcap => ?_⟩
  · obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, -, -⟩ := pt π hπ
    have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := nnnorm_mul_div_le_of_nnnorm_le X.ρA hc''.le hnzR hnz hz0 hz₁n
    have hc' : ‖c'' * π₁ qz / π ez‖ < 1 := by rw [norm_mul_div_eq_of_norm_eq_of_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc''
    obtain ⟨π₁', hπ₁', hmv₁⟩ := hRBα hα π₁ hπ₁ _ hc'
    have hax₁ := h1T ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
      (by rw [hag1]; ring) hmv₁
    obtain ⟨π', hπ', hax₀⟩ := (hcmp _ hcρ).2 ⟨π₁', hπ₁', hax₁⟩
    exact ⟨π', hπ', h0F zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hax₀⟩
  · obtain ⟨S₁, hS₁1, hS₁⟩ := (hRBβ hα).1 (hβ hcap)
    refine ⟨S₁.image (fun s => s * ((z : K) : Ω) / Y.Q (inclusion le_sup_left z)), ?_, ?_⟩
    · intro s hs
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hs
      rw [norm_mul_div_eq_of_norm_eq_of_num_ne_zero hz0 hQzm.2]; exact hS₁1 s₁ hs₁
    · rintro π hπ c'' hc1 havoid ⟨π', hπ', hmv⟩
      obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩ := pt π hπ
      have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := nnnorm_mul_div_le_of_nnnorm_le X.ρA hc1.le hnzR hnz hz0 hz₁n
      have hax₀ := h0T zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hmv
      obtain ⟨π₁', hπ₁', hax₁⟩ := (hcmp _ hcρ).1 ⟨π', hπ', hax₀⟩
      have hmv₁ := h1F ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
        (by rw [hag1]; ring) hax₁
      refine hS₁ π₁ hπ₁ _ ?_ ?_ ⟨π₁', hπ₁', hmv₁⟩
      · rw [norm_mul_div_eq_of_norm_eq_of_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc1
      · intro s hs
        exact norm_mul_div_sub_eq_one_of_near hz0 hQzm.2 h0 h1 hc1 (havoid _ (Finset.mem_image_of_mem _ hs))

end Desingularization.LogResolution.PushedBall.PushedRefinement
