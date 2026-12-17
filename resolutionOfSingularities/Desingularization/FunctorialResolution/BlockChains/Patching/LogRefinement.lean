import Desingularization.SemistableReduction.Patching.LogRefinement
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
import Desingularization.FunctorialResolution.BlockChains.Patching.MonomialBlowupStep
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace MonomialPrincipalization
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R :=
  (H.nv K j F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R h

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (C : IsUniqueCenterInTube F w R₀) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : IsCenterOnNormalizedBlowup F s w R) :
    IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (s R₀)) :=
  C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hs h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hs h)

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isStable_mulListProd (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {s₀} (h₀ : c.IsStable F.X s₀) :
    ∀ l : List (Desingularization.LogRegularModels.IdealSheaf k K), (∀ b ∈ l, c.IsStable F.X b) → c.IsStable F.X (mulListProd s₀ l)
  | [], _ => h₀
  | b :: l, h => ((H.so _ _ F c).2 _ _ (isStable_mulListProd H c h₀ l fun b' hb' => h b' (by simp [hb']))
      (h b (by simp))).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_isPrincipalAt_mulListProd (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (Cf : CenterPrincipalityOpennessProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {s₀ m T} (hm : F.IsAdmissibleIdeal F.X m)
    (hT : T ∈ Desingularization.LogRegularModels.normalizedBlowup F.X m) (h₀ : c.IsStable F.X s₀) :
    ∀ l : List (Desingularization.LogRegularModels.IdealSheaf k K), (∀ b ∈ l, c.IsStable F.X b) → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X (mulListProd s₀ l)) T →
      IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s₀) T ∧ ∀ b ∈ l, IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) T
  | [], _, p => ⟨p, fun _ h => by simp at h⟩
  | b :: l, h, p => by
    have hl : ∀ b' ∈ l, c.IsStable F.X b' := fun b' hb' => h b' (by simp [hb'])
    have q := (Cf.pr_mul hm (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isStable_mulListProd H c h₀ l hl).1 (h b (by simp)).1 hT).1 p
    have ih := isPrincipalAt_of_isPrincipalAt_mulListProd H Cf c hm hT h₀ l hl q.1
    refine ⟨ih.1, fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact q.2
    · exact ih.2 b' hb'

end
end MonomialPrincipalization
open Desingularization.SemistableReduction.Cubes.MonomialPrincipalization

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_isLogRefinement_isPrincipalAtCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_D : TaylorNormNumericalProperties k) (Cf : CenterPrincipalityOpennessProperties k) (Lb : LocalLogBlowupProperties k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ IsLogRefinement A.F s s' ∧
      ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s J w → IsPrincipalAtCenterOnBlowup A.F s' J w := by
  intro A s J hs hJ
  have H := L.resolutionHypotheses_of_logRegularChartProperties
  obtain ⟨I', V, hI', -, -, st⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hs hJ
  have hs' := ((H.so _ _ A.F A.c).2 s I' hs hI').2.1
  refine ⟨mulIdeal s I', hs', fun w hw R S h h' => ?_, fun w hw see => ?_⟩
  · obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 h'.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H hs'.1 h'.1)
    have d : Desingularization.LogRegularModels.Dominates S R := (Cf.dom hs.1 hs'.1 hw h h').2 p.1
    refine ⟨d, fun g => isLogBlowupPoint_of_isMonomialSubmodule Lb C hs.1 hs'.1 h h' d ?_⟩
    obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hI'.1
    rw [span_mulIdeal (C.le_of_isCenterInBlowup h)]
    exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self H A.pp C hs.1 h).mul (st.isMonomialSubmodule_span_of_blockChain H A.pp C hs.1 h g c₁)
  · obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
    obtain ⟨R, r, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs.1
    obtain ⟨S, c, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs'.1
    obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hI'.1
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 c.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H hs'.1 c.1)
    have le : S₁ ≤ S := ((Cf.dom hI'.1 hs'.1 hw c₁ c).2 p.2).1
    exact ⟨S, c, isPrincipalAt_of_isPrincipalSubmodule C c.2 (C.le_of_isCenterInBlowup c) ((st.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hs.1 hJ.1 r c₁ see).span_of_le le)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_trans (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_D : TaylorNormNumericalProperties k) (_Cf : CenterPrincipalityOpennessProperties k) (_Lb : LocalLogBlowupProperties k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) t s J, A.IsStable t → A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm t s w → A.ModelBoundsTaylorNorm s J w →
      A.ModelBoundsTaylorNorm t J w := by
  intro A t s J ht hs hJ w hw h1 h2
  have H := L.resolutionHypotheses_of_logRegularChartProperties
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
  obtain ⟨s₁, V₁, hs₁, -, -, st₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hs hJ
  obtain ⟨t₁, V₂, ht₁, -, -, u₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c ht hs
  obtain ⟨t₂, V₃, ht₂, -, -, u₂⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c ht hs₁
  obtain ⟨R, r, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs₁.1
  have e1 := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp u₁ C ht.1 hs.1 ht₁.1 hs₁.1 h1 r
    (st₁.isMonomialSubmodule_span_of_blockChain H A.pp C hs.1 r (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hs.1 r h2) c₁)
  exact _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp u₂ C ht.1 hs₁.1 ht₂.1 hJ.1 e1 c₁
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 c₁.2 (C.le_of_isCenterInBlowup c₁) (st₁.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hs.1 hJ.1 r c₁ h2))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.maxDerivNorm_ballSup_eq_of_boundsMutually (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_D : TaylorNormNumericalProperties k) (Cf : CenterPrincipalityOpennessProperties k) (Lb : LocalLogBlowupProperties k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s s' J, A.IsStable s → A.IsStable s' → A.F.IsAdmissibleIdeal A.space J → ∀ w ∈ A.F.tube A.space, A.BoundsMutually s s' w →
      (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w := by
  intro A s s' J hs hs' hJ w hw e
  have H := L.resolutionHypotheses_of_logRegularChartProperties
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, y⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep_centers_eq_of_boundsMutually H A.pp A.c hs hs'
  obtain ⟨R, r, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨R', r', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs'.1
  obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw b₁.1
  obtain ⟨S₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw b₂.1
  obtain rfl := y w hw e S₁ S₂ c₁ c₂
  have g := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hs.1 r e.1
  have g' := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hs'.1 r' e.2
  have l₁ := isLogBlowupPoint_of_isMonomialSubmodule Lb C hs.1 b₁.1 r c₁ (dominates_of_hasCenter_of_le r.2 c₁.2 (t₁ w R₀ C R S₁ r g c₁).2.1) (t₁.isMonomialSubmodule_span_of_blockChain H A.pp C hs.1 r g c₁)
  have l₂ := isLogBlowupPoint_of_isMonomialSubmodule Lb C hs'.1 b₂.1 r' c₂ (dominates_of_hasCenter_of_le r'.2 c₂.2 (t₂ w R₀ C R' S₁ r' g' c₂).2.1)
    (t₂.isMonomialSubmodule_span_of_blockChain H A.pp C hs'.1 r' g' c₂)
  have G₁ := (Lb.good A.pp hs.1 b₁.1 hw r c₁ g l₁).2.2 J hJ
  have G₂ := (Lb.good A.pp hs'.1 b₂.1 hw r' c₂ g' l₂).2.2 J hJ
  refine ⟨fun n => ?_, fun x h0 h1 => ?_⟩
  · rw [← G₂.1 n, ← G₁.1 n, maxDerivNorm_congr_of_common_center Cf b₂.1 b₁.1 hw c₂ c₁]
  · rw [← G₂.2 x h0 h1, ← G₁.2 x h0 h1, ballSup_congr_of_common_center Cf b₂.1 b₁.1 hw c₂ c₁]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_isLogRefinement_common_center (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_D : TaylorNormNumericalProperties k) (Cf : CenterPrincipalityOpennessProperties k) (Lb : LocalLogBlowupProperties k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (n : ℕ) s₀ (s : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀ → (∀ l, A.IsStable (s l)) →
    ∃ (s₀' : Desingularization.LogRegularModels.IdealSheaf k A.K) (s' : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStable (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.space, A.BoundsMutually (s l) s₀ w → ∃ R, IsCenterOnNormalizedBlowup A.F (s' l) w R ∧ IsCenterOnNormalizedBlowup A.F s₀' w R := by
  intro A n s₀ s hs₀ hs
  have H := L.resolutionHypotheses_of_logRegularChartProperties
  have Y := fun l => _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep_centers_eq_of_boundsMutually H A.pp A.c hs₀ (hs l)
  choose B₁ B₂ A₁ A₂ V₁ V₂ hY using Y
  obtain ⟨s₀', hs₀', P₀, M₀⟩ : ∃ s₀', A.IsStable s₀' ∧ (∀ T, T ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s₀' → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X s₀) T ∧
      ∀ l, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X (B₁ l)) T) ∧ ∀ (R₀ R : Subalgebra k A.K), R₀ ≤ R →
      IsMonomialSubmodule (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R (span R (s₀ R₀)) → (∀ l, IsMonomialSubmodule (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R (span R (B₁ l R₀))) →
      IsMonomialSubmodule (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R (span R (s₀' R₀)) := by
    have hl : ∀ b ∈ List.ofFn B₁, A.IsStable b := by
      intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact (hY i).1
    have st := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isStable_mulListProd H A.c hs₀ _ hl
    refine ⟨mulListProd s₀ (List.ofFn B₁), st, fun T hT => ?_, fun R₀ R h m₀ m => isMonomialSubmodule_span_mulListProd h m₀ _ ?_⟩
    · have := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_isPrincipalAt_mulListProd H Cf A.c st.1 hT hs₀ _ hl (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H st.1 hT)
      exact ⟨this.1, fun l => this.2 _ (by simp)⟩
    · intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact m i
  have ha : ∀ l, A.IsStable (mulIdeal (s l) (B₂ l)) := fun l => ((H.so _ _ A.F A.c).2 _ _ (hs l) (hY l).2.1).2.1
  have Z := fun l => _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c (ha l) hs₀'
  choose I' W hZ using Z
  have hs' : ∀ l, A.IsStable (mulIdeal (mulIdeal (s l) (B₂ l)) (I' l)) := fun l =>
    ((H.so _ _ A.F A.c).2 _ _ (ha l) (hZ l).1).2.1
  refine ⟨s₀', fun l => mulIdeal (mulIdeal (s l) (B₂ l)) (I' l), hs₀', fun w hw R T h h' => ?_, fun l => ⟨hs' l, ?_, ?_⟩⟩
  · obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
    have d : Desingularization.LogRegularModels.Dominates T R := (Cf.dom hs₀.1 hs₀'.1 hw h h').2 (P₀ T h'.1).1
    refine ⟨d, fun g => isLogBlowupPoint_of_isMonomialSubmodule Lb C hs₀.1 hs₀'.1 h h' d (M₀ R₀ R (C.le_of_isCenterInBlowup h) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self H A.pp C hs₀.1 h) fun l => ?_)⟩
    obtain ⟨S, c, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hY l).1.1
    exact (hY l).2.2.1.isMonomialSubmodule_span_of_blockChain H A.pp C hs₀.1 h g c
  · intro w hw R S h h'
    obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
    obtain ⟨Q, cQ, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (ha l).1
    have pS := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 h'.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 h'.1)
    have dQS : Desingularization.LogRegularModels.Dominates S Q := (Cf.dom (ha l).1 (hs' l).1 hw cQ h').2 pS.1
    have pQ := (Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    have dRQ : Desingularization.LogRegularModels.Dominates Q R := (Cf.dom (hs l).1 (ha l).1 hw h cQ).2 pQ.1
    refine ⟨dominates_trans dRQ dQS, fun g => ?_⟩
    obtain ⟨S₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    have lRQ := isLogBlowupPoint_of_isMonomialSubmodule Lb C (hs l).1 (ha l).1 h cQ dRQ (by
      rw [span_mulIdeal (C.le_of_isCenterInBlowup h)]
      exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self H A.pp C (hs l).1 h).mul ((hY l).2.2.2.1.isMonomialSubmodule_span_of_blockChain H A.pp C (hs l).1 h g c₂))
    have gQ := (Lb.good A.pp (hs l).1 (ha l).1 hw h cQ g lRQ).1
    obtain ⟨S', cI, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have lQS := isLogBlowupPoint_of_isMonomialSubmodule Lb C (ha l).1 (hs' l).1 cQ h' dQS (by
      rw [span_mulIdeal (C.le_of_isCenterInBlowup cQ)]
      exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self H A.pp C (ha l).1 cQ).mul ((hZ l).2.2.2.isMonomialSubmodule_span_of_blockChain H A.pp C (ha l).1 cQ gQ cI))
    exact Lb.trans A.pp (hs l).1 h.1 g lRQ lQS
  · intro w hw e
    obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
    have t₁ := (hY l).2.2.1
    have t₂ := (hY l).2.2.2.1
    have st := (hZ l).2.2.2
    obtain ⟨R, r, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs₀.1
    obtain ⟨Rl, rl, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hs l).1
    obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hY l).1.1
    obtain ⟨S₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    obtain ⟨Q, cQ, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (ha l).1
    obtain ⟨T, cT, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hs₀'.1
    obtain ⟨U, cU, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hs' l).1
    obtain ⟨S', cI, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have e12 := (hY l).2.2.2.2.2.2.2.2 w hw ⟨e.2, e.1⟩ S₁ S₂ c₁ c₂
    subst e12
    have g := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hs₀.1 r e.2
    have gl := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H (hs l).1 rl e.1
    have dRl : Desingularization.LogRegularModels.Dominates S₁ Rl := dominates_of_hasCenter_of_le rl.2 c₂.2 (t₂ w R₀ C Rl S₁ rl gl c₂).2.1
    have eQ : Q = S₁ := eq_of_isPrincipalAt_pullback Cf (ha l).1 (hY l).2.1.1 hw cQ c₂
      ((Cf.pr_mul (hY l).2.1.1 (hs l).1 (hY l).2.1.1 c₂.1).2
        ⟨Cf.pr_up (hs l).1 (hY l).2.1.1 rl.1 c₂.1 dRl (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (hs l).1 rl.1), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (hY l).2.1.1 c₂.1⟩)
      ((Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)).2
    subst eQ
    have gQ : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) Q := (t₂.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H A.pp C (hs l).1 (hY l).2.1.1 rl gl c₂).1
    have hRQ : R ≤ Q := (t₁ w R₀ C R Q r g c₁).2.1
    have dQT : Desingularization.LogRegularModels.Dominates T Q := (Cf.dom (hY l).1.1 hs₀'.1 hw c₁ cT).2 ((P₀ T cT.1).2 l)
    have mR := M₀ R₀ R (C.le_of_isCenterInBlowup r) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isMonomialSubmodule_span_self H A.pp C hs₀.1 r) fun l' => by
      obtain ⟨S, c, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw (hY l').1.1
      exact (hY l').2.2.1.isMonomialSubmodule_span_of_blockChain H A.pp C hs₀.1 r g c
    have mQ := C.isMonomialSubmodule_span_of_le r.2 cQ.2 (C.le_of_isCenterInBlowup r) hRQ A.pp mR
    have mT := C.isMonomialSubmodule_span_of_le r.2 cT.2 (C.le_of_isCenterInBlowup r) (hRQ.trans dQT.1) A.pp mR
    have see : ModelBoundsTaylorNorm A.F (mulIdeal (s l) (B₂ l)) s₀' w := C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H (ha l).1 hs₀'.1 cQ gQ mQ
    have pS' := st.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C (ha l).1 hs₀'.1 cQ cI see
    have pU := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 cU.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 cU.1)
    have dS'U : Desingularization.LogRegularModels.Dominates U S' := (Cf.dom (hZ l).1.1 (hs' l).1 hw cI cU).2 pU.2
    have P1 : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X s₀') U := isPrincipalAt_of_isPrincipalSubmodule C cU.2 (C.le_of_isCenterInBlowup cU) (pS'.span_of_le dS'U.1)
    have pa : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X (mulIdeal (s l) (B₂ l))) T :=
      Cf.pr_up (ha l).1 hs₀'.1 cQ.1 cT.1 dQT (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    obtain ⟨-, -, B, d, -, hB, -, eq, -⟩ := st w R₀ C Q S' cQ gQ cI
    have eqB := (C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H (ha l).1 hs₀'.1 cQ cT dQT.1 gQ mQ).2.2 s₀' B hs₀'.1 hB mT
    have pI : IsPrincipalSubmodule T (span T (I' l R₀)) := by
      rw [span_pow, span_mul_span] at eq
      rw [← span_coe_span_of_le dQT.1, eq, span_coe_span_of_le dQT.1, ← span_mul_span, ← span_pow, eqB]
      exact ((isPrincipalSubmodule_of_isPrincipalAt C cT.2 (C.le_of_isCenterInBlowup cT) pa).pow d).mul (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hs₀'.1 cT)
    have pST : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X (mulIdeal (mulIdeal (s l) (B₂ l)) (I' l))) T :=
      (Cf.pr_mul hs₀'.1 (ha l).1 (hZ l).1.1 cT.1).2 ⟨pa, isPrincipalAt_of_isPrincipalSubmodule C cT.2 (C.le_of_isCenterInBlowup cT) pI⟩
    have eUT : U = T := eq_of_isPrincipalAt_pullback Cf (hs' l).1 hs₀'.1 hw cU cT pST P1
    subst eUT
    exact ⟨U, cU, cT⟩
end Desingularization.SemistableReduction.Cubes
