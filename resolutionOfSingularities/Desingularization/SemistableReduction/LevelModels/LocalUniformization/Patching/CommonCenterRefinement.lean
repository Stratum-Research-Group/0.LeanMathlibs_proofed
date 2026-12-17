import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialBlowupStep
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace MonomialSubmodule
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem isPrincipalAt_of_mem_normalizedBlowup (H : StandingHypotheses vk) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : R ∈ normalizedBlowup F.X s) : IsPrincipalAt (pullback F.X s) R :=
  (H.nv K j F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R h

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h : Dominates S R) (h' : Dominates T S) : Dominates T R :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem eq_of_isCenterOnModel_of_isPrincipalAt (Cf : CenterProperties vk) {s s' : IdealSheaf vk K} {w R S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnModel F s w R) (h' : IsCenterOnModel F s' w S) (p : IsPrincipalAt (pullback F.X s) S)
    (p' : IsPrincipalAt (pullback F.X s') R) : R = S :=
  le_antisymm ((Cf.dom hs hs' hw h h').2 p).1 ((Cf.dom hs' hs hw h' h).2 p').1

variable {w : SeminormPoint vk K} {R₀ : Subalgebra vk.integer K}
theorem isPrincipalSubmodule_of_isPrincipalAt (C : HasUniqueCenterIn F w R₀) {S} (c : w.HasCenter S) (h : R₀ ≤ S) {J} (p : IsPrincipalAt (pullback F.X J) S) :
    IsPrincipalSubmodule S (Submodule.span S (J R₀)) := by
  obtain ⟨g, e⟩ := p
  rw [C.pullback_eq_span c h] at e
  exact ⟨g, SetLike.coe_injective e⟩

theorem isPrincipalAt_of_isPrincipalSubmodule (C : HasUniqueCenterIn F w R₀) {S} (c : w.HasCenter S) (h : R₀ ≤ S) {J} (p : IsPrincipalSubmodule S (Submodule.span S (J R₀))) :
    IsPrincipalAt (pullback F.X J) S := by
  obtain ⟨g, e⟩ := p
  exact ⟨g, by rw [C.pullback_eq_span c h, e]; rfl⟩

theorem isPointOfLogBlowup_of_isMonomialSubmodule (Lb : LogBlowupProperties vk) (C : HasUniqueCenterIn F w R₀) {s s' R S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (h : IsCenterOnModel F s w R) (h' : IsCenterOnModel F s' w S) (d : Dominates S R)
    (m : IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (s' R₀))) : IsPointOfLogBlowup (pullback F.X F.π) R S := by
  obtain ⟨T, hT, e⟩ := m
  refine Lb.mono hs hs' C.tube h h' d hT ?_
  rw [C.pullback_eq_span h.2 (C.le_of_center h), e]
  show integralClosureIdeal R ((Submodule.span R T : Submodule R K) : Set K) = integralClosureIdeal R T
  simp only [integralClosureIdeal, Submodule.span_eq]

theorem maxTaylorCoeffNorm_eq_of_isCenterOnModel (Cf : CenterProperties vk) {s s' : IdealSheaf vk K} {S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnModel F s w S) (h' : IsCenterOnModel F s' w S) (J : IdealSheaf vk K) (n : ℕ) :
    maxTaylorCoeffNorm F s J n w = maxTaylorCoeffNorm F s' J n w := by
  unfold maxTaylorCoeffNorm; congr 1; ext t
  constructor
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs hw).unique hR h; exact ⟨R, h', p⟩
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs' hw).unique hR h'; exact ⟨R, h, p⟩

theorem supNormOnBall_eq_of_isCenterOnModel (Cf : CenterProperties vk) {s s' : IdealSheaf vk K} {S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnModel F s w S) (h' : IsCenterOnModel F s' w S) (J : IdealSheaf vk K) (r : ℝ) :
    supNormOnBall F s J r w = supNormOnBall F s' J r w := by
  unfold supNormOnBall; congr 1; ext t
  constructor
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs hw).unique hR h; exact ⟨R, h', p⟩
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs' hw).unique hR h'; exact ⟨R, h, p⟩

theorem isMonomialSubmodule_span_of_isCenterOnModel (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (C : HasUniqueCenterIn F w R₀) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : IsCenterOnModel F s w R) :
    IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (s R₀)) :=
  C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hs h.2 (C.le_of_center h) (C.isPrincipalSubmodule_span_of_isCenterInBlowup H hs h)

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

def mulProdList (s₀ : IdealSheaf vk K) : List (IdealSheaf vk K) → IdealSheaf vk K
  | [] => s₀
  | b :: l => idealMul (mulProdList s₀ l) b

theorem isStableIdeal_mulProdList (H : StandingHypotheses vk) (c : PresentationChain F F.X) {s₀} (h₀ : c.IsStableIdeal F.X s₀) :
    ∀ l : List (IdealSheaf vk K), (∀ b ∈ l, c.IsStableIdeal F.X b) → c.IsStableIdeal F.X (mulProdList s₀ l)
  | [], _ => h₀
  | b :: l, h => ((H.so _ _ F c).2 _ _ (isStableIdeal_mulProdList H c h₀ l fun b' hb' => h b' (by simp [hb']))
      (h b (by simp))).2.1

theorem isPrincipalAt_of_isPrincipalAt_mulProdList (H : StandingHypotheses vk) (Cf : CenterProperties vk) (c : PresentationChain F F.X) {s₀ m T} (hm : F.IsAdmissibleIdeal F.X m)
    (hT : T ∈ normalizedBlowup F.X m) (h₀ : c.IsStableIdeal F.X s₀) :
    ∀ l : List (IdealSheaf vk K), (∀ b ∈ l, c.IsStableIdeal F.X b) → IsPrincipalAt (pullback F.X (mulProdList s₀ l)) T →
      IsPrincipalAt (pullback F.X s₀) T ∧ ∀ b ∈ l, IsPrincipalAt (pullback F.X b) T
  | [], _, p => ⟨p, fun _ h => by simp at h⟩
  | b :: l, h, p => by
    have hl : ∀ b' ∈ l, c.IsStableIdeal F.X b' := fun b' hb' => h b' (by simp [hb'])
    have q := (Cf.pr_mul hm (isStableIdeal_mulProdList H c h₀ l hl).1 (h b (by simp)).1 hT).1 p
    have ih := isPrincipalAt_of_isPrincipalAt_mulProdList H Cf c hm hT h₀ l hl q.1
    refine ⟨ih.1, fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact q.2
    · exact ih.2 b' hb'

theorem isMonomialSubmodule_span_mulProdList {R₀ R : Subalgebra vk.integer K} (hR : R₀ ≤ R) {s₀}
    (m₀ : IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (s₀ R₀))) :
    ∀ l : List (IdealSheaf vk K), (∀ b ∈ l, IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (b R₀))) →
      IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (mulProdList s₀ l R₀))
  | [], _ => m₀
  | b :: l, h => by
    show IsMonomialSubmodule _ R (Submodule.span R (idealMul (mulProdList s₀ l) b R₀))
    rw [span_idealMul hR]
    exact (isMonomialSubmodule_span_mulProdList hR m₀ l fun b' hb' => h b' (by simp [hb'])).mul (h b (by simp))
end
end MonomialSubmodule
open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.MonomialSubmodule

theorem exists_isLogRefinement_isPrincipalAtCenter_of_boundsIdealAt (L : AlgebraicLemmas vk) (_D : LogOrderNumericalProperties vk) (Cf : CenterProperties vk) (Lb : LogBlowupProperties vk) :
    ∀ (A : LocalizedFrame vk) s J, A.IsStableIdeal s → A.IsStableIdeal J → ∃ s', A.IsStableIdeal s' ∧ IsLogRefinement A.F s s' ∧
      ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s J w → IsPrincipalAtCenter A.F s' J w := by
  intro A s J hs hJ
  have H := L.standing_hypotheses
  obtain ⟨I', V, hI', -, -, st⟩ := ValuationSpaceFamilies.StableBlowupConditions.exists_isMonomialBlowupStep H A.pp A.c hs hJ
  have hs' := ((H.so _ _ A.F A.c).2 s I' hs hI').2.1
  refine ⟨idealMul s I', hs', fun w hw R S h h' => ?_, fun w hw see => ?_⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 h'.1).1 (isPrincipalAt_of_mem_normalizedBlowup H hs'.1 h'.1)
    have d : Dominates S R := (Cf.dom hs.1 hs'.1 hw h h').2 p.1
    refine ⟨d, fun g => isPointOfLogBlowup_of_isMonomialSubmodule Lb C hs.1 hs'.1 h h' d ?_⟩
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hI'.1
    rw [span_idealMul (C.le_of_center h)]
    exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs.1 h).mul (st.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs.1 h g c₁)
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
    obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
    obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw hs'.1
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hI'.1
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 c.1).1 (isPrincipalAt_of_mem_normalizedBlowup H hs'.1 c.1)
    have le : S₁ ≤ S := ((Cf.dom hI'.1 hs'.1 hw c₁ c).2 p.2).1
    exact ⟨S, c, isPrincipalAt_of_isPrincipalSubmodule C c.2 (C.le_of_center c) ((st.isPrincipalSubmodule_of_modelBoundsIdealAt H C hs.1 hJ.1 r c₁ see).span_of_le le)⟩

theorem boundsIdealAt_trans (L : AlgebraicLemmas vk) (_D : LogOrderNumericalProperties vk) (_Cf : CenterProperties vk) (_Lb : LogBlowupProperties vk) :
    ∀ (A : LocalizedFrame vk) t s J, A.IsStableIdeal t → A.IsStableIdeal s → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt t s w → A.BoundsIdealAt s J w →
      A.BoundsIdealAt t J w := by
  intro A t s J ht hs hJ w hw h1 h2
  have H := L.standing_hypotheses
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
  obtain ⟨s₁, V₁, hs₁, -, -, st₁⟩ := ValuationSpaceFamilies.StableBlowupConditions.exists_isMonomialBlowupStep H A.pp A.c hs hJ
  obtain ⟨t₁, V₂, ht₁, -, -, u₁⟩ := ValuationSpaceFamilies.StableBlowupConditions.exists_isMonomialBlowupStep H A.pp A.c ht hs
  obtain ⟨t₂, V₃, ht₂, -, -, u₂⟩ := ValuationSpaceFamilies.StableBlowupConditions.exists_isMonomialBlowupStep H A.pp A.c ht hs₁
  obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hs₁.1
  have e1 := ValuationSpaceFamilies.StableBlowupConditions.modelBoundsIdealAt_trans_of_isMonomialSubmodule H A.pp u₁ C ht.1 hs.1 ht₁.1 hs₁.1 h1 r
    (st₁.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs.1 r (C.good_pullback H hs.1 r h2) c₁)
  exact ValuationSpaceFamilies.StableBlowupConditions.modelBoundsIdealAt_trans_of_isMonomialSubmodule H A.pp u₂ C ht.1 hs₁.1 ht₂.1 hJ.1 e1 c₁
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 c₁.2 (C.le_of_center c₁) (st₁.isPrincipalSubmodule_of_modelBoundsIdealAt H C hs.1 hJ.1 r c₁ h2))

theorem maxTaylorCoeffNorm_eq_and_supNormOnBall_eq_of_equivalentAt (L : AlgebraicLemmas vk) (_D : LogOrderNumericalProperties vk) (Cf : CenterProperties vk) (Lb : LogBlowupProperties vk) :
    ∀ (A : LocalizedFrame vk) s s' J, A.IsStableIdeal s → A.IsStableIdeal s' → A.F.IsAdmissibleIdeal A.variety J → ∀ w ∈ A.F.tube A.variety, A.EquivalentAt s s' w →
      (∀ n, maxTaylorCoeffNorm A.F s' J n w = maxTaylorCoeffNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s' J r w = supNormOnBall A.F s J r w := by
  intro A s s' J hs hs' hJ w hw e
  have H := L.standing_hypotheses
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, y⟩ := exists_isMonomialBlowupStep_centers_eq H A.pp A.c hs hs'
  obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨R', r', -⟩ := existsUnique_isCenterInBlowup H hw hs'.1
  obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw b₁.1
  obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw b₂.1
  obtain rfl := y w hw e S₁ S₂ c₁ c₂
  have g := C.good_pullback H hs.1 r e.1
  have g' := C.good_pullback H hs'.1 r' e.2
  have l₁ := isPointOfLogBlowup_of_isMonomialSubmodule Lb C hs.1 b₁.1 r c₁ (dominates_of_le r.2 c₁.2 (t₁ w R₀ C R S₁ r g c₁).2.1) (t₁.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs.1 r g c₁)
  have l₂ := isPointOfLogBlowup_of_isMonomialSubmodule Lb C hs'.1 b₂.1 r' c₂ (dominates_of_le r'.2 c₂.2 (t₂ w R₀ C R' S₁ r' g' c₂).2.1)
    (t₂.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs'.1 r' g' c₂)
  have G₁ := (Lb.good A.pp hs.1 b₁.1 hw r c₁ g l₁).2.2 J hJ
  have G₂ := (Lb.good A.pp hs'.1 b₂.1 hw r' c₂ g' l₂).2.2 J hJ
  refine ⟨fun n => ?_, fun x h0 h1 => ?_⟩
  · rw [← G₂.1 n, ← G₁.1 n, maxTaylorCoeffNorm_eq_of_isCenterOnModel Cf b₂.1 b₁.1 hw c₂ c₁]
  · rw [← G₂.2 x h0 h1, ← G₁.2 x h0 h1, supNormOnBall_eq_of_isCenterOnModel Cf b₂.1 b₁.1 hw c₂ c₁]

theorem exists_stable_refinements_with_common_center (L : AlgebraicLemmas vk) (_D : LogOrderNumericalProperties vk) (Cf : CenterProperties vk) (Lb : LogBlowupProperties vk) :
    ∀ (A : LocalizedFrame vk) (n : ℕ) s₀ (s : Fin n → IdealSheaf vk A.K), A.IsStableIdeal s₀ → (∀ l, A.IsStableIdeal (s l)) →
    ∃ (s₀' : IdealSheaf vk A.K) (s' : Fin n → IdealSheaf vk A.K), A.IsStableIdeal s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStableIdeal (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.variety, A.EquivalentAt (s l) s₀ w → ∃ R, IsCenterOnModel A.F (s' l) w R ∧ IsCenterOnModel A.F s₀' w R := by
  intro A n s₀ s hs₀ hs
  have H := L.standing_hypotheses
  have Y := fun l => exists_isMonomialBlowupStep_centers_eq H A.pp A.c hs₀ (hs l)
  choose B₁ B₂ A₁ A₂ V₁ V₂ hY using Y
  obtain ⟨s₀', hs₀', P₀, M₀⟩ : ∃ s₀', A.IsStableIdeal s₀' ∧ (∀ T, T ∈ normalizedBlowup A.F.X s₀' → IsPrincipalAt (pullback A.F.X s₀) T ∧
      ∀ l, IsPrincipalAt (pullback A.F.X (B₁ l)) T) ∧ ∀ (R₀ R : Subalgebra vk.integer A.K), R₀ ≤ R →
      IsMonomialSubmodule (pullback A.F.X A.F.π) R (Submodule.span R (s₀ R₀)) → (∀ l, IsMonomialSubmodule (pullback A.F.X A.F.π) R (Submodule.span R (B₁ l R₀))) →
      IsMonomialSubmodule (pullback A.F.X A.F.π) R (Submodule.span R (s₀' R₀)) := by
    have hl : ∀ b ∈ List.ofFn B₁, A.IsStableIdeal b := by
      intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact (hY i).1
    have st := isStableIdeal_mulProdList H A.c hs₀ _ hl
    refine ⟨mulProdList s₀ (List.ofFn B₁), st, fun T hT => ?_, fun R₀ R h m₀ m => isMonomialSubmodule_span_mulProdList h m₀ _ ?_⟩
    · have := isPrincipalAt_of_isPrincipalAt_mulProdList H Cf A.c st.1 hT hs₀ _ hl (isPrincipalAt_of_mem_normalizedBlowup H st.1 hT)
      exact ⟨this.1, fun l => this.2 _ (by simp)⟩
    · intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact m i
  have ha : ∀ l, A.IsStableIdeal (idealMul (s l) (B₂ l)) := fun l => ((H.so _ _ A.F A.c).2 _ _ (hs l) (hY l).2.1).2.1
  have Z := fun l => ValuationSpaceFamilies.StableBlowupConditions.exists_isMonomialBlowupStep H A.pp A.c (ha l) hs₀'
  choose I' W hZ using Z
  have hs' : ∀ l, A.IsStableIdeal (idealMul (idealMul (s l) (B₂ l)) (I' l)) := fun l =>
    ((H.so _ _ A.F A.c).2 _ _ (ha l) (hZ l).1).2.1
  refine ⟨s₀', fun l => idealMul (idealMul (s l) (B₂ l)) (I' l), hs₀', fun w hw R T h h' => ?_, fun l => ⟨hs' l, ?_, ?_⟩⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
    have d : Dominates T R := (Cf.dom hs₀.1 hs₀'.1 hw h h').2 (P₀ T h'.1).1
    refine ⟨d, fun g => isPointOfLogBlowup_of_isMonomialSubmodule Lb C hs₀.1 hs₀'.1 h h' d (M₀ R₀ R (C.le_of_center h) (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs₀.1 h) fun l => ?_)⟩
    obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).1.1
    exact (hY l).2.2.1.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs₀.1 h g c
  · intro w hw R S h h'
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
    obtain ⟨Q, cQ, -⟩ := existsUnique_isCenterInBlowup H hw (ha l).1
    have pS := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 h'.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 h'.1)
    have dQS : Dominates S Q := (Cf.dom (ha l).1 (hs' l).1 hw cQ h').2 pS.1
    have pQ := (Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    have dRQ : Dominates Q R := (Cf.dom (hs l).1 (ha l).1 hw h cQ).2 pQ.1
    refine ⟨dominates_trans dRQ dQS, fun g => ?_⟩
    obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    have lRQ := isPointOfLogBlowup_of_isMonomialSubmodule Lb C (hs l).1 (ha l).1 h cQ dRQ (by
      rw [span_idealMul (C.le_of_center h)]
      exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C (hs l).1 h).mul ((hY l).2.2.2.1.isMonomialSubmodule_of_isCenterInBlowup H A.pp C (hs l).1 h g c₂))
    have gQ := (Lb.good A.pp (hs l).1 (ha l).1 hw h cQ g lRQ).1
    obtain ⟨S', cI, -⟩ := existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have lQS := isPointOfLogBlowup_of_isMonomialSubmodule Lb C (ha l).1 (hs' l).1 cQ h' dQS (by
      rw [span_idealMul (C.le_of_center cQ)]
      exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C (ha l).1 cQ).mul ((hZ l).2.2.2.isMonomialSubmodule_of_isCenterInBlowup H A.pp C (ha l).1 cQ gQ cI))
    exact Lb.trans A.pp (hs l).1 h.1 g lRQ lQS
  · intro w hw e
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
    have t₁ := (hY l).2.2.1
    have t₂ := (hY l).2.2.2.1
    have st := (hZ l).2.2.2
    obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs₀.1
    obtain ⟨Rl, rl, -⟩ := existsUnique_isCenterInBlowup H hw (hs l).1
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).1.1
    obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    obtain ⟨Q, cQ, -⟩ := existsUnique_isCenterInBlowup H hw (ha l).1
    obtain ⟨T, cT, -⟩ := existsUnique_isCenterInBlowup H hw hs₀'.1
    obtain ⟨U, cU, -⟩ := existsUnique_isCenterInBlowup H hw (hs' l).1
    obtain ⟨S', cI, -⟩ := existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have e12 := (hY l).2.2.2.2.2.2.2.2 w hw ⟨e.2, e.1⟩ S₁ S₂ c₁ c₂
    subst e12
    have g := C.good_pullback H hs₀.1 r e.2
    have gl := C.good_pullback H (hs l).1 rl e.1
    have dRl : Dominates S₁ Rl := dominates_of_le rl.2 c₂.2 (t₂ w R₀ C Rl S₁ rl gl c₂).2.1
    have eQ : Q = S₁ := eq_of_isCenterOnModel_of_isPrincipalAt Cf (ha l).1 (hY l).2.1.1 hw cQ c₂
      ((Cf.pr_mul (hY l).2.1.1 (hs l).1 (hY l).2.1.1 c₂.1).2
        ⟨Cf.pr_up (hs l).1 (hY l).2.1.1 rl.1 c₂.1 dRl (isPrincipalAt_of_mem_normalizedBlowup H (hs l).1 rl.1), isPrincipalAt_of_mem_normalizedBlowup H (hY l).2.1.1 c₂.1⟩)
      ((Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)).2
    subst eQ
    have gQ : HasLogCoordinates (pullback A.F.X A.F.π) Q := (t₂.hasLogCoordinates_and_modelBoundsIdealAt_iff H A.pp C (hs l).1 (hY l).2.1.1 rl gl c₂).1
    have hRQ : R ≤ Q := (t₁ w R₀ C R Q r g c₁).2.1
    have dQT : Dominates T Q := (Cf.dom (hY l).1.1 hs₀'.1 hw c₁ cT).2 ((P₀ T cT.1).2 l)
    have mR := M₀ R₀ R (C.le_of_center r) (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs₀.1 r) fun l' => by
      obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw (hY l').1.1
      exact (hY l').2.2.1.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hs₀.1 r g c
    have mQ := C.isMonomialSubmodule_span_of_le r.2 cQ.2 (C.le_of_center r) hRQ A.pp mR
    have mT := C.isMonomialSubmodule_span_of_le r.2 cT.2 (C.le_of_center r) (hRQ.trans dQT.1) A.pp mR
    have see : ModelBoundsIdealAt A.F (idealMul (s l) (B₂ l)) s₀' w := C.modelBoundsIdealAt_of_isMonomialSubmodule H (ha l).1 hs₀'.1 cQ gQ mQ
    have pS' := st.isPrincipalSubmodule_of_modelBoundsIdealAt H C (ha l).1 hs₀'.1 cQ cI see
    have pU := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 cU.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 cU.1)
    have dS'U : Dominates U S' := (Cf.dom (hZ l).1.1 (hs' l).1 hw cI cU).2 pU.2
    have P1 : IsPrincipalAt (pullback A.F.X s₀') U := isPrincipalAt_of_isPrincipalSubmodule C cU.2 (C.le_of_center cU) (pS'.span_of_le dS'U.1)
    have pa : IsPrincipalAt (pullback A.F.X (idealMul (s l) (B₂ l))) T :=
      Cf.pr_up (ha l).1 hs₀'.1 cQ.1 cT.1 dQT (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    obtain ⟨-, -, B, d, -, hB, -, eq, -⟩ := st w R₀ C Q S' cQ gQ cI
    have eqB := (C.hasLogCoordinates_of_le_of_isMonomialSubmodule H (ha l).1 hs₀'.1 cQ cT dQT.1 gQ mQ).2.2 s₀' B hs₀'.1 hB mT
    have pI : IsPrincipalSubmodule T (Submodule.span T (I' l R₀)) := by
      rw [span_pow, span_mul_span] at eq
      rw [← span_span_of_le dQT.1, eq, span_span_of_le dQT.1, ← span_mul_span, ← span_pow, eqB]
      exact ((isPrincipalSubmodule_of_isPrincipalAt C cT.2 (C.le_of_center cT) pa).pow d).mul (C.isPrincipalSubmodule_span_of_isCenterInBlowup H hs₀'.1 cT)
    have pST : IsPrincipalAt (pullback A.F.X (idealMul (idealMul (s l) (B₂ l)) (I' l))) T :=
      (Cf.pr_mul hs₀'.1 (ha l).1 (hZ l).1.1 cT.1).2 ⟨pa, isPrincipalAt_of_isPrincipalSubmodule C cT.2 (C.le_of_center cT) pI⟩
    have eUT : U = T := eq_of_isCenterOnModel_of_isPrincipalAt Cf (hs' l).1 hs₀'.1 hw cU cT pST P1
    subst eUT
    exact ⟨U, cU, cT⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
