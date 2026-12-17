import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}
variable {w : SeminormPoint vk K} {R₀ : Subalgebra vk.integer K}

def powMulUniformizerPow (F : EquivariantVarietyWithBoundary vk K j) (a : IdealSheaf vk K) (N U : ℕ) : IdealSheaf vk K := idealMul (idealPow a N) (idealPow F.π U)

theorem isStableIdeal_powMulUniformizerPow (H : StandingHypotheses vk) (c : PresentationChain F F.X) {a} (ha : c.IsStableIdeal F.X a) (N U : ℕ) : c.IsStableIdeal F.X (powMulUniformizerPow F a N U) :=
  let s := H.so K j F c
  (s.2 _ _ ((s.2 _ _ ha ha).2.2 N) ((s.2 _ _ s.1 s.1).2.2 U)).2.1

theorem HasUniqueCenterIn.isPrincipalSubmodule_boundaryIdeal (hπ : BoundaryIdealIsPrincipal F) (C : HasUniqueCenterIn F w R₀) {S} (h : R₀ ≤ S) : IsPrincipalSubmodule S (Submodule.span S (F.π R₀)) := by
  obtain ⟨g, e⟩ := hπ R₀ C.mem
  exact ⟨g, by rw [e, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le h]⟩

theorem HasUniqueCenterIn.isPrincipalSubmodule_powMulUniformizerPow (hπ : BoundaryIdealIsPrincipal F) (C : HasUniqueCenterIn F w R₀) {S a} (h : R₀ ≤ S) (p : IsPrincipalSubmodule S (Submodule.span S (a R₀))) (N U : ℕ) :
    IsPrincipalSubmodule S (Submodule.span S (powMulUniformizerPow F a N U R₀)) := by
  rw [powMulUniformizerPow, span_idealMul h, span_idealPow h, span_idealPow h]; exact (p.pow N).mul ((C.isPrincipalSubmodule_boundaryIdeal hπ h).pow U)

theorem exists_isStableIdeal_powMulUniformizerPow_le (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (c : PresentationChain F F.X) {I a b} (hI : c.IsStableIdeal F.X I) (ha : c.IsStableIdeal F.X a)
    (hb : c.IsStableIdeal F.X b) (N U U' : ℕ) :
    ∃ P, c.IsStableIdeal F.X P ∧ ∀ w ∈ F.normalizedTube, ∀ R₀, HasUniqueCenterIn F w R₀ → ModelBoundsIdealAt F I a w → ModelBoundsIdealAt F I b w → ∀ S, IsCenterInBlowup F P w S →
      HasLogCoordinates (pullback F.X F.π) S ∧ BoundsSameAdmissibleIdeals F I P w ∧ ∀ S', w.HasCenter S' → S ≤ S' →
        IsPrincipalSubmodule S' (Submodule.span S' (powMulUniformizerPow F a N U' R₀)) ∧ IsPrincipalSubmodule S' (Submodule.span S' (powMulUniformizerPow F b N U R₀)) ∧
        (idealNorm F.X a w ^ N * Real.exp (-1) ^ U' ≤ idealNorm F.X b w ^ N * Real.exp (-1) ^ U * Real.exp (-1) →
          Submodule.span S' (powMulUniformizerPow F a N U' R₀) ≤ Submodule.span S' (powMulUniformizerPow F b N U R₀) * Submodule.span S' (F.π R₀)) := by
  have so := H.so K j F c
  have hα := isStableIdeal_powMulUniformizerPow H c ha N U'
  have hβ := (so.2 _ _ (isStableIdeal_powMulUniformizerPow H c hb N U) so.1).2.1
  obtain ⟨P, hP, p⟩ := exists_isStableIdeal_isPrincipalSubmodule H hπ c hI ha hb (so.2 _ _ hα hβ).1 fun w R₀ S C cS h pa pb => by
    rw [span_idealAdd h]
    refine (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hα.1 cS h (C.isPrincipalSubmodule_powMulUniformizerPow hπ h pa _ _)).sup (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hβ.1 cS h ?_)
    rw [span_idealMul h]; exact (C.isPrincipalSubmodule_powMulUniformizerPow hπ h pb _ _).mul (C.isPrincipalSubmodule_boundaryIdeal hπ h)
  refine ⟨P, hP, fun w hw R₀ C sa sb S cS => ?_⟩
  obtain ⟨g, s, pa, pb, pl⟩ := p w R₀ C sa sb S cS
  refine ⟨g, s, fun S' c' le => ?_⟩
  have h := (C.le_of_center cS).trans le
  refine ⟨C.isPrincipalSubmodule_powMulUniformizerPow hπ h (pa.span_of_le le) _ _, C.isPrincipalSubmodule_powMulUniformizerPow hπ h (pb.span_of_le le) _ _, fun n => ?_⟩
  obtain ⟨f, f1, f2, f3⟩ := C.exists_generator_eq_idealNorm H ha.1 c' h (pa.span_of_le le)
  obtain ⟨d, d1, d2, d3⟩ := C.exists_generator_eq_idealNorm H hb.1 c' h (pb.span_of_le le)
  obtain ⟨q, q1, q2, q3⟩ := C.exists_generator_eq_idealNorm H so.1.1 c' h (C.isPrincipalSubmodule_boundaryIdeal hπ h)
  rw [hw.2] at q2
  have pl' := pl.span_of_le le
  rw [span_idealAdd h, span_idealMul h (powMulUniformizerPow F b N U)] at pl'
  have e1 : w.v (f ^ N * q ^ U') = idealNorm F.X a w ^ N * Real.exp (-1) ^ U' := by
    rw [w.mul _ (c'.1 (pow_mem f1 _)) _ (c'.1 (pow_mem q1 _)), toFun_pow (c'.1 f1), toFun_pow (c'.1 q1), f2, q2]
  have e2 : w.v (d ^ N * q ^ U * q) = idealNorm F.X b w ^ N * Real.exp (-1) ^ U * Real.exp (-1) := by
    rw [w.mul _ (c'.1 (mul_mem (pow_mem d1 _) (pow_mem q1 _))) _ (c'.1 q1),
      w.mul _ (c'.1 (pow_mem d1 _)) _ (c'.1 (pow_mem q1 _)), toFun_pow (c'.1 d1), toFun_pow (c'.1 q1), d2, q2]
  have pos := (C.exists_toFun_eq_idealNorm_and_le H hb.1).2.1
  refine le_of_toFun_le c' (mul_mem (pow_mem f1 N) (pow_mem q1 U')) (mul_mem (mul_mem (pow_mem d1 N) (pow_mem q1 U)) q1)
    ?_ ?_ pl' (by rw [e2]; positivity) (by rw [e1, e2]; exact n)
  · rw [powMulUniformizerPow, span_idealMul h, span_idealPow h, span_idealPow h, f3, q3, span_pow, span_pow, span_mul_span]; simp
  · rw [powMulUniformizerPow, span_idealMul h, span_idealPow h, span_idealPow h, d3, q3, span_pow, span_pow, span_mul_span, span_mul_span]; simp

theorem pointwiseGluing_of_standingHypotheses (H : StandingHypotheses vk) : PointwiseGluing vk := by
  intro K _ _ j F c a b I₁ I₂ x y hπ ha hb h₁ h₂ hx hxy
  have so := H.so K j F c
  obtain ⟨N, U, U', n1, n2⟩ := exists_pow_exp_neg_one_bounds hx hxy
  obtain ⟨P₁, p₁, s₁⟩ := exists_isStableIdeal_powMulUniformizerPow_le H hπ c h₁ ha hb N U U'
  obtain ⟨P₂, p₂, s₂⟩ := exists_isStableIdeal_powMulUniformizerPow_le H hπ c h₂ hb ha N U' U
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, yy⟩ := exists_isMonomialBlowupStep_centers_eq H hπ c p₁ p₂
  obtain ⟨M₁, m₁⟩ := H.pp K j F B₁ b₁.1
  obtain ⟨M₂, m₂⟩ := H.pp K j F B₂ b₂.1
  have hα := (so.2 _ _ (isStableIdeal_powMulUniformizerPow H c ha N U') ha).2.2 (max M₁ M₂)
  have hβ := (so.2 _ _ (isStableIdeal_powMulUniformizerPow H c hb N U) ha).2.2 (max M₁ M₂)
  have hI := (so.2 _ _ (so.2 _ _ b₁ hβ).2.1 (so.2 _ _ b₂ hα).2.1).1
  refine ⟨_, hI, fun w hw => ?_⟩
  intro lo hi hlo hhi hpe
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw.1
  obtain ⟨S, cS, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
  obtain ⟨R₁, r₁, -⟩ := existsUnique_isCenterInBlowup H C.tube p₁.1
  obtain ⟨R₂, r₂, -⟩ := existsUnique_isCenterInBlowup H C.tube p₂.1
  obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H C.tube b₁.1
  obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H C.tube b₂.1
  have e := fun (S : Subalgebra vk.integer K) (h : R₀ ≤ S) => (span_idealAdd h (idealMul B₁ (idealPow (powMulUniformizerPow F b N U) (max M₁ M₂)))
    (idealMul B₂ (idealPow (powMulUniformizerPow F a N U') (max M₁ M₂)))).trans (congrArg₂ (· ⊔ ·) (span_idealMul h _ _) (span_idealMul h _ _))
  have pa := (C.exists_toFun_eq_idealNorm_and_le H ha.1).2.1
  have pb := (C.exists_toFun_eq_idealNorm_and_le H hb.1).2.1
  have fin : ∀ {I₁ P₁ B₁ I}, F.IsAdmissibleIdeal F.X I₁ → F.IsAdmissibleIdeal F.X I → ModelBoundsIdealAt F I₁ a w → BoundsSameAdmissibleIdeals F I₁ P₁ w → BoundsSameAdmissibleIdeals F P₁ B₁ w → BoundsSameAdmissibleIdeals F B₁ I w →
      PointwiseEquivalent F I I₁ w := fun q qI s u v z =>
    let t := pointwiseEquivalent_of_seeEquivalent H hπ C q qI ha.1 s fun J hJ => (u J hJ).trans ((v J hJ).trans (z J hJ)); ⟨t.2, t.1⟩
  have ep := Real.exp_pos (-1)
  by_cases l : lo <;> by_cases h : hi
  · obtain ⟨g₁, u₁, z₁⟩ := s₁ w hw R₀ C (hlo l).1 (hlo l).2 R₁ r₁
    obtain ⟨g₂, u₂, -⟩ := s₂ w hw R₀ C (hhi h).2 (hhi h).1 R₂ r₂
    have sm := seeEquivalent_of_pointwiseEquivalent H hπ c h₁ h₂ C (hpe l h)
    obtain rfl := yy w C.tube (pointwiseEquivalent_of_seeEquivalent H hπ C p₁.1 p₂.1 ha.1 ((u₁ a ha.1).1 (hlo l).1)
      fun J hJ => (u₁ J hJ).symm.trans ((sm J hJ).trans (u₂ J hJ))) _ _ c₁ c₂
    obtain ⟨g, v₁⟩ := t₁.hasLogCoordinates_and_modelBoundsIdealAt_iff H hπ C p₁.1 b₁.1 r₁ g₁ c₁
    obtain ⟨-, v₂⟩ := t₂.hasLogCoordinates_and_modelBoundsIdealAt_iff H hπ C p₂.1 b₂.1 r₂ g₂ c₂
    obtain ⟨qα, qβ, -⟩ := z₁ S₁ c₁.2 (t₁ w R₀ C _ _ r₁ g₁ c₁).2.1
    have le0 := C.le_of_center c₁
    have le : S₁ ≤ S := by
      rcases le_total (idealNorm F.X B₂ w * idealNorm F.X (idealPow (powMulUniformizerPow F a N U') (max M₁ M₂)) w)
        (idealNorm F.X B₁ w * idealNorm F.X (idealPow (powMulUniformizerPow F b N U) (max M₁ M₂)) w) with n | n
      · exact C.le_of_span_eq_sup_of_idealNorm_le H b₁.1 hβ.1 b₂.1 hα.1 hI.1 cS c₁ (e S (C.le_of_center cS)) n
      · exact C.le_of_span_eq_sup_of_idealNorm_le H b₂.1 hα.1 b₁.1 hβ.1 hI.1 cS c₂ ((e S (C.le_of_center cS)).trans (sup_comm _ _)) n
    have m := (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ (so.2 _ _ b₁ hβ).2.1.1 c₁.2 le0 (by
        rw [span_idealMul le0, span_idealPow le0]; exact (C.isPrincipalSubmodule_span_of_isCenterInBlowup H b₁.1 c₁).mul (qβ.pow _))).sup
      (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ (so.2 _ _ b₂ hα).2.1.1 c₁.2 le0 (by
        rw [span_idealMul le0, span_idealPow le0]; exact (C.isPrincipalSubmodule_span_of_isCenterInBlowup H b₂.1 c₂).mul (qα.pow _)))
    rw [← span_idealAdd le0] at m
    exact ⟨fun _ => fin h₁.1 hI.1 (hlo l).1 u₁ v₁ (C.hasLogCoordinates_of_le_of_isMonomialSubmodule H b₁.1 hI.1 c₁ cS le g m).2.1,
      fun _ => fin h₂.1 hI.1 (hhi h).1 u₂ v₂ (C.hasLogCoordinates_of_le_of_isMonomialSubmodule H b₂.1 hI.1 c₂ cS le g m).2.1⟩
  · obtain ⟨g₁, u₁, z₁⟩ := s₁ w hw R₀ C (hlo l).1 (hlo l).2 R₁ r₁
    obtain ⟨g, v₁⟩ := t₁.hasLogCoordinates_and_modelBoundsIdealAt_iff H hπ C p₁.1 b₁.1 r₁ g₁ c₁
    obtain ⟨-, qβ, z⟩ := z₁ S₁ c₁.2 (t₁ w R₀ C _ _ r₁ g₁ c₁).2.1
    refine ⟨fun _ => fin h₁.1 hI.1 (hlo l).1 u₁ v₁ (C.hasLogCoordinates_and_seeEquivalent_of_span_eq_sup H hπ b₁.1 hβ.1 b₂.1 hα.1 hI.1 cS c₁ g
      (m₁ _ (le_max_left _ _) _ C.mem) e qβ (z ?_)).2, fun h' => (h h').elim⟩
    have : idealNorm F.X a w ^ N ≤ (x * idealNorm F.X b w) ^ N := pow_le_pow_left₀ pa.le (not_le.1 h).le N
    calc _ ≤ (x * idealNorm F.X b w) ^ N * Real.exp (-1) ^ U' := by gcongr
      _ = idealNorm F.X b w ^ N * (x ^ N * Real.exp (-1) ^ U') := by ring
      _ ≤ idealNorm F.X b w ^ N * (Real.exp (-1) ^ U * Real.exp (-1)) := by gcongr
      _ = _ := by ring
  · obtain ⟨g₂, u₂, z₂⟩ := s₂ w hw R₀ C (hhi h).2 (hhi h).1 R₂ r₂
    obtain ⟨g, v₂⟩ := t₂.hasLogCoordinates_and_modelBoundsIdealAt_iff H hπ C p₂.1 b₂.1 r₂ g₂ c₂
    obtain ⟨-, qα, z⟩ := z₂ S₂ c₂.2 (t₂ w R₀ C _ _ r₂ g₂ c₂).2.1
    refine ⟨fun l' => (l l').elim, fun _ => fin h₂.1 hI.1 (hhi h).1 u₂ v₂ (C.hasLogCoordinates_and_seeEquivalent_of_span_eq_sup H hπ b₂.1 hα.1 b₁.1 hβ.1 hI.1 cS c₂ g
      (m₂ _ (le_max_right _ _) _ C.mem) (fun S h => (e S h).trans (sup_comm _ _)) qα (z ?_)).2⟩
    have hy := hx.trans hxy
    have : (y * idealNorm F.X b w) ^ N ≤ idealNorm F.X a w ^ N := pow_le_pow_left₀ (by positivity) (not_le.1 l).le N
    calc _ ≤ idealNorm F.X b w ^ N * (y ^ N * Real.exp (-1) ^ U' * Real.exp (-1)) := by gcongr
      _ = (y * idealNorm F.X b w) ^ N * Real.exp (-1) ^ U' * Real.exp (-1) := by ring
      _ ≤ _ := by gcongr
  · exact ⟨fun l' => (l l').elim, fun h' => (h h').elim⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
