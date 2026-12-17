import Desingularization.SemistableReduction.Patching.GlueIdealsAcrossOverlap
import Desingularization.FunctorialResolution.BlockChains.Patching.BoundsSameQIdeals
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {a} (ha : c.IsStable F.X a) (N U : ℕ) : c.IsStable F.X (powMulPowUniformizer F a N U) :=
  let s := H.so K j F c
  (s.2 _ _ ((s.2 _ _ ha ha).2.2 N) ((s.2 _ _ s.1 s.1).2.2 U)).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isStable_span_powMulPowUniformizer_le_mul (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {I a b} (hI : c.IsStable F.X I) (ha : c.IsStable F.X a)
    (hb : c.IsStable F.X b) (N U U' : ℕ) :
    ∃ P, c.IsStable F.X P ∧ ∀ w ∈ F.link, ∀ R₀, IsUniqueCenterInTube F w R₀ → ModelBoundsTaylorNorm F I a w → ModelBoundsTaylorNorm F I b w → ∀ S, IsNormalizedBlowupCenterChart F P w S →
      Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ BoundsSameQIdeals F I P w ∧ ∀ S', w.HasCenter S' → S ≤ S' →
        IsPrincipalSubmodule S' (span S' (powMulPowUniformizer F a N U' R₀)) ∧ IsPrincipalSubmodule S' (span S' (powMulPowUniformizer F b N U R₀)) ∧
        (Desingularization.LogRegularModels.idealNorm F.X a w ^ N * Real.exp (-1) ^ U' ≤ Desingularization.LogRegularModels.idealNorm F.X b w ^ N * Real.exp (-1) ^ U * Real.exp (-1) →
          span S' (powMulPowUniformizer F a N U' R₀) ≤ span S' (powMulPowUniformizer F b N U R₀) * span S' (F.π R₀)) := by
  have so := H.so K j F c
  have hα := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer H c ha N U'
  have hβ := (so.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer H c hb N U) so.1).2.1
  obtain ⟨P, hP, p⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isStable_isPrincipalSubmodule_of_isMonomialSubmodule H hπ c hI ha hb (so.2 _ _ hα hβ).1 fun w R₀ S C cS h pa pb => by
    rw [span_addIdeal h]
    refine (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hα.1 cS h (C.isPrincipalSubmodule_span_powMulPowUniformizer hπ h pa _ _)).sup (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hβ.1 cS h ?_)
    rw [span_mulIdeal h]; exact (C.isPrincipalSubmodule_span_powMulPowUniformizer hπ h pb _ _).mul (C.isPrincipalSubmodule_span_boundaryIdeal hπ h)
  refine ⟨P, hP, fun w hw R₀ C sa sb S cS => ?_⟩
  obtain ⟨g, s, pa, pb, pl⟩ := p w R₀ C sa sb S cS
  refine ⟨g, s, fun S' c' le => ?_⟩
  have h := (C.le_of_isCenterInBlowup cS).trans le
  refine ⟨C.isPrincipalSubmodule_span_powMulPowUniformizer hπ h (pa.span_of_le le) _ _, C.isPrincipalSubmodule_span_powMulPowUniformizer hπ h (pb.span_of_le le) _ _, fun n => ?_⟩
  obtain ⟨f, f1, f2, f3⟩ := C.exists_generator_toFun_eq_idealNorm_of_blockChain H ha.1 c' h (pa.span_of_le le)
  obtain ⟨d, d1, d2, d3⟩ := C.exists_generator_toFun_eq_idealNorm_of_blockChain H hb.1 c' h (pb.span_of_le le)
  obtain ⟨q, q1, q2, q3⟩ := C.exists_generator_toFun_eq_idealNorm_of_blockChain H so.1.1 c' h (C.isPrincipalSubmodule_span_boundaryIdeal hπ h)
  rw [hw.2] at q2
  have pl' := pl.span_of_le le
  rw [span_addIdeal h, span_mulIdeal h (powMulPowUniformizer F b N U)] at pl'
  have e1 : w.v (f ^ N * q ^ U') = Desingularization.LogRegularModels.idealNorm F.X a w ^ N * Real.exp (-1) ^ U' := by
    rw [w.mul _ (c'.1 (pow_mem f1 _)) _ (c'.1 (pow_mem q1 _)), toFun_pow (c'.1 f1), toFun_pow (c'.1 q1), f2, q2]
  have e2 : w.v (d ^ N * q ^ U * q) = Desingularization.LogRegularModels.idealNorm F.X b w ^ N * Real.exp (-1) ^ U * Real.exp (-1) := by
    rw [w.mul _ (c'.1 (mul_mem (pow_mem d1 _) (pow_mem q1 _))) _ (c'.1 q1),
      w.mul _ (c'.1 (pow_mem d1 _)) _ (c'.1 (pow_mem q1 _)), toFun_pow (c'.1 d1), toFun_pow (c'.1 q1), d2, q2]
  have pos := (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hb.1).2.1
  refine le_of_toFun_le_of_isPrincipalSubmodule_sup c' (mul_mem (pow_mem f1 N) (pow_mem q1 U')) (mul_mem (mul_mem (pow_mem d1 N) (pow_mem q1 U)) q1)
    ?_ ?_ pl' (by rw [e2]; positivity) (by rw [e1, e2]; exact n)
  · rw [powMulPowUniformizer, span_mulIdeal h, span_powIdeal h, span_powIdeal h, f3, q3, span_pow, span_pow, span_mul_span]; simp
  · rw [powMulPowUniformizer, span_mulIdeal h, span_powIdeal h, span_powIdeal h, d3, q3, span_pow, span_pow, span_mul_span, span_mul_span]; simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.glueIdealsAcrossOverlap (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.GlueIdealsAcrossOverlap k := by
  intro K _ _ j F c a b I₁ I₂ x y hπ ha hb h₁ h₂ hx hxy
  have so := H.so K j F c
  obtain ⟨N, U, U', n1, n2⟩ := exists_nat_pow_exp_neg_one_pow_between hx hxy
  obtain ⟨P₁, p₁, s₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isStable_span_powMulPowUniformizer_le_mul H hπ c h₁ ha hb N U U'
  obtain ⟨P₂, p₂, s₂⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isStable_span_powMulPowUniformizer_le_mul H hπ c h₂ hb ha N U' U
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, yy⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep_centers_eq_of_boundsMutually H hπ c p₁ p₂
  obtain ⟨M₁, m₁⟩ := H.pp K j F B₁ b₁.1
  obtain ⟨M₂, m₂⟩ := H.pp K j F B₂ b₂.1
  have hα := (so.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer H c ha N U') ha).2.2 (max M₁ M₂)
  have hβ := (so.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer H c hb N U) ha).2.2 (max M₁ M₂)
  have hI := (so.2 _ _ (so.2 _ _ b₁ hβ).2.1 (so.2 _ _ b₂ hα).2.1).1
  refine ⟨_, hI, fun w hw => ?_⟩
  intro lo hi hlo hhi hpe
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
  obtain ⟨S, cS, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
  obtain ⟨R₁, r₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube p₁.1
  obtain ⟨R₂, r₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube p₂.1
  obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube b₁.1
  obtain ⟨S₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube b₂.1
  have e := fun (S : Subalgebra k K) (h : R₀ ≤ S) => (span_addIdeal h (mulIdeal B₁ (powIdeal (powMulPowUniformizer F b N U) (max M₁ M₂)))
    (mulIdeal B₂ (powIdeal (powMulPowUniformizer F a N U') (max M₁ M₂)))).trans (congrArg₂ (· ⊔ ·) (span_mulIdeal h _ _) (span_mulIdeal h _ _))
  have pa := (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H ha.1).2.1
  have pb := (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hb.1).2.1
  have fin : ∀ {I₁ P₁ B₁ I}, F.IsAdmissibleIdeal F.X I₁ → F.IsAdmissibleIdeal F.X I → ModelBoundsTaylorNorm F I₁ a w → BoundsSameQIdeals F I₁ P₁ w → BoundsSameQIdeals F P₁ B₁ w → BoundsSameQIdeals F B₁ I w →
      BoundsMutually F I I₁ w := fun q qI s u v z =>
    let t := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsMutually_of_boundsSameQIdeals H hπ C q qI ha.1 s fun J hJ => (u J hJ).trans ((v J hJ).trans (z J hJ)); ⟨t.2, t.1⟩
  have ep := Real.exp_pos (-1)
  by_cases l : lo <;> by_cases h : hi
  · obtain ⟨g₁, u₁, z₁⟩ := s₁ w hw R₀ C (hlo l).1 (hlo l).2 R₁ r₁
    obtain ⟨g₂, u₂, -⟩ := s₂ w hw R₀ C (hhi h).2 (hhi h).1 R₂ r₂
    have sm := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsSameQIdeals_of_boundsMutually H hπ c h₁ h₂ C (hpe l h)
    obtain rfl := yy w C.tube (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsMutually_of_boundsSameQIdeals H hπ C p₁.1 p₂.1 ha.1 ((u₁ a ha.1).1 (hlo l).1)
      fun J hJ => (u₁ J hJ).symm.trans ((sm J hJ).trans (u₂ J hJ))) _ _ c₁ c₂
    obtain ⟨g, v₁⟩ := t₁.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C p₁.1 b₁.1 r₁ g₁ c₁
    obtain ⟨-, v₂⟩ := t₂.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C p₂.1 b₂.1 r₂ g₂ c₂
    obtain ⟨qα, qβ, -⟩ := z₁ S₁ c₁.2 (t₁ w R₀ C _ _ r₁ g₁ c₁).2.1
    have le0 := C.le_of_isCenterInBlowup c₁
    have le : S₁ ≤ S := by
      rcases le_total (Desingularization.LogRegularModels.idealNorm F.X B₂ w * Desingularization.LogRegularModels.idealNorm F.X (powIdeal (powMulPowUniformizer F a N U') (max M₁ M₂)) w)
        (Desingularization.LogRegularModels.idealNorm F.X B₁ w * Desingularization.LogRegularModels.idealNorm F.X (powIdeal (powMulPowUniformizer F b N U) (max M₁ M₂)) w) with n | n
      · exact C.center_le_of_span_eq_mul_sup_mul_of_idealNorm_le_of_blockChain H b₁.1 hβ.1 b₂.1 hα.1 hI.1 cS c₁ (e S (C.le_of_isCenterInBlowup cS)) n
      · exact C.center_le_of_span_eq_mul_sup_mul_of_idealNorm_le_of_blockChain H b₂.1 hα.1 b₁.1 hβ.1 hI.1 cS c₂ ((e S (C.le_of_isCenterInBlowup cS)).trans (sup_comm _ _)) n
    have m := (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ (so.2 _ _ b₁ hβ).2.1.1 c₁.2 le0 (by
        rw [span_mulIdeal le0, span_powIdeal le0]; exact (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H b₁.1 c₁).mul (qβ.pow _))).sup
      (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ (so.2 _ _ b₂ hα).2.1.1 c₁.2 le0 (by
        rw [span_mulIdeal le0, span_powIdeal le0]; exact (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H b₂.1 c₂).mul (qα.pow _)))
    rw [← span_addIdeal le0] at m
    exact ⟨fun _ => fin h₁.1 hI.1 (hlo l).1 u₁ v₁ (C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H b₁.1 hI.1 c₁ cS le g m).2.1,
      fun _ => fin h₂.1 hI.1 (hhi h).1 u₂ v₂ (C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H b₂.1 hI.1 c₂ cS le g m).2.1⟩
  · obtain ⟨g₁, u₁, z₁⟩ := s₁ w hw R₀ C (hlo l).1 (hlo l).2 R₁ r₁
    obtain ⟨g, v₁⟩ := t₁.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C p₁.1 b₁.1 r₁ g₁ c₁
    obtain ⟨-, qβ, z⟩ := z₁ S₁ c₁.2 (t₁ w R₀ C _ _ r₁ g₁ c₁).2.1
    refine ⟨fun _ => fin h₁.1 hI.1 (hlo l).1 u₁ v₁ (C.isLogRegular_and_boundsSameQIdeals_of_span_eq_sup_of_blockChain H hπ b₁.1 hβ.1 b₂.1 hα.1 hI.1 cS c₁ g
      (m₁ _ (le_max_left _ _) _ C.mem) e qβ (z ?_)).2, fun h' => (h h').elim⟩
    have : Desingularization.LogRegularModels.idealNorm F.X a w ^ N ≤ (x * Desingularization.LogRegularModels.idealNorm F.X b w) ^ N := pow_le_pow_left₀ pa.le (not_le.1 h).le N
    calc _ ≤ (x * Desingularization.LogRegularModels.idealNorm F.X b w) ^ N * Real.exp (-1) ^ U' := by gcongr
      _ = Desingularization.LogRegularModels.idealNorm F.X b w ^ N * (x ^ N * Real.exp (-1) ^ U') := by ring
      _ ≤ Desingularization.LogRegularModels.idealNorm F.X b w ^ N * (Real.exp (-1) ^ U * Real.exp (-1)) := by gcongr
      _ = _ := by ring
  · obtain ⟨g₂, u₂, z₂⟩ := s₂ w hw R₀ C (hhi h).2 (hhi h).1 R₂ r₂
    obtain ⟨g, v₂⟩ := t₂.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C p₂.1 b₂.1 r₂ g₂ c₂
    obtain ⟨-, qα, z⟩ := z₂ S₂ c₂.2 (t₂ w R₀ C _ _ r₂ g₂ c₂).2.1
    refine ⟨fun l' => (l l').elim, fun _ => fin h₂.1 hI.1 (hhi h).1 u₂ v₂ (C.isLogRegular_and_boundsSameQIdeals_of_span_eq_sup_of_blockChain H hπ b₂.1 hα.1 b₁.1 hβ.1 hI.1 cS c₂ g
      (m₂ _ (le_max_right _ _) _ C.mem) (fun S h => (e S h).trans (sup_comm _ _)) qα (z ?_)).2⟩
    have hy := hx.trans hxy
    have : (y * Desingularization.LogRegularModels.idealNorm F.X b w) ^ N ≤ Desingularization.LogRegularModels.idealNorm F.X a w ^ N := pow_le_pow_left₀ (by positivity) (not_le.1 l).le N
    calc _ ≤ Desingularization.LogRegularModels.idealNorm F.X b w ^ N * (y ^ N * Real.exp (-1) ^ U' * Real.exp (-1)) := by gcongr
      _ = (y * Desingularization.LogRegularModels.idealNorm F.X b w) ^ N * Real.exp (-1) ^ U' * Real.exp (-1) := by ring
      _ ≤ _ := by gcongr
  · exact ⟨fun l' => (l l').elim, fun h' => (h h').elim⟩
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
