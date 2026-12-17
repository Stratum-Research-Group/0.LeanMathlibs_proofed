import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem subset_integralClosureIdeal (R : Subalgebra vk.integer K) (I : Set K) : I ⊆ integralClosureIdeal R I := fun f hf =>
  ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => by
    by_cases h : i = 1
    · subst h; simpa using subset_span hf
    · simp [h], by simp⟩

theorem IsMonomialSubmodule.pow_mul {π : IdealSheaf vk K} {S : Subalgebra vk.integer K} {N N' : Submodule S K} (h : IsMonomialSubmodule π S N) (h' : IsMonomialSubmodule π S N')
    (d : ℕ) : IsMonomialSubmodule π S (N ^ d * N') := by
  induction d with
  | zero => simpa using h'
  | succ d ih => rw [pow_succ', mul_assoc]; exact h.mul ih

theorem isOpenSubspace_of_subset {V : ModelSpace vk K} (h : F.G.IsCoveredByHomogeneousCharts V) {W} (s : V ⊆ W) : IsOpenSubspace V W :=
  ⟨s, fun R hR => let ⟨A, a, _, b, c⟩ := h R hR; ⟨A, a, b, c⟩⟩

def IsMonomialBlowupStep (F : EquivariantVarietyWithBoundary vk K j) (I J I' : IdealSheaf vk K) (V : ModelSpace vk K) : Prop :=
  ∀ w R₀, HasUniqueCenterIn F w R₀ → ∀ R S, IsCenterInBlowup F I w R → HasLogCoordinates (pullback F.X F.π) R → IsCenterInBlowup F I' w S → S ∈ V ∧ R ≤ S ∧
    ∃ (B : Set K) (d : ℕ), B ⊆ R ∧ IsLogDerivativeClosureOfSets (pullback F.X F.π) R (Submodule.span R (J R₀) : Submodule R K) B ∧
      IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R B) ∧ Submodule.span R (I' R₀) = Submodule.span R (I R₀) ^ d * Submodule.span R B ∧ IsPrincipalSubmodule S (Submodule.span S B)

theorem exists_isMonomialBlowupStep (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (c : PresentationChain F F.X) {I J} (hI : c.IsStableIdeal F.X I) (hJ : c.IsStableIdeal F.X J) :
    ∃ I' V, c.IsStableIdeal F.X I' ∧ IsLogBlowup (pullback F.X F.π) (logCoordinateLocus F I) V ∧ F.G.IsCoveredByHomogeneousCharts V ∧ IsMonomialBlowupStep F I J I' V := by
  rcases (logCoordinateLocus F I).eq_empty_or_nonempty with he | hne
  · refine ⟨I, ∅, hI, ⟨I, fun A _ hA => ?_, by simp [he], by simp [he, normalizedBlowup]⟩, fun _ h => h.elim, ?_⟩
    · rw [he] at hA; exact (hA ⟨⊥, Ideal.isPrime_bot, rfl⟩).elim
    · intro w R₀ C R S h g _
      exact (show R ∈ (∅ : ModelSpace vk K) from he ▸ ⟨h.1, g⟩).elim
  have hW : F.IsAdmissibleBlowup (normalizedBlowup F.X I) := ⟨I, hI.1, rfl⟩
  obtain ⟨vW, iW, -⟩ := H.nv K j F F.X I F.var F.inv hI.1.1 hI.1.2.1
  obtain ⟨oG, iG, -⟩ := H.go K j F _ hW
  obtain ⟨MI, qM, hM, -⟩ := H.mm K j F _ _ _ hW oG iG (fun R h => h.2) (H.pq K j F _ _ J hW oG hJ.1)
  obtain ⟨c', -, hc'⟩ := H.cl K j F _ _ c I (H.sm K j F) (isOpenSubspace_of_subset F.inv subset_rfl) F.inv hI
  obtain ⟨qC, eC⟩ := H.cu K j F _ _ MI hW oG hne iG qM
  have st := (H.sb K j F _ _ c' hW (isOpenSubspace_of_subset iW subset_rfl) iW).2.1 _ MI oG hne iG qM
    (H.mst K j F _ c' _ MI hπ hW oG fun R h => (hM R h).2)
  obtain ⟨I', d, sI', eN, eP⟩ := H.bb K j F c I c' _ hI hc'
    ⟨qC, fun m hm R hR p hp f hf e => subset_integralClosureIdeal _ _ (st m hm R hR p hp f hf e)⟩
  obtain ⟨-, iV, pV, -⟩ := H.nv K j F _ MI (H.ov K _ _ vW oG hne) iG qM.1 qM.2.1
  refine ⟨I', normalizedBlowup (logCoordinateLocus F I) MI, sI', ⟨MI, qM.1, fun R h => (hM R h).2, rfl⟩, iV, ?_⟩
  intro w R₀ C R S h g h'
  have hR : R ∈ logCoordinateLocus F I := ⟨h.1, g⟩
  have un : ∀ R₁ ∈ normalizedBlowup F.X I, Dominates S R₁ → R₁ = R := fun R₁ a b =>
    (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨a, hasCenter_of_dominates h'.2 b⟩ h
  have hS := h'.1
  rw [eN] at hS
  obtain ⟨R₁, h1, x, hx, x0, A, hA, s, dm⟩ := hS
  obtain rfl := un R₁ h1 dm
  have e := eC R₁ hR
  have hV : S ∈ normalizedBlowup (logCoordinateLocus F I) MI := ⟨R₁, hR, x, e ▸ hx, x0, A, e ▸ hA, s, dm⟩
  refine ⟨hV, dm.1, MI R₁, d, apply_subset_of_isCoherentIdealSheaf iG qM.1 hR, ?_, ?_, ?_, ?_⟩
  · rw [← C.pullback_eq_span h.2 (C.le_of_center h)]; exact (hM R₁ hR).1
  · refine ⟨_, Set.inter_subset_right (s := MI R₁), SetLike.coe_injective ?_⟩
    exact (span_apply_eq_of_isCoherentIdealSheaf iG qM.1 hR).trans (hM R₁ hR).2
  · have := congrArg (Submodule.span R₁) (eP R₁ h1)
    rwa [C.pullback_eq_span h.2 (C.le_of_center h), span_span, span_idealMul le_rfl, span_idealPow le_rfl, C.pullback_eq_span h.2 (C.le_of_center h), span_span, e] at this
  · obtain ⟨y, hy⟩ := pV S hV
    refine ⟨y, SetLike.coe_injective (Eq.trans ?_ hy)⟩
    unfold pullback Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    congr 2
    ext f
    exact ⟨fun a => ⟨R₁, hR, dm, a⟩, fun ⟨R', a, b, e⟩ => un R' a.1 b ▸ e⟩

variable {w : SeminormPoint vk K} {R₀ : Subalgebra vk.integer K} {I J I' : IdealSheaf vk K} {V : ModelSpace vk K} {R S : Subalgebra vk.integer K}

theorem IsMonomialBlowupStep.isMonomialSubmodule_of_isCenterInBlowup (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (s : IsMonomialBlowupStep F I J I' V) (C : HasUniqueCenterIn F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (h : IsCenterInBlowup F I w R) (g : HasLogCoordinates (pullback F.X F.π) R) (h' : IsCenterInBlowup F I' w S) : IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (I' R₀)) := by
  obtain ⟨-, -, B, d, -, -, m, e, -⟩ := s w R₀ C R S h g h'
  rw [e]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hI h.2 (C.le_of_center h) (C.isPrincipalSubmodule_span_of_isCenterInBlowup H hI h)).pow_mul m d

theorem IsMonomialBlowupStep.isPrincipalSubmodule_of_modelBoundsIdealAt (H : StandingHypotheses vk) (s : IsMonomialBlowupStep F I J I' V) (C : HasUniqueCenterIn F w R₀) (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J)
    (h : IsCenterInBlowup F I w R) (h' : IsCenterInBlowup F I' w S) (see : ModelBoundsIdealAt F I J w) : IsPrincipalSubmodule S (Submodule.span S (J R₀)) := by
  obtain ⟨-, le, B, d, b, m, -, -, g, e⟩ := s w R₀ C R S h (C.good_pullback H hI h see) h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_toFun_eq_idealNorm_and_le H hJ
  have sub : ((Submodule.span R (J R₀) : Submodule R K) : Set K) ⊆ R := mem_of_mem_span_of_subset fun x hx => C.le_of_center h (apply_subset_of_isCoherentIdealSheaf F.inv hJ.1 C.mem hx)
  have hv := toFun_le_of_mem_span h'.2 (b.trans le) p.le
    (H.see K j F _ R _ B ⟨I, hI, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelBoundsIdealAt_iff_taylorBoundedBy H hI h J).1 see)) g
    (e ▸ mem_span_singleton_self g)
  have JB : J R₀ ⊆ B := fun x hx => by
    obtain ⟨c, τ, t0, -, e⟩ := m
    have e' : B = _ := e
    rw [e']; exact subset_span ⟨x, subset_span hx, 0, by simp [t0]⟩
  have := eq_span_singleton_of_toFun_le h'.2 e hv.1 (subset_span (JB hf)) (ef ▸ p) (ef ▸ hv.2)
  exact ⟨f, le_antisymm (this ▸ span_mono JB) (span_mono (Set.singleton_subset_iff.2 hf))⟩

theorem IsMonomialBlowupStep.hasLogCoordinates_and_modelBoundsIdealAt_iff (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (s : IsMonomialBlowupStep F I J I' V) (C : HasUniqueCenterIn F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (h : IsCenterInBlowup F I w R) (g : HasLogCoordinates (pullback F.X F.π) R) (h' : IsCenterInBlowup F I' w S) :
    HasLogCoordinates (pullback F.X F.π) S ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (ModelBoundsIdealAt F I J w ↔ ModelBoundsIdealAt F I' J w) :=
  let t := C.hasLogCoordinates_of_le_of_isMonomialSubmodule H hI hI' h h' (s w R₀ C R S h g h').2.1 g (s.isMonomialSubmodule_of_isCenterInBlowup H hπ C hI h g h'); ⟨t.1, t.2.1⟩

theorem modelBoundsIdealAt_trans_of_isMonomialSubmodule (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) {L} (s : IsMonomialBlowupStep F I J I' V) (C : HasUniqueCenterIn F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hJ : F.IsAdmissibleIdeal F.X J) (hI' : F.IsAdmissibleIdeal F.X I') (hL : F.IsAdmissibleIdeal F.X L) (see : ModelBoundsIdealAt F I J w) (hJ' : IsCenterInBlowup F J w R)
    (m : IsMonomialSubmodule (pullback F.X F.π) R (Submodule.span R (L R₀))) : ModelBoundsIdealAt F I L w := by
  obtain ⟨R₁, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI
  obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'
  have r := s.hasLogCoordinates_and_modelBoundsIdealAt_iff H hπ C hI hI' h (C.good_pullback H hI h see) h'
  exact (r.2 L hL).2 (C.modelBoundsIdealAt_of_isMonomialSubmodule H hI' hL h' r.1
    (C.isMonomialSubmodule_span_of_le hJ'.2 h'.2 (C.le_of_center hJ') (C.le_of_isPrincipalSubmodule H hJ hJ' h' (s.isPrincipalSubmodule_of_modelBoundsIdealAt H C hI hJ h h' see)) hπ m))

theorem le_of_isMonomialBlowupStep_of_pointwiseEquivalent (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) {I₁ I₂ A₁ A₂ B₁ B₂ : IdealSheaf vk K} {U₁ U₂ V₁ V₂} (C : HasUniqueCenterIn F w R₀)
    (q₁ : F.IsAdmissibleIdeal F.X I₁) (q₂ : F.IsAdmissibleIdeal F.X I₂) (a₁ : F.IsAdmissibleIdeal F.X A₁) (a₂ : F.IsAdmissibleIdeal F.X A₂) (b₁ : F.IsAdmissibleIdeal F.X B₁)
    (b₂ : F.IsAdmissibleIdeal F.X B₂) (s₁ : IsMonomialBlowupStep F I₁ I₂ A₁ U₁) (s₂ : IsMonomialBlowupStep F I₂ I₁ A₂ U₂) (t₁ : IsMonomialBlowupStep F I₁ A₂ B₁ V₁)
    (t₂ : IsMonomialBlowupStep F I₂ A₁ B₂ V₂) (e : PointwiseEquivalent F I₁ I₂ w) {S₁ S₂} (c₁ : IsCenterInBlowup F B₁ w S₁) (c₂ : IsCenterInBlowup F B₂ w S₂) : S₂ ≤ S₁ := by
  obtain ⟨R₁, r₁, -⟩ := existsUnique_isCenterInBlowup H C.tube q₁
  obtain ⟨R₂, r₂, -⟩ := existsUnique_isCenterInBlowup H C.tube q₂
  obtain ⟨P₁, p₁, -⟩ := existsUnique_isCenterInBlowup H C.tube a₁
  obtain ⟨P₂, p₂, -⟩ := existsUnique_isCenterInBlowup H C.tube a₂
  have g₁ := C.good_pullback H q₁ r₁ e.1
  have g₂ := C.good_pullback H q₂ r₂ e.2
  have see := modelBoundsIdealAt_trans_of_isMonomialSubmodule H hπ s₁ C q₁ q₂ a₁ a₂ e.1 r₂ (s₂.isMonomialSubmodule_of_isCenterInBlowup H hπ C q₂ r₂ g₂ p₂)
  have l1 : P₂ ≤ S₁ := C.le_of_isPrincipalSubmodule H a₂ p₂ c₁ (t₁.isPrincipalSubmodule_of_modelBoundsIdealAt H C q₁ a₂ r₁ c₁ see)
  have l2 : R₁ ≤ P₂ := C.le_of_isPrincipalSubmodule H q₁ r₁ p₂ (s₂.isPrincipalSubmodule_of_modelBoundsIdealAt H C q₂ q₁ r₂ p₂ e.2)
  have l3 : R₂ ≤ P₂ := (s₂ w R₀ C _ _ r₂ g₂ p₂).2.1
  have pA : IsPrincipalSubmodule S₁ (Submodule.span S₁ (A₁ R₀)) := by
    obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := s₁ w R₀ C _ _ r₁ g₁ p₁
    have pI := (C.isPrincipalSubmodule_span_of_isCenterInBlowup H q₂ r₂).span_of_le (l3.trans l1)
    have := (C.hasLogCoordinates_of_le_of_isMonomialSubmodule H q₁ b₁ r₁ c₁ (l2.trans l1) g₁ (t₁.isMonomialSubmodule_of_isCenterInBlowup H hπ C q₁ r₁ g₁ c₁)).2.2 I₂ B q₂ m
      (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ q₂ c₁.2 (C.le_of_center c₁) pI)
    rw [span_pow, span_mul_span] at eq
    rw [← span_span_of_le (l2.trans l1), eq, span_span_of_le (l2.trans l1), ← span_mul_span, ← span_pow, this]
    exact (((C.isPrincipalSubmodule_span_of_isCenterInBlowup H q₁ r₁).span_of_le (l2.trans l1)).pow d).mul pI
  obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := t₂ w R₀ C _ _ r₂ g₂ c₂
  have := (C.hasLogCoordinates_of_le_of_isMonomialSubmodule H q₂ a₂ r₂ p₂ l3 g₂ (s₂.isMonomialSubmodule_of_isCenterInBlowup H hπ C q₂ r₂ g₂ p₂)).2.2 A₁ B a₁ m
    (C.isMonomialSubmodule_span_of_le r₁.2 p₂.2 (C.le_of_center r₁) l2 hπ (s₁.isMonomialSubmodule_of_isCenterInBlowup H hπ C q₁ r₁ g₁ p₁))
  refine C.le_of_isPrincipalSubmodule H b₂ c₂ c₁ ?_
  rw [span_pow, span_mul_span] at eq
  rw [← span_span_of_le (l3.trans l1), eq, span_span_of_le (l3.trans l1), ← span_mul_span, ← span_pow, ← span_span_of_le l1 B, this, span_span_of_le l1]
  exact (((C.isPrincipalSubmodule_span_of_isCenterInBlowup H q₂ r₂).span_of_le (l3.trans l1)).pow d).mul pA

theorem exists_isMonomialBlowupStep_centers_eq (H : StandingHypotheses vk) (hπ : BoundaryIdealIsPrincipal F) (c : PresentationChain F F.X) {I₁ I₂} (h₁ : c.IsStableIdeal F.X I₁) (h₂ : c.IsStableIdeal F.X I₂) :
    ∃ B₁ B₂ A₁ A₂ V₁ V₂, c.IsStableIdeal F.X B₁ ∧ c.IsStableIdeal F.X B₂ ∧ IsMonomialBlowupStep F I₁ A₂ B₁ V₁ ∧ IsMonomialBlowupStep F I₂ A₁ B₂ V₂ ∧
      IsLogBlowup (pullback F.X F.π) (logCoordinateLocus F I₁) V₁ ∧ IsLogBlowup (pullback F.X F.π) (logCoordinateLocus F I₂) V₂ ∧
      F.G.IsCoveredByHomogeneousCharts V₁ ∧ F.G.IsCoveredByHomogeneousCharts V₂ ∧
      ∀ w ∈ F.tube F.X, PointwiseEquivalent F I₁ I₂ w → ∀ S₁ S₂, IsCenterInBlowup F B₁ w S₁ → IsCenterInBlowup F B₂ w S₂ → S₁ = S₂ := by
  obtain ⟨A₁, U₁, a₁, -, -, s₁⟩ := exists_isMonomialBlowupStep H hπ c h₁ h₂
  obtain ⟨A₂, U₂, a₂, -, -, s₂⟩ := exists_isMonomialBlowupStep H hπ c h₂ h₁
  obtain ⟨B₁, V₁, b₁, l₁, i₁, t₁⟩ := exists_isMonomialBlowupStep H hπ c h₁ a₂
  obtain ⟨B₂, V₂, b₂, l₂, i₂, t₂⟩ := exists_isMonomialBlowupStep H hπ c h₂ a₁
  refine ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, l₁, l₂, i₁, i₂, fun w hw e S₁ S₂ c₁ c₂ => ?_⟩
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw
  exact le_antisymm (le_of_isMonomialBlowupStep_of_pointwiseEquivalent H hπ C h₂.1 h₁.1 a₂.1 a₁.1 b₂.1 b₁.1 s₂ s₁ t₂ t₁ ⟨e.2, e.1⟩ c₂ c₁)
    (le_of_isMonomialBlowupStep_of_pointwiseEquivalent H hπ C h₁.1 h₂.1 a₁.1 a₂.1 b₁.1 b₂.1 s₁ s₂ t₁ t₂ e c₁ c₂)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
