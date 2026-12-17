import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem subset_integralClosure (R : Subalgebra k K) (I : Set K) : I ⊆ integralClosureIdeal R I := fun f hf =>
  ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => by
    by_cases h : i = 1
    · subst h; simpa using subset_span hf
    · simp [h], by simp⟩

theorem IsMonomialSubmodule.pow_mul {π : IdealSheaf k K} {S : Subalgebra k K} {N N' : Submodule S K} (h : IsMonomialSubmodule π S N) (h' : IsMonomialSubmodule π S N')
    (d : ℕ) : IsMonomialSubmodule π S (N ^ d * N') := by
  induction d with
  | zero => simpa using h'
  | succ d ih => rw [pow_succ', mul_assoc]; exact h.mul ih

theorem isOpenIn_of_subset {V : BirationalSpace k K} (h : F.G.IsCoveredByGradedCharts V) {W} (s : V ⊆ W) : IsOpenIn V W :=
  ⟨s, fun R hR => let ⟨A, a, _, b, c⟩ := h R hR; ⟨A, a, b, c⟩⟩

def IsMonomialBlowupAt (F : TorusVarietyWithBoundary k K j) (I J I' : IdealSheaf k K) (V : BirationalSpace k K) : Prop :=
  ∀ w R₀, HasUniqueCenter F w R₀ → ∀ R S, HasCenterInNormalizedBlowup F I w R → IsLogRegular (pullback F.X F.π) R → HasCenterInNormalizedBlowup F I' w S → S ∈ V ∧ R ≤ S ∧
    ∃ (B : Set K) (d : ℕ), B ⊆ R ∧ IsTaylorCoeffIdeal (pullback F.X F.π) R (span R (J R₀) : Submodule R K) B ∧
      IsMonomialSubmodule (pullback F.X F.π) R (span R B) ∧ span R (I' R₀) = span R (I R₀) ^ d * span R B ∧ IsPrincipalSubmodule S (span S B)

theorem exists_logBlowup_stable (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (c : PresentationChain F F.X) {I J} (hI : c.IsStableIdeal F.X I) (hJ : c.IsStableIdeal F.X J) :
    ∃ I' V, c.IsStableIdeal F.X I' ∧ IsLogBlowup (pullback F.X F.π) (logRegularLocus F I) V ∧ F.G.IsCoveredByGradedCharts V ∧ IsMonomialBlowupAt F I J I' V := by
  rcases (logRegularLocus F I).eq_empty_or_nonempty with he | hne
  · refine ⟨I, ∅, hI, ⟨I, fun A _ hA => ?_, by simp [he], by simp [he, normalizedBlowup]⟩, fun _ h => h.elim, ?_⟩
    · rw [he] at hA; exact (hA ⟨⊥, Ideal.isPrime_bot, rfl⟩).elim
    · intro w R₀ C R S h g _
      exact (show R ∈ (∅ : BirationalSpace k K) from he ▸ ⟨h.1, g⟩).elim
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X I) := ⟨I, hI.1, rfl⟩
  obtain ⟨vW, iW, -⟩ := H.nv K j F F.X I F.var F.inv hI.1.1 hI.1.2.1
  obtain ⟨oG, iG, -⟩ := H.go K j F _ hW
  obtain ⟨MI, qM, hM, -⟩ := H.mm K j F _ _ _ hW oG iG (fun R h => h.2) (H.pq K j F _ _ J hW oG hJ.1)
  obtain ⟨c', -, hc'⟩ := H.cl K j F _ _ c I (H.sm K j F) (isOpenIn_of_subset F.inv subset_rfl) F.inv hI
  obtain ⟨qC, eC⟩ := H.cu K j F _ _ MI hW oG hne iG qM
  have st := (H.sb K j F _ _ c' hW (isOpenIn_of_subset iW subset_rfl) iW).2.1 _ MI oG hne iG qM
    (H.mst K j F _ c' _ MI hπ hW oG fun R h => (hM R h).2)
  obtain ⟨I', d, sI', eN, eP⟩ := H.bb K j F c I c' _ hI hc'
    ⟨qC, fun m hm R hR p hp f hf e => subset_integralClosure _ _ (st m hm R hR p hp f hf e)⟩
  obtain ⟨-, iV, pV, -⟩ := H.nv K j F _ MI (H.ov K _ _ vW oG hne) iG qM.1 qM.2.1
  refine ⟨I', normalizedBlowup (logRegularLocus F I) MI, sI', ⟨MI, qM.1, fun R h => (hM R h).2, rfl⟩, iV, ?_⟩
  intro w R₀ C R S h g h'
  have hR : R ∈ logRegularLocus F I := ⟨h.1, g⟩
  have un : ∀ R₁ ∈ normalizedBlowup F.X I, Dominates S R₁ → R₁ = R := fun R₁ a b =>
    (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨a, hasCenter_of_dominates h'.2 b⟩ h
  have hS := h'.1
  rw [eN] at hS
  obtain ⟨R₁, h1, x, hx, x0, A, hA, s, dm⟩ := hS
  obtain rfl := un R₁ h1 dm
  have e := eC R₁ hR
  have hV : S ∈ normalizedBlowup (logRegularLocus F I) MI := ⟨R₁, hR, x, e ▸ hx, x0, A, e ▸ hA, s, dm⟩
  refine ⟨hV, dm.1, MI R₁, d, ideal_subset iG qM.1 hR, ?_, ?_, ?_, ?_⟩
  · rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]; exact (hM R₁ hR).1
  · refine ⟨_, Set.inter_subset_right (s := MI R₁), SetLike.coe_injective ?_⟩
    exact (spanIn_eq_self iG qM.1 hR).trans (hM R₁ hR).2
  · have := congrArg (span R₁) (eP R₁ h1)
    rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl, C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, e] at this
  · obtain ⟨y, hy⟩ := pV S hV
    refine ⟨y, SetLike.coe_injective (Eq.trans ?_ hy)⟩
    unfold pullback spanIn
    congr 2
    ext f
    exact ⟨fun a => ⟨R₁, hR, dm, a⟩, fun ⟨R', a, b, e⟩ => un R' a.1 b ▸ e⟩

variable {w : SeminormPoint k K} {R₀ : Subalgebra k K} {I J I' : IdealSheaf k K} {V : BirationalSpace k K} {R S : Subalgebra k K}

theorem IsMonomialBlowupAt.isMonomialSubmodule (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (s : IsMonomialBlowupAt F I J I' V) (C : HasUniqueCenter F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (h : HasCenterInNormalizedBlowup F I w R) (g : IsLogRegular (pullback F.X F.π) R) (h' : HasCenterInNormalizedBlowup F I' w S) : IsMonomialSubmodule (pullback F.X F.π) R (span R (I' R₀)) := by
  obtain ⟨-, -, B, d, -, -, m, e, -⟩ := s w R₀ C R S h g h'
  rw [e]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hI h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup H hI h)).pow_mul m d

theorem IsMonomialBlowupAt.isPrincipalSubmodule (H : LocalResolutionHypotheses k) (s : IsMonomialBlowupAt F I J I' V) (C : HasUniqueCenter F w R₀) (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J)
    (h : HasCenterInNormalizedBlowup F I w R) (h' : HasCenterInNormalizedBlowup F I' w S) (see : ModelControlsIdealAt F I J w) : IsPrincipalSubmodule S (span S (J R₀)) := by
  obtain ⟨-, le, B, d, b, m, -, -, g, e⟩ := s w R₀ C R S h (C.isLogRegular_of_modelControlsIdealAt H hI h see) h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  have sub : ((span R (J R₀) : Submodule R K) : Set K) ⊆ R := mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (ideal_subset F.inv hJ.1 C.mem hx)
  have hv := mem_and_toFun_le_of_mem_span h'.2 (b.trans le) p.le
    (H.see K j F _ R _ B ⟨I, hI, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelControlsIdealAt_iff_taylorGaussNormLe H hI h J).1 see)) g
    (e ▸ mem_span_singleton_self g)
  have JB : J R₀ ⊆ B := fun x hx => by
    obtain ⟨c, τ, t0, -, e⟩ := m
    have e' : B = _ := e
    rw [e']; exact subset_span ⟨x, subset_span hx, 0, by simp [t0]⟩
  have := eq_span_singleton_of_toFun_le h'.2 e hv.1 (subset_span (JB hf)) (ef ▸ p) (ef ▸ hv.2)
  exact ⟨f, le_antisymm (this ▸ span_mono JB) (span_mono (Set.singleton_subset_iff.2 hf))⟩

theorem IsMonomialBlowupAt.isLogRegular_and_modelControlsIdealAt_iff (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (s : IsMonomialBlowupAt F I J I' V) (C : HasUniqueCenter F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (h : HasCenterInNormalizedBlowup F I w R) (g : IsLogRegular (pullback F.X F.π) R) (h' : HasCenterInNormalizedBlowup F I' w S) :
    IsLogRegular (pullback F.X F.π) S ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (ModelControlsIdealAt F I J w ↔ ModelControlsIdealAt F I' J w) :=
  let t := C.isLogRegular_of_le_of_isMonomialSubmodule H hI hI' h h' (s w R₀ C R S h g h').2.1 g (s.isMonomialSubmodule H hπ C hI h g h'); ⟨t.1, t.2.1⟩

theorem modelControlsIdealAt_trans (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) {L} (s : IsMonomialBlowupAt F I J I' V) (C : HasUniqueCenter F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hJ : F.IsAdmissibleIdeal F.X J) (hI' : F.IsAdmissibleIdeal F.X I') (hL : F.IsAdmissibleIdeal F.X L) (see : ModelControlsIdealAt F I J w) (hJ' : HasCenterInNormalizedBlowup F J w R)
    (m : IsMonomialSubmodule (pullback F.X F.π) R (span R (L R₀))) : ModelControlsIdealAt F I L w := by
  obtain ⟨R₁, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI
  obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'
  have r := s.isLogRegular_and_modelControlsIdealAt_iff H hπ C hI hI' h (C.isLogRegular_of_modelControlsIdealAt H hI h see) h'
  exact (r.2 L hL).2 (C.modelControlsIdealAt_of_isMonomialSubmodule H hI' hL h' r.1
    (C.isMonomialSubmodule_of_le hJ'.2 h'.2 (C.le_of_isCenterInBlowup hJ') (C.le_of_isPrincipalSubmodule H hJ hJ' h' (s.isPrincipalSubmodule H C hI hJ h h' see)) hπ m))

theorem centerInBlowup_le_of_seeEachOther (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) {I₁ I₂ A₁ A₂ B₁ B₂ : IdealSheaf k K} {U₁ U₂ V₁ V₂} (C : HasUniqueCenter F w R₀)
    (q₁ : F.IsAdmissibleIdeal F.X I₁) (q₂ : F.IsAdmissibleIdeal F.X I₂) (a₁ : F.IsAdmissibleIdeal F.X A₁) (a₂ : F.IsAdmissibleIdeal F.X A₂) (b₁ : F.IsAdmissibleIdeal F.X B₁)
    (b₂ : F.IsAdmissibleIdeal F.X B₂) (s₁ : IsMonomialBlowupAt F I₁ I₂ A₁ U₁) (s₂ : IsMonomialBlowupAt F I₂ I₁ A₂ U₂) (t₁ : IsMonomialBlowupAt F I₁ A₂ B₁ V₁)
    (t₂ : IsMonomialBlowupAt F I₂ A₁ B₂ V₂) (e : SeeEachOther F I₁ I₂ w) {S₁ S₂} (c₁ : HasCenterInNormalizedBlowup F B₁ w S₁) (c₂ : HasCenterInNormalizedBlowup F B₂ w S₂) : S₂ ≤ S₁ := by
  obtain ⟨R₁, r₁, -⟩ := existsUnique_isCenterInBlowup H C.tube q₁
  obtain ⟨R₂, r₂, -⟩ := existsUnique_isCenterInBlowup H C.tube q₂
  obtain ⟨P₁, p₁, -⟩ := existsUnique_isCenterInBlowup H C.tube a₁
  obtain ⟨P₂, p₂, -⟩ := existsUnique_isCenterInBlowup H C.tube a₂
  have g₁ := C.isLogRegular_of_modelControlsIdealAt H q₁ r₁ e.1
  have g₂ := C.isLogRegular_of_modelControlsIdealAt H q₂ r₂ e.2
  have see := modelControlsIdealAt_trans H hπ s₁ C q₁ q₂ a₁ a₂ e.1 r₂ (s₂.isMonomialSubmodule H hπ C q₂ r₂ g₂ p₂)
  have l1 : P₂ ≤ S₁ := C.le_of_isPrincipalSubmodule H a₂ p₂ c₁ (t₁.isPrincipalSubmodule H C q₁ a₂ r₁ c₁ see)
  have l2 : R₁ ≤ P₂ := C.le_of_isPrincipalSubmodule H q₁ r₁ p₂ (s₂.isPrincipalSubmodule H C q₂ q₁ r₂ p₂ e.2)
  have l3 : R₂ ≤ P₂ := (s₂ w R₀ C _ _ r₂ g₂ p₂).2.1
  have pA : IsPrincipalSubmodule S₁ (span S₁ (A₁ R₀)) := by
    obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := s₁ w R₀ C _ _ r₁ g₁ p₁
    have pI := (C.isPrincipalSubmodule_of_isCenterInBlowup H q₂ r₂).of_le (l3.trans l1)
    have := (C.isLogRegular_of_le_of_isMonomialSubmodule H q₁ b₁ r₁ c₁ (l2.trans l1) g₁ (t₁.isMonomialSubmodule H hπ C q₁ r₁ g₁ c₁)).2.2 I₂ B q₂ m
      (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ q₂ c₁.2 (C.le_of_isCenterInBlowup c₁) pI)
    rw [span_pow, span_mul_span] at eq
    rw [← span_span_of_le (l2.trans l1), eq, span_span_of_le (l2.trans l1), ← span_mul_span, ← span_pow, this]
    exact (((C.isPrincipalSubmodule_of_isCenterInBlowup H q₁ r₁).of_le (l2.trans l1)).pow d).mul pI
  obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := t₂ w R₀ C _ _ r₂ g₂ c₂
  have := (C.isLogRegular_of_le_of_isMonomialSubmodule H q₂ a₂ r₂ p₂ l3 g₂ (s₂.isMonomialSubmodule H hπ C q₂ r₂ g₂ p₂)).2.2 A₁ B a₁ m
    (C.isMonomialSubmodule_of_le r₁.2 p₂.2 (C.le_of_isCenterInBlowup r₁) l2 hπ (s₁.isMonomialSubmodule H hπ C q₁ r₁ g₁ p₁))
  refine C.le_of_isPrincipalSubmodule H b₂ c₂ c₁ ?_
  rw [span_pow, span_mul_span] at eq
  rw [← span_span_of_le (l3.trans l1), eq, span_span_of_le (l3.trans l1), ← span_mul_span, ← span_pow, ← span_span_of_le l1 B, this, span_span_of_le l1]
  exact (((C.isPrincipalSubmodule_of_isCenterInBlowup H q₂ r₂).of_le (l3.trans l1)).pow d).mul pA

theorem exists_logBlowups_centers_eq (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (c : PresentationChain F F.X) {I₁ I₂} (h₁ : c.IsStableIdeal F.X I₁) (h₂ : c.IsStableIdeal F.X I₂) :
    ∃ B₁ B₂ A₁ A₂ V₁ V₂, c.IsStableIdeal F.X B₁ ∧ c.IsStableIdeal F.X B₂ ∧ IsMonomialBlowupAt F I₁ A₂ B₁ V₁ ∧ IsMonomialBlowupAt F I₂ A₁ B₂ V₂ ∧
      IsLogBlowup (pullback F.X F.π) (logRegularLocus F I₁) V₁ ∧ IsLogBlowup (pullback F.X F.π) (logRegularLocus F I₂) V₂ ∧
      F.G.IsCoveredByGradedCharts V₁ ∧ F.G.IsCoveredByGradedCharts V₂ ∧
      ∀ w ∈ F.tube F.X, SeeEachOther F I₁ I₂ w → ∀ S₁ S₂, HasCenterInNormalizedBlowup F B₁ w S₁ → HasCenterInNormalizedBlowup F B₂ w S₂ → S₁ = S₂ := by
  obtain ⟨A₁, U₁, a₁, -, -, s₁⟩ := exists_logBlowup_stable H hπ c h₁ h₂
  obtain ⟨A₂, U₂, a₂, -, -, s₂⟩ := exists_logBlowup_stable H hπ c h₂ h₁
  obtain ⟨B₁, V₁, b₁, l₁, i₁, t₁⟩ := exists_logBlowup_stable H hπ c h₁ a₂
  obtain ⟨B₂, V₂, b₂, l₂, i₂, t₂⟩ := exists_logBlowup_stable H hπ c h₂ a₁
  refine ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, l₁, l₂, i₁, i₂, fun w hw e S₁ S₂ c₁ c₂ => ?_⟩
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
  exact le_antisymm (centerInBlowup_le_of_seeEachOther H hπ C h₂.1 h₁.1 a₂.1 a₁.1 b₂.1 b₁.1 s₂ s₁ t₂ t₁ ⟨e.2, e.1⟩ c₂ c₁)
    (centerInBlowup_le_of_seeEachOther H hπ C h₁.1 h₂.1 a₁.1 a₂.1 b₁.1 b₂.1 s₁ s₂ t₁ t₂ e c₁ c₂)

end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
