import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

structure HasUniqueCenter (F : TorusVarietyWithBoundary k K j) (w : SeminormPoint k K) (R₀ : Subalgebra k K) : Prop where
  tube : w ∈ F.tube F.X
  mem : R₀ ∈ F.X
  cen : w.HasCenterOn R₀
  uniq : ∀ R₁ ∈ F.X, w.HasCenterOn R₁ → R₁ = R₀
def HasCenterInNormalizedBlowup (F : TorusVarietyWithBoundary k K j) (I : IdealSheaf k K) (w : SeminormPoint k K) (S : Subalgebra k K) : Prop := S ∈ normalizedBlowup F.X I ∧ w.HasCenterOn S

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  refine ⟨fun h => mem_of_mem_span_of_subset (S := R) (by simp) x h, fun h => mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩⟩

theorem exists_hasUniqueCenter (H : LocalResolutionHypotheses k) {w} (hw : w ∈ F.tube F.X) : ∃ R₀, HasUniqueCenter F w R₀ := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨-, -, -, a, b⟩ := H.nv K j F F.X (fun R => (R : Set K)) F.var F.inv
    (fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_one R).symm⟩)
    (fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.G.one⟩, fun R _ => (spanIn_one R).symm⟩)
  have := b w ⟨R, hR, c⟩ ⟨w.R, hw.1, rfl, one_mem _⟩
  exact ⟨R, hw, hR, c, fun R₁ h1 c1 => this.unique ⟨a _ h1 (one_mem _), c1⟩ ⟨a _ hR (one_mem _), c⟩⟩

theorem exists_finite_spanIn_eq {W : BirationalSpace k K} (hW : F.G.IsCoveredByGradedCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p
theorem ideal_subset {W : BirationalSpace k K} (hW : F.G.IsCoveredByGradedCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a
theorem spanIn_eq_self {W : BirationalSpace k K} (hW : F.G.IsCoveredByGradedCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; unfold spanIn; rw [span_span]

theorem existsUnique_isCenterInBlowup (H : LocalResolutionHypotheses k) {w} (hw : w ∈ F.tube F.X) {I} (hI : F.IsAdmissibleIdeal F.X I) : ∃! S, HasCenterInNormalizedBlowup F I w S := by
  refine (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.2.2 w hw.2.2 ⟨w.R, hw.1, rfl, ?_⟩
  have : (1 : K) ∈ pullback F.X F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hI.2.2 _ hw.1 this
  rwa [one_pow, spanIn_eq_self F.inv hI.1 hw.1] at hn

variable {w : SeminormPoint k K} {R₀ : Subalgebra k K}
theorem HasUniqueCenter.le_of_isCenterInBlowup (C : HasUniqueCenter F w R₀) {I S} (h : HasCenterInNormalizedBlowup F I w S) : R₀ ≤ S := by
  obtain ⟨⟨R, hR, _, _, _, _, _, _, d⟩, c⟩ := h
  rw [← C.uniq R hR (hasCenter_of_dominates c d)]; exact d.1
theorem HasUniqueCenter.pullback_eq_span (C : HasUniqueCenter F w R₀) {S} (c : w.HasCenterOn S) (h : R₀ ≤ S) (J : IdealSheaf k K) :
    pullback F.X J S = (span S (J R₀) : Submodule S K) := by
  unfold GlobalPresentations.pullback spanIn
  congr 2
  ext f
  exact ⟨fun ⟨R, a, b, e⟩ => C.uniq R a (hasCenter_of_dominates c b) ▸ e, fun e => ⟨R₀, C.mem, dominates_of_le C.cen c h, e⟩⟩
theorem HasUniqueCenter.exists_eq_idealNorm_and_pos_and_le (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {J} (hJ : F.IsAdmissibleIdeal F.X J) :
    (∃ f ∈ J R₀, w.v f = idealNorm F.X J w) ∧ 0 < idealNorm F.X J w ∧ ∀ g ∈ J R₀, w.v g ≤ idealNorm F.X J w := by
  obtain ⟨T, t1, t2, ⟨f0, t3, -⟩, e⟩ := exists_finite_spanIn_eq F.inv hJ.1 C.mem
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image T w.v t1 ⟨f0, t3⟩
  have h1 : ∀ g ∈ J R₀, w.v g ≤ w.v f := fun g hg => (mem_and_toFun_le_of_mem_span C.cen t2 (w.nonneg f) hm g (by rwa [e] at hg)).2
  have hf' : f ∈ J R₀ := e ▸ subset_span hf
  have : idealNorm F.X J w = w.v f := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨R₀, C.mem, C.cen, f, hf', rfl⟩, ?_⟩
    rintro _ ⟨R, a, b, g, hg, rfl⟩
    exact h1 g (C.uniq R a b ▸ hg)
  obtain ⟨g, hg, hp⟩ := H.np K j F J hJ w C.tube R₀ C.mem C.cen
  rw [this]
  exact ⟨⟨f, hf', rfl⟩, hp.trans_le (h1 g hg), h1⟩
theorem HasUniqueCenter.isPrincipalSubmodule_of_isCenterInBlowup (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : HasCenterInNormalizedBlowup F I w S) : IsPrincipalSubmodule S (span S (I R₀)) := by
  obtain ⟨g, hg⟩ := (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.1 S h.1
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)] at hg
  exact ⟨g, SetLike.coe_injective hg⟩
theorem HasUniqueCenter.le_of_isPrincipalSubmodule (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I I' S S'} (hI : F.IsAdmissibleIdeal F.X I) (h : HasCenterInNormalizedBlowup F I w S) (h' : HasCenterInNormalizedBlowup F I' w S')
    (hp : IsPrincipalSubmodule S' (span S' (I R₀))) : S ≤ S' := by
  obtain ⟨⟨f, hf, e⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hI
  obtain ⟨g, hg⟩ := hp
  exact le_of_mem_normalizedBlowup_of_hasCenter C.uniq h.1 h.2 h'.2 (C.le_of_isCenterInBlowup h') (H.nn K _ _ _ h'.1) (ideal_subset F.inv hI.1 C.mem) hf (e ▸ p) hg
theorem IsPrincipalSubmodule.of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} (p : IsPrincipalSubmodule R (span R A)) : IsPrincipalSubmodule S (span S A) := by
  obtain ⟨g, e⟩ := p
  exact ⟨g, by rw [← span_span_of_le h, e, span_span_of_le h]⟩
theorem HasUniqueCenter.isMonomialSubmodule_of_isPrincipalSubmodule (hπ : BoundaryIdealPrincipal F) (C : HasUniqueCenter F w R₀) {J S} (hJ : F.IsAdmissibleIdeal F.X J) (c : w.HasCenterOn S) (h : R₀ ≤ S)
    (hp : IsPrincipalSubmodule S (span S (J R₀))) : IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) S (span S (J R₀)) := by
  obtain ⟨g, hg⟩ := hp
  have hs := ideal_subset F.inv hJ.1 C.mem
  refine ⟨{g}, Set.singleton_subset_iff.2 ⟨mem_of_mem_span_of_subset (fun x hx => h (hs hx)) g (hg ▸ mem_span_singleton_self g), ?_, ?_⟩, hg⟩
  · rintro rfl
    obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq F.inv hJ.1 C.mem
    have : f ∈ span S (J R₀) := subset_span (e ▸ subset_span hf)
    rw [hg] at this; simp at this; exact f0 this
  · obtain ⟨p, e⟩ := hπ R₀ C.mem
    have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
    obtain ⟨p0, n, hn⟩ := hJ.2.2 R₀ C.mem (show p ∈ _ by rw [C.pullback_eq_span C.cen le_rfl]; exact subset_span hp)
    rw [C.pullback_eq_span c h, e, spanIn, span_span_of_le h]
    intro f hf
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
    refine ⟨mul_mem s.2 (h p0), n, ?_⟩
    have : p ^ n ∈ span S {g} := by rw [← hg, ← span_span_of_le h]; exact subset_span hn
    rw [smul_pow]
    exact smul_mem (span S {g}) _ this
theorem HasUniqueCenter.isMonomialSubmodule_of_le (C : HasUniqueCenter F w R₀) {R S} (cR : w.HasCenterOn R) (c : w.HasCenterOn S) (h0 : R₀ ≤ R) (h : R ≤ S) (hπ : BoundaryIdealPrincipal F)
    {A : Set K} (m : IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) R (span R A)) : IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) S (span S A) := by
  obtain ⟨T, a, e⟩ := m
  refine ⟨T, fun g hg => ⟨h (a hg).1, (a hg).2.1, ?_⟩, by rw [← span_span_of_le h, e, span_span_of_le h]⟩
  obtain ⟨p, e⟩ := hπ R₀ C.mem
  have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
  obtain ⟨p0, n, hn⟩ := (a hg).2.2 (show p ∈ _ by rw [C.pullback_eq_span cR h0]; exact subset_span hp)
  rw [C.pullback_eq_span c (h0.trans h), e, spanIn, span_span_of_le (h0.trans h)]
  intro f hf
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
  refine ⟨mul_mem s.2 (h p0), n, ?_⟩
  have : p ^ n ∈ span S {g} := by rw [← span_span_of_le h]; exact subset_span hn
  rw [smul_pow]
  exact smul_mem (span S {g}) _ this
theorem HasUniqueCenter.modelControlsIdealAt_of_isMonomialSubmodule (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (h : HasCenterInNormalizedBlowup F I w S)
    (g : IsLogRegular (GlobalPresentations.pullback F.X F.π) S) (m : IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) S (span S (J R₀))) : ModelControlsIdealAt F I J w := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨-, p, hm⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  have := (H.ms K j F _ S T ⟨I, hI, rfl⟩ h.1 g a).2 w C.tube h.2 _ p.le fun f hf =>
    (mem_and_toFun_le_of_mem_span h.2 (fun x hx => C.le_of_isCenterInBlowup h (ideal_subset F.inv hJ.1 C.mem hx)) p.le hm f (e ▸ subset_span hf)).2
  refine ⟨S, h.1, h.2, ?_⟩
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; exact this
theorem HasUniqueCenter.modelControlsIdealAt_iff_taylorGaussNormLe (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : HasCenterInNormalizedBlowup F I w S) (J) :
    ModelControlsIdealAt F I J w ↔ TaylorGaussNormLe (GlobalPresentations.pullback F.X F.π) w S (span S (J R₀) : Submodule S K) (idealNorm F.X J w) := by
  rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]
  exact ⟨fun ⟨R, a, b, c⟩ => (existsUnique_isCenterInBlowup H C.tube hI).unique ⟨a, b⟩ h ▸ c, fun c => ⟨S, h.1, h.2, c⟩⟩
theorem HasUniqueCenter.isLogRegular_of_modelControlsIdealAt (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (h : HasCenterInNormalizedBlowup F I w S) (s : ModelControlsIdealAt F I J w) :
    IsLogRegular (GlobalPresentations.pullback F.X F.π) S := ⟨((C.modelControlsIdealAt_iff_taylorGaussNormLe H hI h J).1 s).choose⟩
theorem HasUniqueCenter.isLogRegular_of_le_of_isMonomialSubmodule (H : LocalResolutionHypotheses k) (C : HasUniqueCenter F w R₀) {I I' R S} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (h : HasCenterInNormalizedBlowup F I w R)
    (h' : HasCenterInNormalizedBlowup F I' w S) (le : R ≤ S) (g : IsLogRegular (GlobalPresentations.pullback F.X F.π) R) (m : IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) R (span R (I' R₀))) :
    IsLogRegular (GlobalPresentations.pullback F.X F.π) S ∧ (∀ J, F.IsAdmissibleIdeal F.X J → (ModelControlsIdealAt F I J w ↔ ModelControlsIdealAt F I' J w)) ∧
    ∀ (J : IdealSheaf k K) B, F.IsAdmissibleIdeal F.X J → IsTaylorCoeffIdeal (GlobalPresentations.pullback F.X F.π) R (span R (J R₀) : Submodule R K) B →
      IsMonomialSubmodule (GlobalPresentations.pullback F.X F.π) S (span S (J R₀)) → span S B = span S (J R₀) := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨g', m, s⟩ := H.ll K j F I I' R S hI hI' h.1 h'.1 (dominates_of_le h.2 h'.2 le) g
    ⟨T, a, by rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; rfl⟩
  have sub : ∀ J, F.IsAdmissibleIdeal F.X J → ((span R (J R₀) : Submodule R K) : Set K) ⊆ R := fun J hJ =>
    mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (ideal_subset F.inv hJ.1 C.mem hx)
  refine ⟨g', fun J hJ => ?_, fun J B hJ hB ⟨T', a', e'⟩ => ?_⟩
  · rw [C.modelControlsIdealAt_iff_taylorGaussNormLe H hI h, C.modelControlsIdealAt_iff_taylorGaussNormLe H hI' h', s w C.tube h'.2 _ (sub J hJ) _ (C.exists_eq_idealNorm_and_pos_and_le H hJ).2.1.le, spanIn, span_span_of_le le]
  · have := m _ _ (sub J hJ) hB
    rw [spanIn, span_span_of_le le, e'] at this
    rw [e']
    exact SetLike.coe_injective ((H.ms K j F _ S T' ⟨I', hI', rfl⟩ h'.1 g' a').1 _ this)
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
