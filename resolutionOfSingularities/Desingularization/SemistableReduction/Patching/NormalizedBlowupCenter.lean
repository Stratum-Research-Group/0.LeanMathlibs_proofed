import Desingularization.SemistableReduction.Patching.MonomialSubmodule
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

structure IsUniqueCenterInTube (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (w : Desingularization.LogRegularModels.SeminormPoint k K) (R₀ : Subalgebra k K) : Prop where
  tube : w ∈ F.tube F.X
  mem : R₀ ∈ F.X
  cen : w.HasCenter R₀
  uniq : ∀ R₁ ∈ F.X, w.HasCenter R₁ → R₁ = R₀
def IsNormalizedBlowupCenterChart (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (S : Subalgebra k K) : Prop := S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I ∧ w.HasCenter S

theorem spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  refine ⟨fun h => mem_of_mem_span_of_subset (S := R) (by simp) x h, fun h => mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩⟩

theorem exists_hasUniqueCenter (H : Hypotheses k) {w} (hw : w ∈ F.tube F.X) : ∃ R₀, IsUniqueCenterInTube F w R₀ := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨-, -, -, a, b⟩ := H.nv K j F F.X (fun R => (R : Set K)) F.var F.inv
    (fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_singleton_one R).symm⟩)
    (fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.G.one⟩, fun R _ => (spanIn_singleton_one R).symm⟩)
  have := b w ⟨R, hR, c⟩ ⟨w.R, hw.1, rfl, one_mem _⟩
  exact ⟨R, hw, hR, c, fun R₁ h1 c1 => this.unique ⟨a _ h1 (one_mem _), c1⟩ ⟨a _ hR (one_mem _), c⟩⟩

theorem exists_finite_spanIn_eq_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} (hW : F.G.IsCoveredByInvariantCharts W) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p
theorem subset_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} (hW : F.G.IsCoveredByInvariantCharts W) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a
theorem spanIn_eq_self_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} (hW : F.G.IsCoveredByInvariantCharts W) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    Desingularization.LogRegularModels.spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hJ hR
  rw [e]; unfold Desingularization.LogRegularModels.spanIn; rw [span_span]

theorem existsUnique_isCenterInBlowup (H : Hypotheses k) {w} (hw : w ∈ F.tube F.X) {I} (hI : F.IsAdmissibleIdeal F.X I) : ∃! S, IsNormalizedBlowupCenterChart F I w S := by
  refine (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.2.2 w hw.2.2 ⟨w.R, hw.1, rfl, ?_⟩
  have : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hI.2.2 _ hw.1 this
  rwa [one_pow, spanIn_eq_self_of_isCoherentIdeal F.inv hI.1 hw.1] at hn

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K}
theorem IsUniqueCenterInTube.le_of_isCenterInBlowup (C : IsUniqueCenterInTube F w R₀) {I S} (h : IsNormalizedBlowupCenterChart F I w S) : R₀ ≤ S := by
  obtain ⟨⟨R, hR, _, _, _, _, _, _, d⟩, c⟩ := h
  rw [← C.uniq R hR (hasCenter_of_dominates c d)]; exact d.1
theorem IsUniqueCenterInTube.pullback_eq_span (C : IsUniqueCenterInTube F w R₀) {S} (c : w.HasCenter S) (h : R₀ ≤ S) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback F.X J S = (span S (J R₀) : Submodule S K) := by
  unfold Desingularization.LogRegularModels.pullback Desingularization.LogRegularModels.spanIn
  congr 2
  ext f
  exact ⟨fun ⟨R, a, b, e⟩ => C.uniq R a (hasCenter_of_dominates c b) ▸ e, fun e => ⟨R₀, C.mem, dominates_of_hasCenter_of_le C.cen c h, e⟩⟩
theorem IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {J} (hJ : F.IsAdmissibleIdeal F.X J) :
    (∃ f ∈ J R₀, w.v f = Desingularization.LogRegularModels.idealNorm F.X J w) ∧ 0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ ∀ g ∈ J R₀, w.v g ≤ Desingularization.LogRegularModels.idealNorm F.X J w := by
  obtain ⟨T, t1, t2, ⟨f0, t3, -⟩, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.inv hJ.1 C.mem
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image T w.v t1 ⟨f0, t3⟩
  have h1 : ∀ g ∈ J R₀, w.v g ≤ w.v f := fun g hg => (toFun_le_of_mem_span C.cen t2 (w.nonneg f) hm g (by rwa [e] at hg)).2
  have hf' : f ∈ J R₀ := e ▸ subset_span hf
  have : Desingularization.LogRegularModels.idealNorm F.X J w = w.v f := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨R₀, C.mem, C.cen, f, hf', rfl⟩, ?_⟩
    rintro _ ⟨R, a, b, g, hg, rfl⟩
    exact h1 g (C.uniq R a b ▸ hg)
  obtain ⟨g, hg, hp⟩ := H.np K j F J hJ w C.tube R₀ C.mem C.cen
  rw [this]
  exact ⟨⟨f, hf', rfl⟩, hp.trans_le (h1 g hg), h1⟩
theorem IsUniqueCenterInTube.isPrincipalSubmodule_of_isCenterInBlowup (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) : IsPrincipalSubmodule S (span S (I R₀)) := by
  obtain ⟨g, hg⟩ := (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.1 S h.1
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)] at hg
  exact ⟨g, SetLike.coe_injective hg⟩
theorem IsUniqueCenterInTube.le_of_isPrincipalSubmodule (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I I' S S'} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (h' : IsNormalizedBlowupCenterChart F I' w S')
    (hp : IsPrincipalSubmodule S' (span S' (I R₀))) : S ≤ S' := by
  obtain ⟨⟨f, hf, e⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hI
  obtain ⟨g, hg⟩ := hp
  exact le_of_mem_normalizedBlowup_of_hasCenter C.uniq h.1 h.2 h'.2 (C.le_of_isCenterInBlowup h') (H.nn K _ _ _ h'.1) (subset_of_isCoherentIdeal F.inv hI.1 C.mem) hf (e ▸ p) hg
theorem IsPrincipalSubmodule.span_of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} (p : IsPrincipalSubmodule R (span R A)) : IsPrincipalSubmodule S (span S A) := by
  obtain ⟨g, e⟩ := p
  exact ⟨g, by rw [← span_coe_span_of_le h, e, span_coe_span_of_le h]⟩
theorem IsUniqueCenterInTube.isMonomialSubmodule_of_isPrincipalSubmodule (hπ : IsPrincipalUniformizer F) (C : IsUniqueCenterInTube F w R₀) {J S} (hJ : F.IsAdmissibleIdeal F.X J) (c : w.HasCenter S) (h : R₀ ≤ S)
    (hp : IsPrincipalSubmodule S (span S (J R₀))) : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (J R₀)) := by
  obtain ⟨g, hg⟩ := hp
  have hs := subset_of_isCoherentIdeal F.inv hJ.1 C.mem
  refine ⟨{g}, Set.singleton_subset_iff.2 ⟨mem_of_mem_span_of_subset (fun x hx => h (hs hx)) g (hg ▸ mem_span_singleton_self g), ?_, ?_⟩, hg⟩
  · rintro rfl
    obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.inv hJ.1 C.mem
    have : f ∈ span S (J R₀) := subset_span (e ▸ subset_span hf)
    rw [hg] at this; simp at this; exact f0 this
  · obtain ⟨p, e⟩ := hπ R₀ C.mem
    have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
    obtain ⟨p0, n, hn⟩ := hJ.2.2 R₀ C.mem (show p ∈ _ by rw [C.pullback_eq_span C.cen le_rfl]; exact subset_span hp)
    rw [C.pullback_eq_span c h, e, Desingularization.LogRegularModels.spanIn, span_coe_span_of_le h]
    intro f hf
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
    refine ⟨mul_mem s.2 (h p0), n, ?_⟩
    have : p ^ n ∈ span S {g} := by rw [← hg, ← span_coe_span_of_le h]; exact subset_span hn
    rw [smul_pow]
    exact smul_mem (span S {g}) _ this
theorem IsUniqueCenterInTube.isMonomialSubmodule_span_of_le (C : IsUniqueCenterInTube F w R₀) {R S} (cR : w.HasCenter R) (c : w.HasCenter S) (h0 : R₀ ≤ R) (h : R ≤ S) (hπ : IsPrincipalUniformizer F)
    {A : Set K} (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R A)) : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S A) := by
  obtain ⟨T, a, e⟩ := m
  refine ⟨T, fun g hg => ⟨h (a hg).1, (a hg).2.1, ?_⟩, by rw [← span_coe_span_of_le h, e, span_coe_span_of_le h]⟩
  obtain ⟨p, e⟩ := hπ R₀ C.mem
  have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
  obtain ⟨p0, n, hn⟩ := (a hg).2.2 (show p ∈ _ by rw [C.pullback_eq_span cR h0]; exact subset_span hp)
  rw [C.pullback_eq_span c (h0.trans h), e, Desingularization.LogRegularModels.spanIn, span_coe_span_of_le (h0.trans h)]
  intro f hf
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
  refine ⟨mul_mem s.2 (h p0), n, ?_⟩
  have : p ^ n ∈ span S {g} := by rw [← span_coe_span_of_le h]; exact subset_span hn
  rw [smul_pow]
  exact smul_mem (span S {g}) _ this
theorem IsUniqueCenterInTube.modelBoundsTaylorNorm_of_isMonomialSubmodule (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (h : IsNormalizedBlowupCenterChart F I w S)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S) (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (J R₀))) : ModelBoundsTaylorNorm F I J w := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨-, p, hm⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  have := (H.ms K j F _ S T ⟨I, hI, rfl⟩ h.1 g a).2 w C.tube h.2 _ p.le fun f hf =>
    (toFun_le_of_mem_span h.2 (fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)) p.le hm f (e ▸ subset_span hf)).2
  refine ⟨S, h.1, h.2, ?_⟩
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; exact this
theorem IsUniqueCenterInTube.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (J) :
    ModelBoundsTaylorNorm F I J w ↔ GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w S (span S (J R₀) : Submodule S K) (Desingularization.LogRegularModels.idealNorm F.X J w) := by
  rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]
  exact ⟨fun ⟨R, a, b, c⟩ => (existsUnique_isCenterInBlowup H C.tube hI).unique ⟨a, b⟩ h ▸ c, fun c => ⟨S, h.1, h.2, c⟩⟩
theorem IsUniqueCenterInTube.isLogRegular_of_modelBoundsTaylorNorm (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (s : ModelBoundsTaylorNorm F I J w) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S := ⟨((C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe H hI h J).1 s).choose⟩
theorem IsUniqueCenterInTube.isLogRegular_of_le_of_isMonomialSubmodule (H : Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I I' R S} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (h : IsNormalizedBlowupCenterChart F I w R)
    (h' : IsNormalizedBlowupCenterChart F I' w S) (le : R ≤ S) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (I' R₀))) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ (∀ J, F.IsAdmissibleIdeal F.X J → (ModelBoundsTaylorNorm F I J w ↔ ModelBoundsTaylorNorm F I' J w)) ∧
    ∀ (J : Desingularization.LogRegularModels.IdealSheaf k K) B, F.IsAdmissibleIdeal F.X J → IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (J R₀) : Submodule R K) B →
      IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (J R₀)) → span S B = span S (J R₀) := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨g', m, s⟩ := H.ll K j F I I' R S hI hI' h.1 h'.1 (dominates_of_hasCenter_of_le h.2 h'.2 le) g
    ⟨T, a, by rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; rfl⟩
  have sub : ∀ J, F.IsAdmissibleIdeal F.X J → ((span R (J R₀) : Submodule R K) : Set K) ⊆ R := fun J hJ =>
    mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)
  refine ⟨g', fun J hJ => ?_, fun J B hJ hB ⟨T', a', e'⟩ => ?_⟩
  · rw [C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe H hI h, C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe H hI' h', s w C.tube h'.2 _ (sub J hJ) _ (C.exists_eq_idealNorm_and_pos_and_le H hJ).2.1.le, Desingularization.LogRegularModels.spanIn, span_coe_span_of_le le]
  · have := m _ _ (sub J hJ) hB
    rw [Desingularization.LogRegularModels.spanIn, span_coe_span_of_le le, e'] at this
    rw [e']
    exact SetLike.coe_injective ((H.ms K j F _ S T' ⟨I', hI', rfl⟩ h'.1 g' a').1 _ this)
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
