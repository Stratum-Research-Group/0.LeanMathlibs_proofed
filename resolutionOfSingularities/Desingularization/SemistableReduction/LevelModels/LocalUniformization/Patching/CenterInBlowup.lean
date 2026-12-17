import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

structure HasUniqueCenterIn (F : EquivariantVarietyWithBoundary vk K j) (w : SeminormPoint vk K) (R₀ : Subalgebra vk.integer K) : Prop where
  tube : w ∈ F.tube F.X
  mem : R₀ ∈ F.X
  cen : w.HasCenter R₀
  uniq : ∀ R₁ ∈ F.X, w.HasCenter R₁ → R₁ = R₀
def IsCenterInBlowup (F : EquivariantVarietyWithBoundary vk K j) (I : IdealSheaf vk K) (w : SeminormPoint vk K) (S : Subalgebra vk.integer K) : Prop := S ∈ normalizedBlowup F.X I ∧ w.HasCenter S

theorem span_one (R : Subalgebra vk.integer K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {1} = (R : Set K) := by
  ext x
  refine ⟨fun h => mem_of_mem_span_of_subset (S := R) (by simp) x h, fun h => mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩⟩

theorem exists_hasUniqueCenterIn (H : StandingHypotheses vk) {w} (hw : w ∈ F.tube F.X) : ∃ R₀, HasUniqueCenterIn F w R₀ := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨-, -, -, a, b⟩ := H.nv K j F F.X (fun R => (R : Set K)) F.var F.inv
    (fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => (span_one R).symm⟩)
    (fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.G.one⟩, fun R _ => (span_one R).symm⟩)
  have := b w ⟨R, hR, c⟩ ⟨w.R, hw.1, rfl, one_mem _⟩
  exact ⟨R, hw, hR, c, fun R₁ h1 c1 => this.unique ⟨a _ h1 (one_mem _), c1⟩ ⟨a _ hR (one_mem _), c⟩⟩

theorem exists_finite_span_eq_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : F.G.IsCoveredByHomogeneousCharts W) {J} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p
theorem apply_subset_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : F.G.IsCoveredByHomogeneousCharts W) {J} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a
theorem span_apply_eq_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : F.G.IsCoveredByHomogeneousCharts W) {J} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf hW hJ hR
  rw [e]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_span]

theorem existsUnique_isCenterInBlowup (H : StandingHypotheses vk) {w} (hw : w ∈ F.tube F.X) {I} (hI : F.IsAdmissibleIdeal F.X I) : ∃! S, IsCenterInBlowup F I w S := by
  refine (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.2.2 w hw.2.2 ⟨w.R, hw.1, rfl, ?_⟩
  have : (1 : K) ∈ pullback F.X F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hI.2.2 _ hw.1 this
  rwa [one_pow, span_apply_eq_of_isCoherentIdealSheaf F.inv hI.1 hw.1] at hn

variable {w : SeminormPoint vk K} {R₀ : Subalgebra vk.integer K}
theorem HasUniqueCenterIn.le_of_center (C : HasUniqueCenterIn F w R₀) {I S} (h : IsCenterInBlowup F I w S) : R₀ ≤ S := by
  obtain ⟨⟨R, hR, _, _, _, _, _, _, d⟩, c⟩ := h
  rw [← C.uniq R hR (hasCenter_of_dominates c d)]; exact d.1
theorem HasUniqueCenterIn.pullback_eq_span (C : HasUniqueCenterIn F w R₀) {S} (c : w.HasCenter S) (h : R₀ ≤ S) (J : IdealSheaf vk K) :
    pullback F.X J S = (Submodule.span S (J R₀) : Submodule S K) := by
  unfold GlobalPrincipalization.pullback Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 2
  ext f
  exact ⟨fun ⟨R, a, b, e⟩ => C.uniq R a (hasCenter_of_dominates c b) ▸ e, fun e => ⟨R₀, C.mem, dominates_of_le C.cen c h, e⟩⟩
theorem HasUniqueCenterIn.exists_toFun_eq_idealNorm_and_le (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {J} (hJ : F.IsAdmissibleIdeal F.X J) :
    (∃ f ∈ J R₀, w.v f = idealNorm F.X J w) ∧ 0 < idealNorm F.X J w ∧ ∀ g ∈ J R₀, w.v g ≤ idealNorm F.X J w := by
  obtain ⟨T, t1, t2, ⟨f0, t3, -⟩, e⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf F.inv hJ.1 C.mem
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image T w.v t1 ⟨f0, t3⟩
  have h1 : ∀ g ∈ J R₀, w.v g ≤ w.v f := fun g hg => (toFun_le_of_mem_span C.cen t2 (w.nonneg f) hm g (by rwa [e] at hg)).2
  have hf' : f ∈ J R₀ := e ▸ subset_span hf
  have : idealNorm F.X J w = w.v f := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨R₀, C.mem, C.cen, f, hf', rfl⟩, ?_⟩
    rintro _ ⟨R, a, b, g, hg, rfl⟩
    exact h1 g (C.uniq R a b ▸ hg)
  obtain ⟨g, hg, hp⟩ := H.np K j F J hJ w C.tube R₀ C.mem C.cen
  rw [this]
  exact ⟨⟨f, hf', rfl⟩, hp.trans_le (h1 g hg), h1⟩
theorem HasUniqueCenterIn.isPrincipalSubmodule_span_of_isCenterInBlowup (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsCenterInBlowup F I w S) : IsPrincipalSubmodule S (Submodule.span S (I R₀)) := by
  obtain ⟨g, hg⟩ := (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.1 S h.1
  rw [C.pullback_eq_span h.2 (C.le_of_center h)] at hg
  exact ⟨g, SetLike.coe_injective hg⟩
theorem HasUniqueCenterIn.le_of_isPrincipalSubmodule (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I I' S S'} (hI : F.IsAdmissibleIdeal F.X I) (h : IsCenterInBlowup F I w S) (h' : IsCenterInBlowup F I' w S')
    (hp : IsPrincipalSubmodule S' (Submodule.span S' (I R₀))) : S ≤ S' := by
  obtain ⟨⟨f, hf, e⟩, p, -⟩ := C.exists_toFun_eq_idealNorm_and_le H hI
  obtain ⟨g, hg⟩ := hp
  exact le_of_mem_normalizedBlowup_of_hasCenter C.uniq h.1 h.2 h'.2 (C.le_of_center h') (H.nn K _ _ _ h'.1) (apply_subset_of_isCoherentIdealSheaf F.inv hI.1 C.mem) hf (e ▸ p) hg
theorem IsPrincipalSubmodule.span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {A : Set K} (p : IsPrincipalSubmodule R (Submodule.span R A)) : IsPrincipalSubmodule S (Submodule.span S A) := by
  obtain ⟨g, e⟩ := p
  exact ⟨g, by rw [← span_span_of_le h, e, span_span_of_le h]⟩
theorem HasUniqueCenterIn.isMonomialSubmodule_of_isPrincipalSubmodule (hπ : BoundaryIdealIsPrincipal F) (C : HasUniqueCenterIn F w R₀) {J S} (hJ : F.IsAdmissibleIdeal F.X J) (c : w.HasCenter S) (h : R₀ ≤ S)
    (hp : IsPrincipalSubmodule S (Submodule.span S (J R₀))) : IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) S (Submodule.span S (J R₀)) := by
  obtain ⟨g, hg⟩ := hp
  have hs := apply_subset_of_isCoherentIdealSheaf F.inv hJ.1 C.mem
  refine ⟨{g}, Set.singleton_subset_iff.2 ⟨mem_of_mem_span_of_subset (fun x hx => h (hs hx)) g (hg ▸ mem_span_singleton_self g), ?_, ?_⟩, hg⟩
  · rintro rfl
    obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf F.inv hJ.1 C.mem
    have : f ∈ Submodule.span S (J R₀) := subset_span (e ▸ subset_span hf)
    rw [hg] at this; simp at this; exact f0 this
  · obtain ⟨p, e⟩ := hπ R₀ C.mem
    have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
    obtain ⟨p0, n, hn⟩ := hJ.2.2 R₀ C.mem (show p ∈ _ by rw [C.pullback_eq_span C.cen le_rfl]; exact subset_span hp)
    rw [C.pullback_eq_span c h, e, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le h]
    intro f hf
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
    refine ⟨mul_mem s.2 (h p0), n, ?_⟩
    have : p ^ n ∈ Submodule.span S {g} := by rw [← hg, ← span_span_of_le h]; exact subset_span hn
    rw [smul_pow]
    exact smul_mem (Submodule.span S {g}) _ this
theorem HasUniqueCenterIn.isMonomialSubmodule_span_of_le (C : HasUniqueCenterIn F w R₀) {R S} (cR : w.HasCenter R) (c : w.HasCenter S) (h0 : R₀ ≤ R) (h : R ≤ S) (hπ : BoundaryIdealIsPrincipal F)
    {A : Set K} (m : IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) R (Submodule.span R A)) : IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) S (Submodule.span S A) := by
  obtain ⟨T, a, e⟩ := m
  refine ⟨T, fun g hg => ⟨h (a hg).1, (a hg).2.1, ?_⟩, by rw [← span_span_of_le h, e, span_span_of_le h]⟩
  obtain ⟨p, e⟩ := hπ R₀ C.mem
  have hp : p ∈ F.π R₀ := e ▸ mem_span_singleton_self p
  obtain ⟨p0, n, hn⟩ := (a hg).2.2 (show p ∈ _ by rw [C.pullback_eq_span cR h0]; exact subset_span hp)
  rw [C.pullback_eq_span c (h0.trans h), e, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le (h0.trans h)]
  intro f hf
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
  refine ⟨mul_mem s.2 (h p0), n, ?_⟩
  have : p ^ n ∈ Submodule.span S {g} := by rw [← span_span_of_le h]; exact subset_span hn
  rw [smul_pow]
  exact smul_mem (Submodule.span S {g}) _ this
theorem HasUniqueCenterIn.modelBoundsIdealAt_of_isMonomialSubmodule (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (h : IsCenterInBlowup F I w S)
    (g : HasLogCoordinates (GlobalPrincipalization.pullback F.X F.π) S) (m : IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) S (Submodule.span S (J R₀))) : ModelBoundsIdealAt F I J w := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨-, p, hm⟩ := C.exists_toFun_eq_idealNorm_and_le H hJ
  have := (H.ms K j F _ S T ⟨I, hI, rfl⟩ h.1 g a).2 w C.tube h.2 _ p.le fun f hf =>
    (toFun_le_of_mem_span h.2 (fun x hx => C.le_of_center h (apply_subset_of_isCoherentIdealSheaf F.inv hJ.1 C.mem hx)) p.le hm f (e ▸ subset_span hf)).2
  refine ⟨S, h.1, h.2, ?_⟩
  rw [C.pullback_eq_span h.2 (C.le_of_center h), e]; exact this
theorem HasUniqueCenterIn.modelBoundsIdealAt_iff_taylorBoundedBy (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsCenterInBlowup F I w S) (J) :
    ModelBoundsIdealAt F I J w ↔ TaylorBoundedBy (GlobalPrincipalization.pullback F.X F.π) w S (Submodule.span S (J R₀) : Submodule S K) (idealNorm F.X J w) := by
  rw [← C.pullback_eq_span h.2 (C.le_of_center h)]
  exact ⟨fun ⟨R, a, b, c⟩ => (existsUnique_isCenterInBlowup H C.tube hI).unique ⟨a, b⟩ h ▸ c, fun c => ⟨S, h.1, h.2, c⟩⟩
theorem HasUniqueCenterIn.good_pullback (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsCenterInBlowup F I w S) (s : ModelBoundsIdealAt F I J w) :
    HasLogCoordinates (GlobalPrincipalization.pullback F.X F.π) S := ⟨((C.modelBoundsIdealAt_iff_taylorBoundedBy H hI h J).1 s).choose⟩
theorem HasUniqueCenterIn.hasLogCoordinates_of_le_of_isMonomialSubmodule (H : StandingHypotheses vk) (C : HasUniqueCenterIn F w R₀) {I I' R S} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (h : IsCenterInBlowup F I w R)
    (h' : IsCenterInBlowup F I' w S) (le : R ≤ S) (g : HasLogCoordinates (GlobalPrincipalization.pullback F.X F.π) R) (m : IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) R (Submodule.span R (I' R₀))) :
    HasLogCoordinates (GlobalPrincipalization.pullback F.X F.π) S ∧ (∀ J, F.IsAdmissibleIdeal F.X J → (ModelBoundsIdealAt F I J w ↔ ModelBoundsIdealAt F I' J w)) ∧
    ∀ (J : IdealSheaf vk K) B, F.IsAdmissibleIdeal F.X J → IsLogDerivativeClosureOfSets (GlobalPrincipalization.pullback F.X F.π) R (Submodule.span R (J R₀) : Submodule R K) B →
      IsMonomialSubmodule (GlobalPrincipalization.pullback F.X F.π) S (Submodule.span S (J R₀)) → Submodule.span S B = Submodule.span S (J R₀) := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨g', m, s⟩ := H.ll K j F I I' R S hI hI' h.1 h'.1 (dominates_of_le h.2 h'.2 le) g
    ⟨T, a, by rw [C.pullback_eq_span h.2 (C.le_of_center h), e]; rfl⟩
  have sub : ∀ J, F.IsAdmissibleIdeal F.X J → ((Submodule.span R (J R₀) : Submodule R K) : Set K) ⊆ R := fun J hJ =>
    mem_of_mem_span_of_subset fun x hx => C.le_of_center h (apply_subset_of_isCoherentIdealSheaf F.inv hJ.1 C.mem hx)
  refine ⟨g', fun J hJ => ?_, fun J B hJ hB ⟨T', a', e'⟩ => ?_⟩
  · rw [C.modelBoundsIdealAt_iff_taylorBoundedBy H hI h, C.modelBoundsIdealAt_iff_taylorBoundedBy H hI' h', s w C.tube h'.2 _ (sub J hJ) _ (C.exists_toFun_eq_idealNorm_and_le H hJ).2.1.le, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le le]
  · have := m _ _ (sub J hJ) hB
    rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span_of_le le, e'] at this
    rw [e']
    exact SetLike.coe_injective ((H.ms K j F _ S T' ⟨I', hI', rfl⟩ h'.1 g' a').1 _ this)
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
