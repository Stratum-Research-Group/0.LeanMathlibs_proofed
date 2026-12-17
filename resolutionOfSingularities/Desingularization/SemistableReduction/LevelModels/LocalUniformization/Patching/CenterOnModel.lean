import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u

namespace NormalizedBlowupCenters
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem exists_dominated_of_mem_normalizedBlowup (L : AlgebraicLemmas vk) {s : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup F.X s) :
    ∃ R₀ ∈ F.X, Dominates R R₀ ∧ CommutativeAlgebra.IsLocalSubalgebra R ∧ R₀ ≤ R ∧
      ∀ J : IdealSheaf vk K, GlobalPrincipalization.pullback F.X J R = ((Submodule.span R (J R₀) : Submodule R K) : Set K) := by
  obtain ⟨R₀, h0, -, -, -, A, -, hA, d⟩ := hR
  have hl : CommutativeAlgebra.IsLocalSubalgebra R := (L.base.spec_iff.1 hA).1
  exact ⟨R₀, h0, d, hl, d.1, fun J => L.idls.pull_at F.var h0 hl d⟩

theorem isPrincipalAt_iff_isPrincipalSubmodule {R : Subalgebra vk.integer K} {J : IdealSheaf vk K} {N : Submodule R K} (e : J R = (N : Set K)) :
    IsPrincipalAt J R ↔ IsPrincipalSubmodule R N := by
  constructor
  · rintro ⟨g, hg⟩
    rw [e] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [e, hg]; rfl⟩

theorem exists_ne_zero_mem_of_isAdmissibleIdeal {J : IdealSheaf vk K} (hJ : F.IsAdmissibleIdeal F.X J) {R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ F.X) : ∃ f ∈ J R₀, f ≠ 0 := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf F.inv hJ.1 h0
  exact ⟨f, e ▸ subset_span hf, f0⟩

theorem hasUniqueCenterIn_and_hasCenter_of_mem_tube (L : AlgebraicLemmas vk) {R R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ F.X) (d : Dominates R R₀) {w : SeminormPoint vk K}
    (hw : w ∈ F.tube {R}) : HasUniqueCenterIn F w R₀ ∧ w.HasCenter R := by
  obtain ⟨h1, h2, R', hR', c⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  have c0 := hasCenter_of_dominates c d
  exact ⟨⟨⟨h1, h2, R₀, h0, c0⟩, h0, c0, fun R₁ hR₁ c1 => L.valuation_point.cen_uniq F.var hR₁ h0 c1 c0⟩, c⟩

theorem span_subset_radical_of_pow_mem_span {R : Subalgebra vk.integer K} {A : Set K} {g : K} (hg : g ∈ R)
    (hA : ∀ p ∈ A, p ∈ R ∧ ∃ n : ℕ, p ^ n ∈ Submodule.span R {g}) :
    ((Submodule.span R A : Submodule R K) : Set K) ⊆ radical R {g} := by
  let I : Ideal R := Ideal.span {⟨g, hg⟩}
  have key : ∀ x : R, x ∈ I ↔ (x : K) ∈ Submodule.span R {g} := by
    intro x
    rw [Ideal.mem_span_singleton', mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, h⟩; exact ⟨a, Subtype.ext h⟩
  have P : ∀ f ∈ Submodule.span R A, ∃ x : R, (x : K) = f ∧ x ∈ I.radical := by
    intro f hf
    induction hf using span_induction with
    | mem p hp =>
      obtain ⟨pR, n, hn⟩ := hA p hp
      exact ⟨⟨p, pR⟩, rfl, n, (key _).2 (by rw [SubmonoidClass.coe_pow]; exact hn)⟩
    | zero => exact ⟨0, by simp, zero_mem _⟩
    | add x y _ _ a b =>
      obtain ⟨x', rfl, hx⟩ := a
      obtain ⟨y', rfl, hy⟩ := b
      exact ⟨x' + y', by simp, add_mem hx hy⟩
    | smul r x _ a =>
      obtain ⟨x', rfl, hx⟩ := a
      exact ⟨r * x', rfl, Ideal.mul_mem_left _ _ hx⟩
  intro f hf
  obtain ⟨x, rfl, n, hn⟩ := P f hf
  refine ⟨x.2, n, ?_⟩
  have := (key _).1 hn
  rw [SubmonoidClass.coe_pow] at this
  exact this
end NormalizedBlowupCenters
open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.NormalizedBlowupCenters
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsUnique_isCenterOnModel (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnModel F s w R := by
  intro K _ _ j F s w hs hw
  exact existsUnique_isCenterInBlowup L.standing_hypotheses hw hs

theorem dominates_iff_isPrincipalAt_of_isCenterOnModel (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnModel F s w R → IsCenterOnModel F s' w S → (Dominates S R ↔ IsPrincipalAt (pullback F.X s) S) := by
  intro K _ _ j F s s' w R S hs hs' hw hR hS
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn L.standing_hypotheses hw
  have hRS : R₀ ≤ S := C.le_of_center (I := s') hS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hS.2 hRS s)]
  constructor
  · intro d; exact IsPrincipalSubmodule.span_of_le d.1 (C.isPrincipalSubmodule_span_of_isCenterInBlowup L.standing_hypotheses hs hR)
  · intro p; exact dominates_of_le hR.2 hS.2 (C.le_of_isPrincipalSubmodule L.standing_hypotheses hs hR hS p)

theorem isPrincipalAt_idealMul_iff (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → (IsPrincipalAt (pullback F.X (idealMul a b)) R ↔ IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R) := by
  intro K _ _ j F s a b R hs ha hb hR
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), isPrincipalAt_iff_isPrincipalSubmodule (e a), isPrincipalAt_iff_isPrincipalSubmodule (e b), span_idealMul le]
  constructor
  · rintro ⟨g, hg⟩
    have g0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
      obtain ⟨fb, hfb, fb0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal hb h0
      have : fa * fb ∈ Submodule.span R (a R₀) * Submodule.span R (b R₀) := mul_mem_mul (subset_span hfa) (subset_span hfb)
      rw [hg] at this
      simp at this
      rcases this with h | h
      · exact fa0 h
      · exact fb0 h
    obtain ⟨x, -, hx⟩ := L.base.princ_factor hl g0 hg
    obtain ⟨y, -, hy⟩ := L.base.princ_factor hl g0 ((mul_comm _ _).trans hg)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨p, q⟩; exact p.mul q

theorem isPrincipalAt_of_dominates (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ normalizedBlowup F.X s → S ∈ normalizedBlowup F.X s' → Dominates S R → IsPrincipalAt (pullback F.X a) R → IsPrincipalAt (pullback F.X a) S := by
  intro K _ _ j F s s' a R S hs hs' hR hS d hp
  obtain ⟨R₀, h0, dR, -, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  obtain ⟨-, -, -, hlS, -, -⟩ := exists_dominated_of_mem_normalizedBlowup L hS
  have dS : Dominates S R₀ := ⟨le.trans d.1, dR.2.trans d.2⟩
  have eS : pullback F.X a S = ((Submodule.span S (a R₀) : Submodule S K) : Set K) := L.idls.pull_at F.var h0 hlS dS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  rw [isPrincipalAt_iff_isPrincipalSubmodule eS]
  exact IsPrincipalSubmodule.span_of_le d.1 hp

theorem exists_monomial_generator_of_isPrincipalAt (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X a) R → ∃ m ∈ monomials (pullback F.X F.π) R, pullback F.X a R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m} ∧
      ∀ w ∈ F.tube {R}, idealNorm F.X a w = w.v m := by
  intro K _ _ j F s a R hs ha hR hp
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  obtain ⟨g, hg⟩ := hp
  have sub : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (apply_subset_of_isCoherentIdealSheaf F.inv ha.1 h0 hx)
  have gN : g ∈ Submodule.span R (a R₀) := by rw [hg]; exact mem_span_singleton_self g
  have gR : g ∈ R := mem_of_mem_span_of_subset sub g gN
  obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
  have g0 : g ≠ 0 := by
    rintro rfl
    have : fa ∈ Submodule.span R (a R₀) := subset_span hfa
    rw [hg] at this
    simp at this
    exact fa0 this
  refine ⟨g, ⟨gR, g0, ?_⟩, by rw [e a, hg]; rfl, ?_⟩
  · rw [e F.π]
    refine span_subset_radical_of_pow_mem_span gR fun p hp => ⟨le (apply_subset_of_isCoherentIdealSheaf F.inv F.idl h0 hp), ?_⟩
    have hp' : p ∈ pullback F.X F.π R₀ := subset_span ⟨R₀, h0, ⟨le_rfl, subset_rfl⟩, hp⟩
    obtain ⟨-, n, hn⟩ := ha.2.2 R₀ h0 hp'
    refine ⟨n, ?_⟩
    rw [← hg, ← span_span_of_le le]
    exact subset_span hn
  · intro w hw
    obtain ⟨C, c⟩ := hasUniqueCenterIn_and_hasCenter_of_mem_tube L h0 d hw
    obtain ⟨⟨f, hf, hfv⟩, pos, hle⟩ := C.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses ha
    apply le_antisymm
    · rw [← hfv]
      have : f ∈ Submodule.span R {g} := by rw [← hg]; exact subset_span hf
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 this
      show w.v ((r : K) * g) ≤ w.v g
      rw [w.mul _ (c.1 r.2) _ (c.1 gR)]
      have := (c.2 r r.2).1
      nlinarith [w.nonneg r, w.nonneg g]
    · exact (toFun_le_of_mem_span c sub pos.le hle g gN).2

theorem modelBoundsIdealAt_of_isPrincipalAtCenter (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a w}, BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → HasLogCoordinatesAtCenter F s w → IsPrincipalAtCenter F s a w → ModelBoundsIdealAt F s a w := by
  intro K _ _ j F s a w hπ hs ha hw hg hpa
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn L.standing_hypotheses hw
  obtain ⟨R, hR, gR⟩ := hg
  obtain ⟨R', hR', pR'⟩ := hpa
  obtain rfl := (existsUnique_isCenterInBlowup L.standing_hypotheses hw hs).unique hR' hR
  have le := C.le_of_center hR'
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hR'.2 le a)] at pR'
  exact C.modelBoundsIdealAt_of_isMonomialSubmodule L.standing_hypotheses hs ha hR' gR (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ ha hR'.2 le pR')

theorem pullback_subset_iff_idealNorm_le (L : AlgebraicLemmas vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X (idealAdd a b)) R → w ∈ F.tube {R} →
    (pullback F.X b R ⊆ pullback F.X a R ↔ idealNorm F.X b w ≤ idealNorm F.X a w) := by
  intro K _ _ j F s a b R w hs ha hb hR hp hw
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  obtain ⟨C, c⟩ := hasUniqueCenterIn_and_hasCenter_of_mem_tube L h0 d hw
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), span_idealAdd le, ← span_union] at hp
  obtain ⟨g, hg⟩ := hp
  rw [e a, e b]
  have subA : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (apply_subset_of_isCoherentIdealSheaf F.inv ha.1 h0 hx)
  have subB : ∀ x ∈ b R₀, x ∈ R := fun x hx => le (apply_subset_of_isCoherentIdealSheaf F.inv hb.1 h0 hx)
  obtain ⟨⟨fa, hfa, hfav⟩, posa, lea⟩ := C.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses ha
  obtain ⟨⟨fb, hfb, hfbv⟩, posb, leb⟩ := C.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses hb
  constructor
  · intro hsub
    rw [← hfbv]
    exact (toFun_le_of_mem_span c subA posa.le lea fb (hsub (subset_span hfb))).2
  · intro hle
    have gN : g ∈ Submodule.span R (a R₀ ∪ b R₀) := by rw [hg]; exact mem_span_singleton_self g
    have vg := toFun_le_of_mem_span c (Set.union_subset subA subB) posa.le
      (by rintro x (hx | hx); exacts [lea x hx, (leb x hx).trans hle]) g gN
    have fN : fa ∈ Submodule.span R (a R₀ ∪ b R₀) := subset_span (Or.inl hfa)
    have eq := eq_span_singleton_of_toFun_le c hg vg.1 fN (by rw [hfav]; exact posa) (by rw [hfav]; exact vg.2)
    intro x hx
    have hx' : x ∈ Submodule.span R (a R₀ ∪ b R₀) := span_mono Set.subset_union_right hx
    rw [eq] at hx'
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx'
    exact smul_mem _ r (subset_span hfa)
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
