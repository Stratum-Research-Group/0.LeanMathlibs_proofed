import Desingularization.SemistableReduction.Patching.ModelCenter
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u

namespace DominatedCenters
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) :
    ∃ R₀ ∈ F.X, Desingularization.LogRegularModels.Dominates R R₀ ∧ BirationalAlgebra.IsLocalSubalgebra R ∧ R₀ ≤ R ∧
      ∀ J : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.pullback F.X J R = ((span R (J R₀) : Submodule R K) : Set K) := by
  obtain ⟨R₀, h0, -, -, -, A, -, hA, d⟩ := hR
  have hl : BirationalAlgebra.IsLocalSubalgebra R := (L.base.spec_iff.1 hA).1
  exact ⟨R₀, h0, d, hl, d.1, fun J => L.idls.pull_at F.var h0 hl d⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.hasUniqueCenter_and_hasCenter_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {R R₀ : Subalgebra k K} (h0 : R₀ ∈ F.X) (d : Desingularization.LogRegularModels.Dominates R R₀) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w ∈ F.tube {R}) : IsUniqueCenterInTube F w R₀ ∧ w.HasCenter R := by
  obtain ⟨h1, h2, R', hR', c⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  have c0 := hasCenter_of_dominates c d
  exact ⟨⟨⟨h1, h2, R₀, h0, c0⟩, h0, c0, fun R₁ hR₁ c1 => L.valuation_point.cen_uniq F.var hR₁ h0 c1 c0⟩, c⟩

end DominatedCenters
open Desingularization.SemistableReduction.Cubes.DominatedCenters
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsUnique_isModelCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnNormalizedBlowup F s w R := by
  intro K _ _ j F s w hs hw
  exact _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup L.resolutionHypotheses_of_logRegularChartProperties hw hs

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.dominates_iff_isPrincipalAt_of_isModelCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnNormalizedBlowup F s w R → IsCenterOnNormalizedBlowup F s' w S → (Desingularization.LogRegularModels.Dominates S R ↔ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) S) := by
  intro K _ _ j F s s' w R S hs hs' hw hR hS
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  have hRS : R₀ ≤ S := C.le_of_isCenterInBlowup (I := s') hS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hS.2 hRS s)]
  constructor
  · intro d; exact IsPrincipalSubmodule.span_of_le d.1 (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hs hR)
  · intro p; exact dominates_of_hasCenter_of_le hR.2 hS.2 (C.le_of_isPrincipalSubmodule_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hs hR hS p)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isPrincipalAt_mulIdeal_iff (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → (IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X (mulIdeal a b)) R ↔ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) R) := by
  intro K _ _ j F s a b R hs ha hb hR
  obtain ⟨R₀, h0, d, hl, le, e⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), isPrincipalAt_iff_isPrincipalSubmodule (e a), isPrincipalAt_iff_isPrincipalSubmodule (e b), span_mulIdeal le]
  constructor
  · rintro ⟨g, hg⟩
    have g0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
      obtain ⟨fb, hfb, fb0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal hb h0
      have : fa * fb ∈ span R (a R₀) * span R (b R₀) := mul_mem_mul (subset_span hfa) (subset_span hfb)
      rw [hg] at this
      simp at this
      rcases this with h | h
      · exact fa0 h
      · exact fb0 h
    obtain ⟨x, -, hx⟩ := L.base.princ_factor hl g0 hg
    obtain ⟨y, -, hy⟩ := L.base.princ_factor hl g0 ((mul_comm _ _).trans hg)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨p, q⟩; exact p.mul q

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isPrincipalAt_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' → Desingularization.LogRegularModels.Dominates S R → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) S := by
  intro K _ _ j F s s' a R S hs hs' hR hS d hp
  obtain ⟨R₀, h0, dR, -, le, e⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup L hR
  obtain ⟨-, -, -, hlS, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup L hS
  have dS : Desingularization.LogRegularModels.Dominates S R₀ := ⟨le.trans d.1, dR.2.trans d.2⟩
  have eS : Desingularization.LogRegularModels.pullback F.X a S = ((span S (a R₀) : Submodule S K) : Set K) := L.idls.pull_at F.var h0 hlS dS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  rw [isPrincipalAt_iff_isPrincipalSubmodule eS]
  exact IsPrincipalSubmodule.span_of_le d.1 hp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_monomial_generator_of_isPrincipalAt (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R → ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, Desingularization.LogRegularModels.pullback F.X a R = Desingularization.LogRegularModels.spanIn R {m} ∧
      ∀ w ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w = w.v m := by
  intro K _ _ j F s a R hs ha hR hp
  obtain ⟨R₀, h0, d, hl, le, e⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  obtain ⟨g, hg⟩ := hp
  have sub : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (subset_of_isCoherentIdeal F.inv ha.1 h0 hx)
  have gN : g ∈ span R (a R₀) := by rw [hg]; exact mem_span_singleton_self g
  have gR : g ∈ R := mem_of_mem_span_of_subset sub g gN
  obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
  have g0 : g ≠ 0 := by
    rintro rfl
    have : fa ∈ span R (a R₀) := subset_span hfa
    rw [hg] at this
    simp at this
    exact fa0 this
  refine ⟨g, ⟨gR, g0, ?_⟩, by rw [e a, hg]; rfl, ?_⟩
  · rw [e F.π]
    refine span_subset_radical_of_pow_mem_span gR fun p hp => ⟨le (subset_of_isCoherentIdeal F.inv F.idl h0 hp), ?_⟩
    have hp' : p ∈ Desingularization.LogRegularModels.pullback F.X F.π R₀ := subset_span ⟨R₀, h0, ⟨le_rfl, subset_rfl⟩, hp⟩
    obtain ⟨-, n, hn⟩ := ha.2.2 R₀ h0 hp'
    refine ⟨n, ?_⟩
    rw [← hg, ← span_coe_span_of_le le]
    exact subset_span hn
  · intro w hw
    obtain ⟨C, c⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.hasUniqueCenter_and_hasCenter_of_dominates L h0 d hw
    obtain ⟨⟨f, hf, hfv⟩, pos, hle⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties ha
    apply le_antisymm
    · rw [← hfv]
      have : f ∈ span R {g} := by rw [← hg]; exact subset_span hf
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 this
      show w.v ((r : K) * g) ≤ w.v g
      rw [w.mul _ (c.1 r.2) _ (c.1 gR)]
      have := (c.2 r r.2).1
      nlinarith [w.nonneg r, w.nonneg g]
    · exact (toFun_le_of_mem_span c sub pos.le hle g gN).2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_of_isPrincipalAtCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a w}, IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → IsLogRegularAtCenterOnBlowup F s w → IsPrincipalAtCenterOnBlowup F s a w → ModelBoundsTaylorNorm F s a w := by
  intro K _ _ j F s a w hπ hs ha hw hg hpa
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  obtain ⟨R, hR, gR⟩ := hg
  obtain ⟨R', hR', pR'⟩ := hpa
  obtain rfl := (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup L.resolutionHypotheses_of_logRegularChartProperties hw hs).unique hR' hR
  have le := C.le_of_isCenterInBlowup hR'
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hR'.2 le a)] at pR'
  exact C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hs ha hR' gR (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ ha hR'.2 le pR')

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.pullback_subset_iff_idealNorm_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X (addIdeal a b)) R → w ∈ F.tube {R} →
    (Desingularization.LogRegularModels.pullback F.X b R ⊆ Desingularization.LogRegularModels.pullback F.X a R ↔ Desingularization.LogRegularModels.idealNorm F.X b w ≤ Desingularization.LogRegularModels.idealNorm F.X a w) := by
  intro K _ _ j F s a b R w hs ha hb hR hp hw
  obtain ⟨R₀, h0, d, hl, le, e⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.exists_dominated_mem_variety_of_mem_normalizedBlowup L hR
  obtain ⟨C, c⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DominatedCenters.hasUniqueCenter_and_hasCenter_of_dominates L h0 d hw
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), span_addIdeal le, ← span_union] at hp
  obtain ⟨g, hg⟩ := hp
  rw [e a, e b]
  have subA : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (subset_of_isCoherentIdeal F.inv ha.1 h0 hx)
  have subB : ∀ x ∈ b R₀, x ∈ R := fun x hx => le (subset_of_isCoherentIdeal F.inv hb.1 h0 hx)
  obtain ⟨⟨fa, hfa, hfav⟩, posa, lea⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties ha
  obtain ⟨⟨fb, hfb, hfbv⟩, posb, leb⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hb
  constructor
  · intro hsub
    rw [← hfbv]
    exact (toFun_le_of_mem_span c subA posa.le lea fb (hsub (subset_span hfb))).2
  · intro hle
    have gN : g ∈ span R (a R₀ ∪ b R₀) := by rw [hg]; exact mem_span_singleton_self g
    have vg := toFun_le_of_mem_span c (Set.union_subset subA subB) posa.le
      (by rintro x (hx | hx); exacts [lea x hx, (leb x hx).trans hle]) g gN
    have fN : fa ∈ span R (a R₀ ∪ b R₀) := subset_span (Or.inl hfa)
    have eq := eq_span_singleton_of_toFun_le c hg vg.1 fN (by rw [hfav]; exact posa) (by rw [hfav]; exact vg.2)
    intro x hx
    have hx' : x ∈ span R (a R₀ ∪ b R₀) := span_mono Set.subset_union_right hx
    rw [eq] at hx'
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx'
    exact smul_mem _ r (subset_span hfa)
end Desingularization.SemistableReduction.Cubes
