import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

section
variable (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {S : Subalgebra Λ K} (hS : IsLocalSubalgebra S)
  (hSX : ∃ R ∈ X, Dominates S R)
include hI hX hS hSX

theorem stalkSpan_pullback_idealMul (I J : IdealSheaf Λ K) : stalkSpan (pullback X (idealMul I J)) S = stalkSpan (pullback X I) S * stalkSpan (pullback X J) S := by
  simp only [stalkSpan]
  rw [(hI.pull_ops hX hS hSX).1]
  exact stalkSpan_idealMul _ _ _

theorem stalkSpan_pullback_idealAdd (I J : IdealSheaf Λ K) : stalkSpan (pullback X (idealAdd I J)) S = stalkSpan (pullback X I) S ⊔ stalkSpan (pullback X J) S := by
  simp only [stalkSpan]
  rw [(hI.pull_ops hX hS hSX).2.1]
  exact stalkSpan_idealAdd _ _ _

theorem stalkSpan_pullback_idealPow (I : IdealSheaf Λ K) (n : ℕ) : stalkSpan (pullback X (idealPow I n)) S = stalkSpan (pullback X I) S ^ n := by
  simp only [stalkSpan]
  rw [(hI.pull_ops (J := I) hX hS hSX).2.2 n]
  exact stalkSpan_idealPow _ _ _
end

theorem pullback_eq_spanIn_singleton_iff {X : PointSpace Λ K} {J : IdealSheaf Λ K} {S : Subalgebra Λ K} {g : K} :
    pullback X J S = spanIn S {g} ↔ stalkSpan (pullback X J) S = Submodule.span S {g} := by
  rw [← coe_stalkSpan_pullback, spanIn_eq_span]
  exact SetLike.coe_set_eq

theorem stalkSpan_pullback_le_iff {X : PointSpace Λ K} {J1 J2 : IdealSheaf Λ K} {S : Subalgebra Λ K} :
    stalkSpan (pullback X J1) S ≤ stalkSpan (pullback X J2) S ↔ pullback X J1 S ⊆ pullback X J2 S := by
  rw [← coe_stalkSpan_pullback X J1, ← coe_stalkSpan_pullback X J2]
  exact SetLike.coe_subset_coe.symm

theorem exists_generator_mem_of_pullback_eq_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K} {R0 S : Subalgebra Λ K}
    (hR0 : R0 ∈ X) (hS : IsLocalSubalgebra S) (hd : Dominates S R0) {g : K} (h : pullback X J S = spanIn S {g}) (hg : g ≠ 0) :
    ∃ t ∈ J R0, t ≠ 0 ∧ pullback X J S = spanIn S {t} := by
  have e := hI.pull_at (J := J) hX hR0 hS hd
  rw [e] at h ⊢
  obtain ⟨t, ht, ht0, hts⟩ := hB.gen_of_princ hS hg h
  exact ⟨t, ht, ht0, hts⟩

theorem le_or_le_of_sup_eq_span_singleton (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) {R : Subalgebra Λ K} (hloc : IsLocalSubalgebra R) (N1 N2 : Submodule R K) {c : K}
    (h : N1 ⊔ N2 = Submodule.span R {c}) (hc : c ≠ 0) : N2 ≤ N1 ∨ N1 ≤ N2 := by
  have hS : spanIn R ((N1 : Set K) ∪ N2) = spanIn R {c} := by
    rw [spanIn_eq_span, spanIn_eq_span, Submodule.span_union, span_coe_submodule, span_coe_submodule, h]
  obtain ⟨t, ht, -, hts⟩ := hB.gen_of_princ hloc hc hS
  have e : N1 ⊔ N2 = Submodule.span R {t} := by
    rw [spanIn_eq_span, spanIn_eq_span, Submodule.span_union, span_coe_submodule, span_coe_submodule] at hts
    exact SetLike.coe_injective hts
  rcases ht with ht | ht
  · left
    exact le_trans le_sup_right (by rw [e, Submodule.span_le, Set.singleton_subset_iff]; exact ht)
  · right
    exact le_trans le_sup_left (by rw [e, Submodule.span_le, Set.singleton_subset_iff]; exact ht)

theorem pow_le_pow_of_le {R : Subalgebra Λ K} {N1 N2 : Submodule R K} (h : N1 ≤ N2) (n : ℕ) : N1 ^ n ≤ N2 ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul' ih h

theorem stalkSpan_pullback_le_one {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R0 ∈ X, J R0 ⊆ R0) (S : Subalgebra Λ K) :
    stalkSpan (pullback X J) S ≤ 1 := by
  intro x hx
  rw [SetLike.mem_coe.symm, coe_stalkSpan_pullback] at hx
  exact Submodule.mem_one.2 ⟨⟨x, EmptyNormSphere.pullback_subset hJ S hx⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
