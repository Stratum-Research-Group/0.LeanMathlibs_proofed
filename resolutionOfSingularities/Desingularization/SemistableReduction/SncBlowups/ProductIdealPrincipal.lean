import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isRegularWithNormalCrossings_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) :
    Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings; rw [h]

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mulIdeal_eq_spanIn_mul {I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a b : K}
    (hI : I R = Desingularization.LogRegularModels.spanIn R {a}) (hJ : J R = Desingularization.LogRegularModels.spanIn R {b}) : mulIdeal I J R = Desingularization.LogRegularModels.spanIn R {a * b} := by
  unfold mulIdeal
  rw [hI, hJ]
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨r * t, by rw [smul_mul_smul_comm]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨a, Submodule.mem_span_singleton_self a, b,
      Submodule.mem_span_singleton_self b, rfl⟩

theorem eq_spanIn_one_of_one_mem {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hsub : J R ⊆ R) (hsp : Desingularization.LogRegularModels.spanIn R (J R) = J R)
    (h1 : (1 : K) ∈ J R) : J R = Desingularization.LogRegularModels.spanIn R {1} := by
  ext x
  constructor
  · intro hx
    exact Submodule.mem_span_singleton.2 ⟨⟨x, hsub hx⟩, by simp [Algebra.smul_def]⟩
  · intro hx
    rw [← hsp]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1) hx

theorem isPrincipalAt_foldr_mulIdeal {R : Subalgebra k K} {b : Desingularization.LogRegularModels.IdealSheaf k K} :
    ∀ {L : List (Desingularization.LogRegularModels.IdealSheaf k K)}, (∀ J ∈ b :: L, IsPrincipalAt J R) → IsPrincipalAt (L.foldr mulIdeal b) R
  | [], h => h b (by simp)
  | a :: L, h => by
    obtain ⟨x, hx⟩ := h a (by simp)
    obtain ⟨y, hy⟩ := isPrincipalAt_foldr_mulIdeal (L := L) (fun J hJ => h J (by
      simp only [List.mem_cons] at hJ ⊢; tauto))
    exact ⟨x * y, mulIdeal_eq_spanIn_mul hx hy⟩

theorem mulIdeal_eq_mul {I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {P Q : Submodule R K}
    (hI : I R = (P : Set K)) (hJ : J R = (Q : Set K)) : mulIdeal I J R = ((P * Q : Submodule R K) : Set K) := by
  unfold mulIdeal Desingularization.LogRegularModels.spanIn
  rw [hI, hJ]
  congr 1
  rw [← Submodule.span_eq P, ← Submodule.span_eq Q, Submodule.span_mul_span, Submodule.span_eq,
    Submodule.span_eq]
  congr 1
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

theorem isPrincipalAt_pullback_of_foldr_mulIdeal (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {S : Subalgebra k K} (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : ∃ R ∈ W, Desingularization.LogRegularModels.Dominates S R) {b : Desingularization.LogRegularModels.IdealSheaf k K} :
    ∀ {L : List (Desingularization.LogRegularModels.IdealSheaf k K)} (g : K), g ≠ 0 → Desingularization.LogRegularModels.pullback W (L.foldr mulIdeal b) S = Desingularization.LogRegularModels.spanIn S {g} →
      ∀ J ∈ b :: L, IsPrincipalAt (Desingularization.LogRegularModels.pullback W J) S
  | [], g, _, h, J, hJ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    subst hJ; exact ⟨g, h⟩
  | a :: L, g, hg, h, J, hJ => by
    simp only [List.foldr_cons] at h
    rw [(hI.pull_ops hW hS hd).1] at h
    set P : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Desingularization.LogRegularModels.Dominates S R ∧ f ∈ a R} with hP
    set Q : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Desingularization.LogRegularModels.Dominates S R ∧ f ∈ (L.foldr mulIdeal b) R}
      with hQ
    have hPQ : P * Q = Submodule.span S {g} := by
      apply SetLike.coe_injective
      rw [← mulIdeal_eq_mul (I := Desingularization.LogRegularModels.pullback W a) (J := Desingularization.LogRegularModels.pullback W (L.foldr mulIdeal b)) rfl rfl, h]
      rfl
    obtain ⟨x, -, hx⟩ := hB.princ_factor hS hg hPQ
    obtain ⟨y, hy0, hy⟩ := hB.princ_factor hS hg (by rw [mul_comm]; exact hPQ)
    simp only [List.mem_cons] at hJ
    rcases hJ with rfl | rfl | hJ
    · exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI hW hS hd (L := L) y hy0 (by show (Q : Set K) = _; rw [hy]; rfl) J
        (List.mem_cons_self)
    · exact ⟨x, by show (P : Set K) = _; rw [hx]; rfl⟩
    · exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI hW hS hd (L := L) y hy0 (by show (Q : Set K) = _; rw [hy]; rfl) J
        (List.mem_cons_of_mem _ hJ)
end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
