import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSimpleNormalCrossingsAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) :
    GlobalPresentations.IsSimpleNormalCrossingsAt π R ↔ GlobalPresentations.IsSimpleNormalCrossingsAt π' R := by
  unfold GlobalPresentations.IsSimpleNormalCrossingsAt
  rw [h]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mulIdeal_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K}
    (hI : I R = spanIn R {a}) (hJ : J R = spanIn R {b}) : mulIdeal I J R = spanIn R {a * b} := by
  unfold mulIdeal
  rw [hI, hJ]
  unfold spanIn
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

theorem eq_spanIn_one_of_one_mem {J : IdealSheaf k K} {R : Subalgebra k K} (hsub : J R ⊆ R) (hsp : spanIn R (J R) = J R)
    (h1 : (1 : K) ∈ J R) : J R = spanIn R {1} := by
  ext x
  constructor
  · intro hx
    exact Submodule.mem_span_singleton.2 ⟨⟨x, hsub hx⟩, by simp [Algebra.smul_def]⟩
  · intro hx
    rw [← hsp]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1) hx

theorem isPrincipalAt_foldr_mulIdeal {R : Subalgebra k K} {b : IdealSheaf k K} :
    ∀ {L : List (IdealSheaf k K)}, (∀ J ∈ b :: L, IsPrincipalAt J R) → IsPrincipalAt (L.foldr mulIdeal b) R
  | [], h => h b (by simp)
  | a :: L, h => by
    obtain ⟨x, hx⟩ := h a (by simp)
    obtain ⟨y, hy⟩ := isPrincipalAt_foldr_mulIdeal (L := L) (fun J hJ => h J (by
      simp only [List.mem_cons] at hJ ⊢
      tauto))
    exact ⟨x * y, mulIdeal_eq_spanIn_mul hx hy⟩

theorem mulIdeal_eq_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {P Q : Submodule R K}
    (hI : I R = (P : Set K)) (hJ : J R = (Q : Set K)) : mulIdeal I J R = ((P * Q : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [hI, hJ]
  congr 1
  rw [← Submodule.span_eq P, ← Submodule.span_eq Q, Submodule.span_mul_span, Submodule.span_eq,
    Submodule.span_eq]
  congr 1
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

theorem isPrincipalAt_pullback_of_foldr_mulIdeal (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hd : ∃ R ∈ W, Dominates S R) {b : IdealSheaf k K} :
    ∀ {L : List (IdealSheaf k K)} (g : K), g ≠ 0 → pullback W (L.foldr mulIdeal b) S = spanIn S {g} →
      ∀ J ∈ b :: L, IsPrincipalAt (pullback W J) S
  | [], g, _, h, J, hJ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    subst hJ
    exact ⟨g, h⟩
  | a :: L, g, hg, h, J, hJ => by
    simp only [List.foldr_cons] at h
    rw [(hI.pull_ops hW hS hd).1] at h
    set P : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Dominates S R ∧ f ∈ a R} with hP
    set Q : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Dominates S R ∧ f ∈ (L.foldr mulIdeal b) R}
      with hQ
    have hPQ : P * Q = Submodule.span S {g} := by
      apply SetLike.coe_injective
      rw [← mulIdeal_eq_mul (I := pullback W a) (J := pullback W (L.foldr mulIdeal b)) rfl rfl, h]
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
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
