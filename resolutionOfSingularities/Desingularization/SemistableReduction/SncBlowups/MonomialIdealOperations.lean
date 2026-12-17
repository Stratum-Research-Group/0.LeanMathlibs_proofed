import Desingularization.SemistableReduction.SncBlowups.TaylorNormBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomialIdeal_of_isMonomialSubmodule {π J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {N : Submodule R K} (m : IsMonomialSubmodule π R N) (e : J R = N) :
    Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  obtain ⟨T, hT, rfl⟩ := m
  have sT : T ⊆ J R ∩ Desingularization.LogRegularModels.monomials π R := fun x hx => ⟨e ▸ subset_span hx, hT hx⟩
  unfold Desingularization.LogRegularModels.IsMonomialIdeal Desingularization.LogRegularModels.spanIn
  refine le_antisymm ?_ ?_
  · intro x hx; rw [e] at hx; exact span_mono sT hx
  · intro x hx
    have : span R (J R ∩ Desingularization.LogRegularModels.monomials π R) ≤ span R T := span_le.2 fun y hy => by
      have := hy.1; rw [e] at this; exact this
    rw [e]; exact this hx

theorem isMonomialSubmodule_span_of_isMonomialIdeal {π J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    IsMonomialSubmodule π R (span R (J R)) ∧ J R = (span R (J R) : Set K) := by
  have e : J R = (span R (J R ∩ Desingularization.LogRegularModels.monomials π R) : Set K) := h
  have e2 : span R (J R) = span R (J R ∩ Desingularization.LogRegularModels.monomials π R) := by rw [e, span_span]; rw [← e]
  exact ⟨⟨_, Set.inter_subset_right, e2⟩, by rw [e2]; exact e⟩

theorem mulIdeal_eq_span_mul (I J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = (span R (I R) * span R (J R) : Submodule R K) := by
  unfold mulIdeal Desingularization.LogRegularModels.spanIn
  rw [span_mul_span]
  congr 2
  ext f
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩, fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩⟩

theorem addIdeal_eq_sup_span (I J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    addIdeal I J R = (span R (I R) ⊔ span R (J R) : Submodule R K) := by
  unfold addIdeal Desingularization.LogRegularModels.spanIn; rw [span_union]

theorem isMonomialIdeal_mul_add_pow {π I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hI : Desingularization.LogRegularModels.IsMonomialIdeal π I R)
    (hJ : Desingularization.LogRegularModels.IsMonomialIdeal π J R) : Desingularization.LogRegularModels.IsMonomialIdeal π (mulIdeal I J) R ∧ Desingularization.LogRegularModels.IsMonomialIdeal π (addIdeal I J) R ∧ ∀ n, Desingularization.LogRegularModels.IsMonomialIdeal π (powIdeal I n) R := by
  have a := (isMonomialSubmodule_span_of_isMonomialIdeal hI).1
  have b := (isMonomialSubmodule_span_of_isMonomialIdeal hJ).1
  have one : IsMonomialSubmodule π R 1 := ⟨{1}, Set.singleton_subset_iff.2 ⟨one_mem R, one_ne_zero,
    fun x hx => ⟨hπ hx, 1, by rw [pow_one, spanIn_singleton_one]; exact hπ hx⟩⟩, Submodule.one_eq_span⟩
  refine ⟨isMonomialIdeal_of_isMonomialSubmodule (a.mul b) (mulIdeal_eq_span_mul I J R), isMonomialIdeal_of_isMonomialSubmodule (a.sup b) (addIdeal_eq_sup_span I J R), fun n => ?_⟩
  have := a.pow_mul one n
  rw [mul_one] at this
  exact isMonomialIdeal_of_isMonomialSubmodule this rfl

theorem isMonomialIdeal_of_isPrincipalAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R} (hR : R ∈ F.X)
    (p : IsPrincipalAt J R) : Desingularization.LogRegularModels.IsMonomialIdeal F.π J R := by
  obtain ⟨g, hg⟩ := p
  have sub := subset_of_isCoherentIdeal F.inv hJ.1 hR
  have gJ : g ∈ J R := hg ▸ subset_span (Set.mem_singleton g)
  refine isMonomialIdeal_of_isMonomialSubmodule ⟨{g}, Set.singleton_subset_iff.2 ⟨sub gJ, ?_, ?_⟩, rfl⟩ hg
  · rintro rfl
    obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.inv hJ.1 hR
    have : f ∈ J R := e ▸ subset_span hf
    rw [hg] at this; simp [Desingularization.LogRegularModels.spanIn] at this; exact f0 this
  · intro x hx
    have hx' : x ∈ Desingularization.LogRegularModels.pullback F.X F.π R := subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hx⟩
    obtain ⟨xR, n, hn⟩ := hJ.2.2 R hR hx'
    refine ⟨xR, n, ?_⟩
    rw [hg] at hn; unfold Desingularization.LogRegularModels.spanIn at hn ⊢; rwa [span_span] at hn

theorem isRegularWithNormalCrossings_of_one_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (h1 : (1 : K) ∈ π R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R := by
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have nu : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := fun a ha a0 => by
    rw [C.maxl]; exact subset_span (Or.inl ⟨a, ha, a0, rfl⟩)
  have isu : ∀ a ∈ C.Q, ∀ r ∈ R, r * ((∏ i, C.e i ^ a i : Kˣ) : K) = 1 → a = 0 := fun a ha r hr e => by
    by_contra ne
    have := nu a ha ne
    refine this.2 ⟨this.1, Units.ne_zero _, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hr
  have h1r : (1 : K) ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨one_mem R, 1, by rw [pow_one]; exact subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hn
  have a00 : a₀ = 0 := isu a₀ ha₀ r r.2 hr
  have neg : ∀ a ∈ C.Q, -a ∈ C.Q := fun a ha => by
    obtain ⟨m, hm⟩ := hgen a ha
    rw [a00, smul_zero, zero_sub] at hm; exact hm
  have zero : ∀ a ∈ C.Q, a = 0 := fun a ha => by
    by_contra ne
    have m := nu (-a) (neg a ha) (neg_ne_zero.2 ne)
    refine ne (isu a ha _ m.1 ?_)
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp [zpow_neg]
  have all : ∀ a : Fin C.r → ℤ, a = 0 := fun a => by
    have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).2 fun x hx => (AddSubgroup.mem_bot).2 (zero x hx)
    rw [C.gen] at hle
    exact (AddSubgroup.mem_bot).1 (hle (AddSubgroup.mem_top a))
  exact ⟨C, fun a => ⟨fun _ i => by rw [all a]; simp, fun _ => by rw [all a]; exact zero_mem _⟩⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
