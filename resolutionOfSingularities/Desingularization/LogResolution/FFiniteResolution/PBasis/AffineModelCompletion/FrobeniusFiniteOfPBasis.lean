import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem span_eq_maximalIdeal_of_sub_mem_sq {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {d : ℕ}
    (u u' : Fin d → S) (hu : Ideal.span (Set.range u) = maximalIdeal S)
    (h : ∀ i, u' i - u i ∈ maximalIdeal S ^ 2) : Ideal.span (Set.range u') = maximalIdeal S := by
  have hum : ∀ i, u i ∈ maximalIdeal S := fun i => hu ▸ Ideal.subset_span ⟨i, rfl⟩
  have hsq : maximalIdeal S ^ 2 ≤ maximalIdeal S := Ideal.pow_le_self two_ne_zero
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : u' i = u i + (u' i - u i) := by ring
    rw [e]
    exact (maximalIdeal S).add_mem (hum i) (hsq (h i))
  · have hfg : (maximalIdeal S).FG := IsNoetherian.noetherian _
    have hjac : maximalIdeal S ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
    have hmm : maximalIdeal S • maximalIdeal S = maximalIdeal S ^ 2 := by
      rw [Ideal.smul_eq_mul, pow_two]
    rw [hmm]
    conv_lhs => rw [← hu]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : u i = u' i - (u' i - u i) := by ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (h i))

theorem isFrobeniusFinite_of_isPBasis {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) : IsFrobeniusFinite p R := by
  classical
  apply FrobeniusFiniteEssFiniteType.frobenius_finite_of_finiteType_range
  refine ⟨⟨Finset.univ.image (pMonomial p t), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, ha, -⟩ := ht f
  rw [ha]
  refine Subalgebra.sum_mem _ (fun I _ => Subalgebra.mul_mem _ ?_ ?_)
  · exact Algebra.subset_adjoin (by simp)
  · have hx : a I ^ p ∈ (frobenius R p).range := ⟨a I, by simp [frobenius_def]⟩
    have e : a I ^ p = algebraMap (frobenius R p).range R ⟨a I ^ p, hx⟩ := rfl
    rw [e]
    exact Subalgebra.algebraMap_mem _ _

theorem card_eq_of_mul_eq_diagonal {K : Type*} [Field K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K) (h : K) (h0 : h ≠ 0)
    (hAB : A * B = Matrix.diagonal (fun _ => h)) (hBA : B * A = Matrix.diagonal (fun _ => h)) :
    Fintype.card m = Fintype.card n := by
  have hr : ∀ {k : Type} [Fintype k] [DecidableEq k],
      (Matrix.diagonal (fun _ : k => h)).rank = Fintype.card k := by
    intro k _ _
    apply Matrix.rank_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Finset.prod_const]
    exact (IsUnit.mk0 h h0).pow _
  apply le_antisymm
  · have hle := Matrix.rank_mul_le_left A B
    rw [hAB, hr] at hle
    exact hle.trans (Matrix.rank_le_card_width A)
  · have hle := Matrix.rank_mul_le_left B A
    rw [hBA, hr] at hle
    exact hle.trans (Matrix.rank_le_card_width B)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
