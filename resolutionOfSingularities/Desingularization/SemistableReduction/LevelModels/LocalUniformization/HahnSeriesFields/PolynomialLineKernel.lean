import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericityOverField
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

lemma mem_matroidClosureField_iff {D : Set κ} {x : κ} :
    x ∈ matroidClosureField L D ↔ x ∈ (AlgebraicIndependent.matroid L κ).closure D := by
  rw [← SetLike.mem_coe, coe_matroidClosureField]

lemma eq_zero_of_eval_eq_zero_of_not_mem_closure {D : Set κ} {F : κ[X]}
    (hF : ∀ k, F.coeff k ∈ (AlgebraicIndependent.matroid L κ).closure D) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure D) (h0 : F.eval t = 0) : F = 0 := by
  by_contra hF0
  have hl : F ∈ lifts (algebraMap (matroidClosureField L D) κ) :=
    (lifts_iff_coeff_lifts F).2 fun k => by rw [range_algebraMap_matroidClosureField]; exact hF k
  obtain ⟨q, hq⟩ := (mem_lifts F).1 hl
  have q0 : q ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hq, Polynomial.map_zero])
  exact transcendental_matroidClosureField ht ⟨q, q0, by rw [aeval_def, eval₂_eq_eval_map, hq, h0]⟩

lemma eq_zero_of_evalAdditive_mem_closure (p : ℕ) [hp : Fact p.Prime] {D : Set κ} {a : κ[X]}
    (ha : CoeffsMem ((AlgebraicIndependent.matroid L κ).closure D) a) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure D)
    (h : evalAdditive p a t ∈ (AlgebraicIndependent.matroid L κ).closure D) : a = 0 := by
  have hE : CoeffsMem ((matroidClosureField L D : IntermediateField L κ) : Set κ) a := by
    rwa [coe_matroidClosureField]
  have hA : CoeffsMem ((matroidClosureField L D : IntermediateField L κ) : Set κ)
      (additivePolyToPolynomial p a - C (evalAdditive p a t)) := by
    refine CoeffsMem.sub ?_ (coeffsMem_C (mem_matroidClosureField_iff.2 h))
    unfold additivePolyToPolynomial Polynomial.sum
    exact CoeffsMem.sum fun i _ => coeffsMem_monomial _ (hE i)
  rw [coe_matroidClosureField] at hA
  have hF := eq_zero_of_eval_eq_zero_of_not_mem_closure hA ht (by simp [eval_additivePolyToPolynomial])
  by_contra a0
  have hdeg := natDegree_additivePolyToPolynomial p a0
  rw [sub_eq_zero.1 hF, natDegree_C] at hdeg
  exact pow_ne_zero _ hp.out.ne_zero hdeg.symm

lemma noPolynomialLineInKernel_of_forall_mem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (p : ℕ)
    [Fact p.Prime] {G : Type*} [Group G]
    {e : ℕ} {Θ : (Fin e → κ) → G} {T : Set κ}
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T)
    (hk : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure T) :
    NoPolynomialLineInKernel p Θ := by
  intro R hR
  obtain ⟨S, fS, hS⟩ : ∃ S : Set κ, (AlgebraicIndependent.matroid L κ).IsRkFinite S ∧
      ∀ i, CoeffsMem S (R i) :=
    exists_isRkFinite_coeffsMem R
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf (fT.union fS)
  funext l
  refine eq_zero_of_evalAdditive_mem_closure p (D := T ∪ S) (fun k => subset_closure_of_subset rfl subset_union_right (hS l k)) ht ?_
  exact (AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left
    (hk _ (hR t) l)

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {n : ℕ}

lemma leastSupport_subset_closure_union_range {e : ℕ} {Θ : (Fin e → κ) → G} {B₀ : Set κ}
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    (x : Fin e → κ) :
    leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x) ⊆
      (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
  leastSupport_subset_closure (algebraicMatroidIsHomogeneous L κ hinf) hF (hB₀.isRkFinite.union (isRkFinite_range_of_finite x))
    (supports_iff_forall_fixingSubgroup.2 fun σ hσ => by
      rw [hΘ σ (mem_fixingSubgroup_of_subset hσ subset_union_left)]
      congr 1
      funext j
      exact mem_fixingSubgroup_iff.1 hσ _ (Or.inr ⟨j, rfl⟩))

lemma range_subset_closure_union_leastSupport (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {Θ : (Fin e → κ) → G} {B₀ : Set κ} (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    {x : Fin e → κ}
    (hx : e ≤ natRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ x)) :
    range x ⊆ (AlgebraicIndependent.matroid L κ).closure
      (B₀ ∪ leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)) := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  set D := leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)
  have fX : (AlgebraicIndependent.matroid L κ).IsRkFinite (range x) := isRkFinite_range_of_finite x
  have hDRkFinite : (AlgebraicIndependent.matroid L κ).IsRkFinite D := isRkFinite_leastSupport hG hF _
  have hD : D ⊆ (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
    leastSupport_subset_closure_union_range hinf hF hB₀ hΘ x
  have h1 := relativeRank_union_eq_add fX hDRkFinite hB₀.isRkFinite
  have h2 : relativeRank (AlgebraicIndependent.matroid L κ) (range x ∪ D) B₀ ≤
      relativeRank (AlgebraicIndependent.matroid L κ) (range x) B₀ :=
    relativeRank_le_of_subset_closure fX hB₀.isRkFinite (subset_closure_of_subset rfl subset_rfl)
      (union_subset (subset_closure_of_subset rfl subset_union_left) (by rwa [union_comm]))
  have h3 : relativeRank (AlgebraicIndependent.matroid L κ) (range x) B₀ ≤ e := by
    refine (relativeRank_le_natRank fX hB₀.isRkFinite).trans ?_
    have hle := eRk_range_le_card (L := L) x
    rw [← cast_natRank fX, Fintype.card_fin] at hle
    exact_mod_cast hle
  have h4 : relativeRank (AlgebraicIndependent.matroid L κ) (range x) (B₀ ∪ D) = 0 := by
    change e ≤ relativeRank (AlgebraicIndependent.matroid L κ) D B₀ at hx
    omega
  exact (relativeRank_eq_zero_iff rfl fX (hB₀.isRkFinite.union hDRkFinite)).1 h4

lemma mem_of_eq_one_of_le_natRelRank (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {Θ : (Fin e → κ) → G} (hadd : IsAdditive Θ) {B₀ : Set κ}
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₀, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    {y : Fin e → κ}
    (hy : e ≤ natRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ y))
    {z : Fin e → κ} (hz : Θ z = 1) (i : Fin e) :
    z i ∈ B₀ := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  obtain ⟨σ, hσ, hind⟩ := hG.free B₀ (range z) (range y) hB₀.isRkFinite (isRkFinite_range_of_finite z)
    (isRkFinite_range_of_finite y)
  set x : Fin e → κ := fun j => σ (y j)
  have hxs : σ • range y = range x := by
    rw [← image_smul, ← range_comp]; rfl
  rw [hxs] at hind
  have hΘx : Θ x = σ • Θ y := (hΘ σ hσ y).symm
  have hrk : e ≤ natRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ x) := by
    rw [hΘx, natRelRank_smul_of_mem_fixingSubgroup hG hσ]; exact hy
  have hxz : Θ (x + z) = Θ x := by rw [hadd, hz, mul_one]
  have hrk' : e ≤ natRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ (Θ (x + z)) := by
    rw [hxz]; exact hrk
  have a1 := range_subset_closure_union_leastSupport hinf hF hB₀ hΘ hrk
  have a2 := range_subset_closure_union_leastSupport hinf hF hB₀ hΘ hrk'
  rw [hxz] at a2
  have hC : (AlgebraicIndependent.matroid L κ).closure
      (B₀ ∪ leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Θ x)) ⊆
      (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) :=
    Matroid.closure_subset_closure_of_subset_closure
      (union_subset (subset_closure_of_subset rfl subset_union_left) (leastSupport_subset_closure_union_range hinf hF hB₀ hΘ x))
  have hz' : range z ⊆ (AlgebraicIndependent.matroid L κ).closure (B₀ ∪ range x) := by
    rintro _ ⟨j, rfl⟩
    have e1 : z j = (x + z) j - x j := by simp
    rw [e1, ← mem_matroidClosureField_iff]
    exact sub_mem (mem_matroidClosureField_iff.2 (hC (a2 ⟨j, rfl⟩))) (mem_matroidClosureField_iff.2 (hC (a1 ⟨j, rfl⟩)))
  have h5 := hind.symm.mono_right rfl (isRkFinite_range_of_finite z) hB₀.isRkFinite (isRkFinite_range_of_finite x) hz'
  have h6 := h5.subset_closure_of_self rfl (isRkFinite_range_of_finite z) hB₀.isRkFinite
  rw [hB₀.closure_eq] at h6
  exact h6 ⟨i, rfl⟩

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
