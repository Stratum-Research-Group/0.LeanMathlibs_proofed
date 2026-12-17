import Desingularization.HahnEmbedding.JointlyGeneric
open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

omit [IsAlgClosed κ] in
variable (h) in
noncomputable def subgroupOfImage {m : ℕ} (β : Fin m → Fin N → κ) : Subgroup G := Subgroup.closure (range (wordProduct h β))

omit [IsAlgClosed κ] in
lemma subgroupOfImage_eq_range {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditiveToMul (wordProduct h β)) :
    subgroupOfImage h β = (wordProductHom β hadd).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨Multiplicative.ofAdd z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact Subgroup.subset_closure ⟨z.toAdd, rfl⟩

omit [IsAlgClosed κ] in
lemma mem_subgroupOfImage {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditiveToMul (wordProduct h β)) {x : G} :
    x ∈ subgroupOfImage h β ↔ ∃ z, wordProduct h β z = x := by
  rw [subgroupOfImage_eq_range hadd]
  exact ⟨fun ⟨z, hz⟩ => ⟨z.toAdd, hz⟩, fun ⟨z, hz⟩ => ⟨Multiplicative.ofAdd z, hz⟩⟩

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
include hinf H

lemma isConnected_subgroupOfImage {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsConnected (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β) := by
  rw [subgroupOfImage_eq_range (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU)]
  exact isConnected_range_wordProductHom hinf H hU

theorem exists_genericFrameLength {n : ℕ} (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) :
    ∃ e, 1 ≤ e ∧ (∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β →
      (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β)) ∧
      ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
        IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, wordProduct h β z = h α s := by
  classical
  have hG := algebraicMatroidGeometry L κ hinf
  let P : ℕ → Prop := fun m =>
    ∀ β : Fin m → Fin N → κ, IsJointlyGeneric L ∅ β →
      (m : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β)
  have hP_le : ∀ m, P m → m ≤ n := by
    intro m hm
    obtain ⟨y, hy⟩ := exists_isGenericTuple hinf isRkFinite_empty (Fin m × Fin N)
    have hβ : IsJointlyGeneric L ∅ (fun j i => y (j, i) : Fin m → Fin N → κ) := hy
    have := (hm _ hβ).trans (dim_le_of_isConnected hG hF (isConnected_subgroupOfImage hinf H (hβ.aeval_ne_zero H isRkFinite_empty)))
    exact_mod_cast this
  have P1 : P 1 := by
    intro β hβ
    have hU := hβ.aeval_ne_zero H isRkFinite_empty
    by_contra hlt
    push Not at hlt
    have h0 : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β) = 0 := by
      simpa using hlt
    have hbot := (connectedSubgroupDimStrictMono κ (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) hG G n hF _
      (isConnected_subgroupOfImage hinf H hU)).2.1 h0
    obtain ⟨s, hs⟩ := (H.gen _ (hβ.isGenericTupleOver_empty isRkFinite_empty 0)).2.1
    refine hs ?_
    have : h (β 0) s ∈ subgroupOfImage h β := by
      rw [mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hU)]
      exact ⟨Pi.single 0 s, wordProduct_single (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hU j)) 0 s⟩
    rw [hbot] at this
    exact this
  set e := Nat.findGreatest P n
  have he1 : 1 ≤ e := Nat.le_findGreatest (hP_le 1 P1) P1
  have hPe : P e := Nat.findGreatest_spec (hP_le 1 P1) P1
  have hnP : ¬ P (e + 1) := by
    by_cases hle : e + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e) hle
    · exact fun hP => hle (hP_le _ hP)
  refine ⟨e, he1, hPe, ?_⟩
  intro α β hαβ s
  simp only [P, not_forall, not_le] at hnP
  obtain ⟨γ, hγ, hlt⟩ := hnP
  have hUγ := hγ.aeval_ne_zero H isRkFinite_empty
  have hγt : IsJointlyGeneric L ∅ (Fin.tail γ) := hγ.comp_of_injective isRkFinite_empty (Fin.succ_injective _)
  have hUt := hγt.aeval_ne_zero H isRkFinite_empty
  have incl : subgroupOfImage h (Fin.tail γ) ≤ subgroupOfImage h γ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨z, rfl⟩
    refine Subgroup.subset_closure ⟨Fin.cons 0 z, ?_⟩
    rw [wordProduct_succ, Fin.tail_cons, Fin.cons_zero, (isAdditiveToMul_of_aeval_ne_zero hinf H (hUγ 0)).map_zero, one_mul]
  have hd := dim_le_dim_and_eq_of_le hG hF (isConnected_subgroupOfImage hinf H hUγ) (isConnected_subgroupOfImage hinf H hUt) incl
  have hle : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) ≤ e := by
    have hfin : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (dim_le_of_isConnected hG hF (isConnected_subgroupOfImage hinf H hUγ))
    lift infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h γ) to ℕ using hfin with d
    have : d < e + 1 := by exact_mod_cast hlt
    exact_mod_cast Nat.lt_succ_iff.1 this
  have heq := hd.2 (hle.trans (hPe _ hγt))
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hγ hαβ
  have hz : h (γ 0) (σ.symm s) ∈ subgroupOfImage h (Fin.tail γ) := by
    rw [heq, mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUγ)]
    exact ⟨Pi.single 0 (σ.symm s), wordProduct_single (fun j => isAdditiveToMul_of_aeval_ne_zero hinf H (hUγ j)) 0 _⟩
  obtain ⟨z, hz⟩ := (mem_subgroupOfImage (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUt)).1 hz
  refine ⟨fun j => σ (z j), ?_⟩
  have e1 := H.eqv σ (γ 0) (σ.symm s) (hUγ 0)
  have e2 := smul_wordProduct σ (fun j s => H.eqv σ (Fin.tail γ j) s (hUt j)) z
  rw [← hz, e2] at e1
  rw [AlgEquiv.apply_symm_apply] at e1
  have e3 : (fun j i => σ (Fin.tail γ j i)) = β := by
    funext j i
    have := hσ (j.succ, i)
    simpa [Fin.tail] using this
  have e4 : (fun i => σ (γ 0 i)) = α := by
    funext i
    have := hσ (0, i)
    simpa using this
  rw [e3, e4] at e1
  exact e1

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords
