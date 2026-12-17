import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
import Desingularization.HahnEmbedding.CoefficientsOutsideClosure
open Set

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.FixingPairSubgroups
universe u v w x

theorem coeff_mem_closure_of_fixes_embeddingClass {k K κ₀ κ : Type*} [Field k] [Field K] [Field κ₀] [Field κ] [Algebra k K] [Algebra k κ₀]
    [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ] [IsAlgClosed κ] {n : ℕ} {t : Fin n → K}
    {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hfib : HasCountableNearbyFiber t Q)
    (hy : ∀ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
      (∀ f, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (P f) = P f) → g • Desingularization.AbsorbingWords.embeddingClass Q = Desingularization.AbsorbingWords.embeddingClass Q)
    {S : Set κ} (hQ : ∀ i γ, (Q (t i)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S) (f : K) :
    ∀ γ, (Q f).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S := by
  by_contra h
  obtain ⟨γ, -, hγ⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k h
  have ex : ∀ δ : Ioi γ, ∃ Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (Desingularization.AbsorbingWords.IsNear Q Q' ∧ ∀ i, Q' (t i) = Q (t i)) ∧
      Q' f = Q f + Desingularization.AbsorbingWords.RealHahnSeries.single δ.1 1 := by
    intro δ
    obtain ⟨ρ, hρ, h1, h2⟩ := hγ (Q f + Desingularization.AbsorbingWords.RealHahnSeries.single δ.1 1) fun ε hε => by
      have hlt : ε < δ.1 := hε.trans_lt δ.2
      rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add, Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne hlt.ne, add_zero]
    have h3 := hy ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩ hρ fun f' => h2 _ fun ε => by
      obtain ⟨c, hc⟩ := hP f' ε
      rw [← hc]
      exact Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure S c
    rw [Desingularization.AbsorbingWords.smul_embeddingClass] at h3
    exact ⟨(ρ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, ⟨(Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 h3).symm, fun i => h2 _ (hQ i)⟩, h1⟩
  choose Φ hΦ hΦf using ex
  have hinj : Function.Injective Φ := by
    intro δ δ' e
    by_contra hne
    have h0 : Q f + Desingularization.AbsorbingWords.RealHahnSeries.single δ.1 (1 : κ) = Q f + Desingularization.AbsorbingWords.RealHahnSeries.single δ'.1 1 := by rw [← hΦf, ← hΦf, e]
    have h1 : Desingularization.AbsorbingWords.RealHahnSeries.single δ.1 (1 : κ) = Desingularization.AbsorbingWords.RealHahnSeries.single δ'.1 1 := add_left_cancel h0
    have h2 := Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same δ.1 (1 : κ)
    rw [h1, Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne (fun e' => hne (Subtype.ext e'))] at h2
    exact zero_ne_one h2
  have : Countable {Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ | IsNear Q Q' ∧ ∀ i, Q' (t i) = Q (t i)} := hfib.to_subtype
  have hc : Countable (Ioi γ) :=
    Function.Injective.countable
      (f := fun δ : Ioi γ => (⟨Φ δ, hΦ δ⟩ : {Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ | IsNear Q Q' ∧ ∀ i, Q' (t i) = Q (t i)}))
      fun _ _ e => hinj (congrArg Subtype.val e)
  have hc' : (Ioi γ).Countable := Set.countable_coe_iff.1 hc
  have h4 : Cardinal.mk (Ioi γ) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hc'
  rw [Cardinal.mk_Ioi_real] at h4
  exact absurd h4 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem flatSupportBoundOfFibers : FlatSupportBoundOfCountableFibers.{u, v, w, x} := by
  intro k K κ₀ κ _ _ _ _ _ _ _ _ _ _ n t P hP y hfib hy
  classical
  have key : ∀ s : Finset K, ∃ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (S : Set κ), y = Desingularization.AbsorbingWords.embeddingClass Q ∧
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).eRk S ≤ s.card ∧ ∀ t ∈ s, ∀ γ, (Q t).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Q, hQ⟩ := Desingularization.AbsorbingWords.embeddingClass_surjective y
      exact ⟨Q, ∅, hQ, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Q, S, hQ, hS, ht⟩ := ih
      rw [Finset.card_insert_of_notMem ha]
      by_cases h : ∀ γ, (Q a).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S
      · refine ⟨Q, S, hQ, hS.trans (by exact_mod_cast Nat.le_succ _), fun t h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        exacts [h, ht t h']
      obtain ⟨γ, h1, h2⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k h
      let b' : Desingularization.AbsorbingWords.RealHahnSeries κ := Desingularization.AbsorbingWords.RealHahnSeries.mk (fun δ => if δ ≤ γ then (Q a).coeff δ else 0)
        ((Q a).isWF_support_coeff.mono fun δ hδ e => hδ (by simp [e]))
      obtain ⟨ρ, hρ, h3, h4⟩ := h2 b' fun δ hδ => if_pos hδ
      have hsub : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure (insert ((Q a).coeff γ) S) :=
        (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure_subset_closure (subset_insert _ _)
      refine ⟨(ρ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, insert ((Q a).coeff γ) S, ?_, ?_, fun t h' δ => ?_⟩
      · have := hy ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩ hρ fun f => h4 _ fun δ => by
          obtain ⟨c, hc⟩ := hP f δ
          rw [← hc]
          exact Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure S c
        rw [← this, hQ]
        rfl
      · refine ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).eRk_insert_le_add_one _ _).trans ?_
        push_cast
        gcongr
      · change (ρ (Q t)).coeff δ ∈ _
        rcases Finset.mem_insert.1 h' with rfl | h'
        · rw [h3]
          change (if δ ≤ γ then (Q t).coeff δ else 0) ∈ _
          split_ifs with hδ
          · rcases hδ.lt_or_eq with hδ | rfl
            · exact hsub (h1 δ hδ)
            · exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) (mem_insert _ _)
          · simpa using Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure (insert ((Q t).coeff γ) S) (0 : κ₀)
        · rw [h4 _ (ht t h')]
          exact hsub (ht t h' δ)
  obtain ⟨Q, S, hQ, hS, ht⟩ := key (Finset.univ.image t)
  have hs : (Finset.univ.image t).card ≤ n := Finset.card_image_le.trans (by simp)
  refine ⟨(Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).isFlat_closure S, ?_, fun σ hσ => ?_⟩
  · rw [Matroid.eRk_closure_eq]
    exact hS.trans (by exact_mod_cast hs)
  · have hall := coeff_mem_closure_of_fixes_embeddingClass hP (hfib Q hQ.symm) (fun g hg hf => by rw [← hQ]; exact hy g hg hf)
      (S := S) fun i => ht (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))
    rw [hQ, Desingularization.AbsorbingWords.smul_embeddingClass]
    exact congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext fun f => Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_apply_eq_self k σ fun γ => hσ _ (hall f γ))

end Desingularization.LogResolution.ThickLocalUniformization
