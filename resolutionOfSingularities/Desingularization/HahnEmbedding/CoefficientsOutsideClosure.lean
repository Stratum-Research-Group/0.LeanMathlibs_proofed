import Desingularization.HahnEmbedding.HahnSeriesAutomorphismConditions
import Desingularization.HahnEmbedding.MovingCoefficients
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.HahnEmbedding.AlgebraicMatroidClosureField

open Set Polynomial

namespace Desingularization.AbsorbingWords.FixingPairSubgroups
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem exists_finset_card_le_isAlgebraic_of_trdeg_le (k K : Type*) [Field k] [Field K] [Algebra k K] {n : ℕ}
    (h : Algebra.trdeg k K ≤ n) : ∃ s : Finset K, s.card ≤ n ∧
      ∀ f : K, IsAlgebraic (Algebra.adjoin k (s : Set K)) f := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k K
  have h1 := ht.cardinalMk_eq_trdeg
  rw [← h1] at h
  have hf : t.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨s, rfl⟩ := hf.exists_finset_coe
  refine ⟨s, ?_, fun f => ?_⟩
  · simpa using h
  · have := ht.isAlgebraic.1 f
    rwa [Subtype.range_coe] at this

theorem finite_algHom_values_of_isAlgebraic {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    {s : Set K} {f : K} (hf : IsAlgebraic (Algebra.adjoin k s) f) (P : K →ₐ[k] F) :
    {x | ∃ Q : K →ₐ[k] F, (∀ t ∈ s, Q t = P t) ∧ Q f = x}.Finite := by
  obtain ⟨p, hp, h0⟩ := hf
  let ψ : (K →ₐ[k] F) → Algebra.adjoin k s →+* F := fun Q =>
    (Q : K →+* F).comp (algebraMap (Algebra.adjoin k s) K)
  have hq : p.map (ψ P) ≠ 0 := (Polynomial.map_ne_zero_iff
    (fun _ _ h => Subtype.ext ((P : K →+* F).injective h))).2 hp
  refine (Polynomial.finite_setOf_isRoot hq).subset ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have e : ψ P = ψ Q := RingHom.ext fun x =>
    (Algebra.adjoin_le (S := AlgHom.equalizer Q P) (fun t ht => hQ t ht) x.2 : Q x = P x).symm
  change (p.map (ψ P)).eval (Q f) = 0
  rw [e, eval_map]
  have := Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin k s) K) (Q : K →+* F) f
  rw [← aeval_def, h0, map_zero] at this
  exact this.symm

theorem finite_algHom_eqOn_of_isAlgebraic {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    [Algebra.EssFiniteType k K] {s : Set K} (hf : ∀ f : K, IsAlgebraic (Algebra.adjoin k s) f)
    (P : K →ₐ[k] F) : {Q : K →ₐ[k] F | ∀ t ∈ s, Q t = P t}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun (Q : K →ₐ[k] F) (u : Algebra.EssFiniteType.finset k K) => Q u) ?_ ?_
  · refine (Set.Finite.pi' fun u : Algebra.EssFiniteType.finset k K =>
      finite_algHom_values_of_isAlgebraic (hf u) P).subset ?_
    rintro _ ⟨Q, hQ, rfl⟩ u
    exact ⟨Q, hQ, rfl⟩
  · intro Q _ Q' _ h
    exact Algebra.EssFiniteType.algHom_ext _ Q Q' fun u hu => congrFun h ⟨u, hu⟩

variable {κ₀ κ : Type*} [Field κ₀] [Field κ] [Algebra κ₀ κ]

theorem algebraMap_mem_algebraicMatroid_closure (S : Set κ) (a : κ₀) : algebraMap κ₀ κ a ∈ (algebraicMatroid κ₀ κ).closure S := by
  rw [← coe_closureField]
  exact (closureField κ₀ S).algebraMap_mem a

theorem exists_least_coeff_not_mem {A : Set κ} (h0 : (0 : κ) ∈ A) {b : RealHahnSeries κ} (h : ¬ ∀ γ, b.coeff γ ∈ A) :
    ∃ γ, b.coeff γ ∉ A ∧ ∀ δ < γ, b.coeff δ ∈ A := by
  have hw : {γ | b.coeff γ ∉ A}.IsWF :=
    b.isWF_support_coeff.mono fun γ hγ e => hγ (by rw [e]; exact h0)
  have hn : {γ | b.coeff γ ∉ A}.Nonempty := not_forall.1 h
  exact ⟨hw.min hn, hw.min_mem hn, fun δ hδ => by
    by_contra hc
    exact hw.not_lt_min hn hc hδ⟩

theorem exists_grTrivialAut_map_eq_of_coeff_not_mem_closure (k : Type*) [Field k] [Algebra k κ₀] [Algebra k κ] [IsScalarTower k κ₀ κ]
    [IsAlgClosed κ] {S : Set κ} {b : RealHahnSeries κ} (h : ¬ ∀ γ, b.coeff γ ∈ (algebraicMatroid κ₀ κ).closure S) :
    ∃ γ, (∀ δ < γ, b.coeff δ ∈ (algebraicMatroid κ₀ κ).closure S) ∧
      ∀ b' : RealHahnSeries κ, (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) → ∃ ρ ∈ grTrivialAut k (RealHahnSeries κ), ρ b = b' ∧
        ∀ c : RealHahnSeries κ, (∀ δ, c.coeff δ ∈ (algebraicMatroid κ₀ κ).closure S) → ρ c = c := by
  obtain ⟨γ, h1, h2⟩ := exists_least_coeff_not_mem (by simpa using algebraMap_mem_algebraicMatroid_closure S (0 : κ₀)) h
  refine ⟨γ, h2, fun b' hb' => ?_⟩
  rw [← coe_closureField] at h1 h2 ⊢
  have : IsAlgClosed ((closureField κ₀ S).restrictScalars k) := instIsAlgClosedClosureField S
  exact existsAutMovingCoeffNotMem_of_smallEmbeddingExtends smallEmbeddingExtendsToRingEquiv k κ ((closureField κ₀ S).restrictScalars k) b b' γ h1 h2 hb'

theorem coeff_mem_closure_of_isAlgebraic {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra k κ₀] [Algebra k κ]
    [IsScalarTower k κ₀ κ] [IsAlgClosed κ] {S : Set κ} {s : Set K} {f : K}
    (hf : IsAlgebraic (Algebra.adjoin k s) f) (Q : K →ₐ[k] RealHahnSeries κ)
    (hQ : ∀ t ∈ s, ∀ γ, (Q t).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S) :
    ∀ γ, (Q f).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S := by
  by_contra h
  obtain ⟨γ, -, hγ⟩ := exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k h
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => Q f + RealHahnSeries.single (γ + 1 + n) 1) ?_ ?_ (finite_algHom_values_of_isAlgebraic hf Q)
  · intro n m hnm
    by_contra hne
    have h1 : (RealHahnSeries.single (γ + 1 + n) (1 : κ)) = RealHahnSeries.single (γ + 1 + m) 1 := add_left_cancel hnm
    have h2 := RealHahnSeries.coeff_single_same (γ + 1 + n) (1 : κ)
    rw [h1, RealHahnSeries.coeff_single_of_ne (by simpa using hne)] at h2
    exact zero_ne_one h2
  · intro n
    obtain ⟨ρ, -, h1, h2⟩ := hγ (Q f + RealHahnSeries.single (γ + 1 + n) 1) fun δ hδ => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [RealHahnSeries.coeff_add, RealHahnSeries.coeff_single_of_ne (by linarith : δ < γ + 1 + n).ne, add_zero]
    exact ⟨(ρ : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp Q, fun t ht => h2 _ (hQ t ht), h1⟩

end Desingularization.AbsorbingWords.FixingPairSubgroups
