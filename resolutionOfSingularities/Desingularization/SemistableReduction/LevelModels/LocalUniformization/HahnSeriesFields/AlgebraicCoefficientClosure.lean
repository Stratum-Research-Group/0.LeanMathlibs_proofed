import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAutomorphisms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientMovingAutomorphism
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NearIdentityEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicMatroidClosureField
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

theorem exists_finset_card_le_trdeg_isAlgebraic (k K : Type*) [Field k] [Field K] [Algebra k K] {n : ℕ}
    (h : Algebra.trdeg k K ≤ n) : ∃ s : Finset K, s.card ≤ n ∧
      ∀ f : K, IsAlgebraic (Algebra.adjoin k (s : Set K)) f := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k K
  have h1 := ht.cardinalMk_eq_trdeg
  rw [← h1] at h
  have hf : t.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨s, rfl⟩ := hf.exists_finset_coe
  refine ⟨s, ?_, fun f => ?_⟩
  · simpa using h
  · have := ht.isAlgebraic.1 f
    rwa [Subtype.range_coe] at this

theorem finite_image_algHom_eqOn_of_isAlgebraic {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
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
      finite_image_algHom_eqOn_of_isAlgebraic (hf u) P).subset ?_
    rintro _ ⟨Q, hQ, rfl⟩ u
    exact ⟨Q, hQ, rfl⟩
  · intro Q _ Q' _ h
    exact Algebra.EssFiniteType.algHom_ext _ Q Q' fun u hu => congrFun h ⟨u, hu⟩

variable {κ₀ κ : Type*} [Field κ₀] [Field κ] [Algebra κ₀ κ]

theorem algebraMap_mem_closure (S : Set κ) (a : κ₀) : algebraMap κ₀ κ a ∈ (algebraicMatroid κ₀ κ).closure S := by
  rw [← coe_matroidClosureField]
  exact (matroidClosureField κ₀ S).algebraMap_mem a

theorem exists_coeff_not_mem_forall_lt_mem {A : Set κ} (h0 : (0 : κ) ∈ A) {b : RealHahnSeriesField κ} (h : ¬ ∀ γ, b.coeff γ ∈ A) :
    ∃ γ, b.coeff γ ∉ A ∧ ∀ δ < γ, b.coeff δ ∈ A := by
  have hw : {γ | b.coeff γ ∉ A}.IsWF :=
    b.isWF_support.mono fun γ hγ e => hγ (by rw [e]; exact h0)
  have hn : {γ | b.coeff γ ∉ A}.Nonempty := not_forall.1 h
  exact ⟨hw.min hn, hw.min_mem hn, fun δ hδ => by
    by_contra hc
    exact hw.not_lt_min hn hc hδ⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
