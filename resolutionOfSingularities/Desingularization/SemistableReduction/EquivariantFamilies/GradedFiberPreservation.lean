import Desingularization.SemistableReduction.EquivariantFamilies.WordActionFold
import Desingularization.SemistableReduction.EquivariantFamilies.IntegralLift
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem trdeg_sup_adjoin_le (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (s : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    Algebra.trdeg k (L ⊔ adjoin k (s : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤
      Algebra.trdeg k L + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : L ⊔ adjoin k ((∅ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = L := by simp
    rw [e]; simp
  | insert a s ha ih =>
    have e : L ⊔ adjoin k ((insert a s : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) =
        (L ⊔ adjoin k (s : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))) ⊔ k⟮a⟯ := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm (adjoin k {a}), ← sup_assoc]
    rw [e, Finset.card_insert_of_notMem ha]
    refine (Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.trdeg_sup_adjoin_le_add_one _ a).trans ?_
    push_cast
    rw [← add_assoc]
    exact add_le_add ih le_rfl

theorem trdeg_finite [Algebra.EssFiniteType k K] : Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem trdeg_finite_of_eq_henselization [Algebra.EssFiniteType k K] {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (hKE : adjoinTuple K a ≤ E) :
    Algebra.trdeg k E < Cardinal.aleph0 := by
  classical
  rw [← Desingularization.SemistableReduction.LocalMonomialization.trdeg_eq_of_isIntegral hKE fun b hb => by
    rw [← SetLike.mem_coe, hE] at hb; exact hb.1.isIntegral]
  have e : adjoinTuple K a = K ⊔ adjoin k ((Finset.univ.image a : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
    simp [adjoinTuple, Set.image_univ]
  rw [e]
  refine lt_of_le_of_lt (trdeg_sup_adjoin_le K _) ?_
  exact Cardinal.add_lt_aleph0 trdeg_finite Cardinal.natCast_lt_aleph0

theorem isNear_act_of_lipschitz [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
    (hlip : ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P →
      (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
      ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖)
    {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hn : IsNear P Q)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ < 1) : IsNear (ℓ.act P s) (ℓ.act Q s') := by
  obtain ⟨θ, hθ, hθf⟩ := hn
  set θs : ℝ := ((Finset.univ.sup fun i => ‖s' i - s i‖₊ : ℝ≥0) : ℝ) with hθsd
  have hθs : θs < 1 := by
    have : (Finset.univ.sup fun i => ‖s' i - s i‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by
        have := hs' i; rw [← coe_nnnorm] at this; exact_mod_cast this
    exact_mod_cast this
  have hle : ∀ i, ‖s' i - s i‖ ≤ θs := fun i => by
    rw [← coe_nnnorm, hθsd, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i => ‖s' i - s i‖₊) (Finset.mem_univ i)
  set θ' := max (max θ θs) 0
  have hθ'1 : θ' < 1 := max_lt (max_lt hθ hθs) one_pos
  refine ⟨θ', hθ'1, fun f => ?_⟩
  have h1 := hlip θ' P Q s s' (le_max_right _ _) hθ'1 (isPointOverValuation_of_mem_pointsOver hP)
    (fun f => (hθf f).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))) hs
    (fun i => (hle i).trans (le_max_of_le_left (le_max_right _ _))) f
  have h2 : ‖ℓ.act P s f‖ = ‖P f‖ := by rw [act_mem_pointsOver ℓ hP hs f, hP f]
  rw [h2]; exact h1

theorem preservesGradedFibers_of_isInverseAction [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    {ℓ ℓi : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e} (hg : PreservesSameGraded ℓ) (hi : IsInverseAction ℓ ℓi) : PreservesSameGraded ℓi :=
  fun P s hP hs => by
    have hP' : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (ℓi.act P s) :=
      isPointOverValuation_of_mem_pointsOver (act_mem_pointsOver ℓi (mem_pointsOver_of_isPointOverValuation hP) hs)
    have := hg _ s hP' hs
    rw [(hi P s hP hs).2] at this
    exact this.symm

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K)) (Desingularization.AbsorbingWords.GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem movePreservesIndex_of_isGradedTrivial (hC : IsAttachedSystem T S) (t : I) {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (Φ : IsometricFamily K a)
    (hΦ : Φ.IsGradedTrivial) (hT : ∀ {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → Φ.Moves b a' Q Q') :
    S.MovePreservesIndex t := by
  intro y b hb
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  have cB : (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q', hQ', hm, he⟩ :=
    exists_isTransformedEmbedding_move_eq hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (b j)) hQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  refine (index_eq_of_sameGraded hC hQ hQ' fun f hf => ?_).symm
  obtain ⟨j, hj1, hj2, -, hj4⟩ := hT hm
  rw [hj4, ← hj2, if_pos rfl, ← map_sub, hj1, hj2, hQ f, normAbsoluteValue_apply]
  exact hΦ f f.2 (by simpa using hf)

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
