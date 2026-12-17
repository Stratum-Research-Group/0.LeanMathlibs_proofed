import Desingularization.SemistableReduction.EquivariantFamilies.HenselizationImage
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {e : Desingularization.AbsorbingWords.RealHahnSeries κ} {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)}
  {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem evalPoint_mem_adjoinTuple (b : Desingularization.AbsorbingWords.RealHahnSeries κ) (hb : b ∈ adjoinTuple (K ⊔ k⟮u⟯) a) (q : ValuationIntegerPolynomialRing K u) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) ![b] q ∈
      adjoinTuple (K ⊔ k⟮u⟯) a := by
  induction q using MvPolynomial.induction_on with
  | C v => rw [evalPoint_restrictPoint_C]; exact sup_adjoin_le_adjoinTuple K u a v.1.2
  | add p q hp hq => rw [RingHom.map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, Subsingleton.elim i 0, evalPoint_restrictPoint_X]; exact mul_mem hp hb

theorem shiftAction_theta_mem_henselization (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hHF : LocalMonomialization.HenselizationProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u)) (b : Desingularization.AbsorbingWords.RealHahnSeries κ) (hb : b ∈ adjoinTuple (K ⊔ k⟮u⟯) a)
    (hb1 : ‖b‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (e * b)
      ⟨θ, root_mem_sup_adjoin Ch u hstd⟩ ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) := by
  set L := adjoinTuple (K ⊔ k⟮u⟯) a
  set π := Desingularization.HenselianFunctions.evalPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) ![b]
  have hs : ‖(![b] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) 0‖ ≤ 1 := hb1
  have h1 := shiftAction_root (r := r) H he htriv hstd hS _ ![b] isPointOverValuation_val hs
  change shiftAction _ (e * (![b] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) 0) _ ∈ _
  rw [h1]
  have hAdm : Desingularization.HenselianFunctions.IsAdmissible (maxIdealPolynomial K u) π :=
    Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (valuationAdjoin K u) (valuationAdjoin K u).integer le_rfl _ (fun x => isPointOverValuation_val x.1) _
      (fun i => by rw [Subsingleton.elim i 0]; exact hb1)
  set Gp := G.map (shiftedCoordinateEval Ch j htriv e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he).le)
  have hLh : (L : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ⊆ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L := (hHenselizationIsImmediateIdempotent L).2.1
  have hθπ : π (C (rootInInteger Ch u hstd)) = θ := by rw [evalPoint_restrictPoint_C]; rfl
  have hev : ∀ (p : Polynomial (ValuationIntegerPolynomialRing K u)) y, (p.map π).eval (π y) = π (p.eval y) := fun p y =>
    (ringHom_eval_eq_eval_map π p y).symm
  have hc1 : ∀ i, (Gp.map π).coeff i ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L ∧ normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) ((Gp.map π).coeff i) ≤ 1 :=
    fun i => by
      rw [Polynomial.coeff_map]
      refine ⟨hLh (evalPoint_mem_adjoinTuple b hb _), ?_⟩
      rw [normValuation_apply, ← NNReal.coe_le_coe]; exact hAdm.1 _
  have hθL : θ ∈ L := sup_adjoin_le_adjoinTuple K u a (root_mem_sup_adjoin Ch u hstd)
  have hθ1 : normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) θ ≤ 1 := by
    rw [normValuation_apply, ← NNReal.coe_le_coe]; exact norm_root_le_one Ch hstd
  have hval : ‖(Gp.map π).eval θ‖ < 1 := by
    rw [← hθπ, hev]
    exact hAdm.2 _ (eval_map_shiftedCoordinateEval_mem_maxIdealPolynomial Ch j u htriv hstd e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he))
  have hder : ‖(Polynomial.derivative (Gp.map π)).eval θ‖ = 1 := by
    obtain ⟨c, hc⟩ := exists_mul_derivative_eval_sub_one_mem_maxIdealPolynomial Ch j u htriv hstd e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he)
    rw [Polynomial.derivative_map, ← hθπ, hev]
    have h2 := hAdm.2 _ hc
    rw [RingHom.map_sub, map_mul, map_one] at h2
    have h3 : ‖π c * π ((Polynomial.derivative Gp).eval (C (rootInInteger Ch u hstd)))‖ = 1 := by
      have := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt (a := π c * π ((Polynomial.derivative Gp).eval (C (rootInInteger Ch u hstd))))
        (b := 1) (by rw [norm_one]; exact h2)
      rw [this, norm_one]
    rw [norm_mul] at h3
    have h4 := hAdm.1 c
    have h5 := hAdm.1 ((Polynomial.derivative Gp).eval (C (rootInInteger Ch u hstd)))
    nlinarith [norm_nonneg (π c), norm_nonneg (π ((Polynomial.derivative Gp).eval (C (rootInInteger Ch u hstd))))]
  obtain ⟨θ', hθ', hroot', hnear⟩ := (hHF L).2.2.1 (Gp.map π) θ hc1 (hLh hθL) hθ1 (by
    rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe]
    simp only [coe_nnnorm, NNReal.coe_pow]
    rw [hder]; simpa using hval)
  have hnear' : ‖θ' - π (C (rootInInteger Ch u hstd))‖ < 1 := by
    rw [hθπ]
    rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, hder] at hnear
    exact hnear
  unfold shiftedRootPresentation
  rw [rootOfPoint_eq hS π hAdm θ' hroot' hnear']
  exact hθ'

theorem apply_mem_henselization_adjoinTuple (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hHF : LocalMonomialization.HenselizationProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u)) {b : Desingularization.AbsorbingWords.RealHahnSeries κ} (hb : b ∈ adjoinTuple (K ⊔ k⟮u⟯) a)
    (hb1 : ‖b‖ ≤ 1) (ψ : adjoinTuple (K ⊔ k⟮u⟯) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hψ1 : ∀ x, ψ (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a) x) =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (e * b) x)
    (hψ2 : ∀ i, ψ ⟨a i, mem_adjoinTuple_sup K u a i⟩ = a i) (x : adjoinTuple (K ⊔ k⟮u⟯) a) :
    ψ x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) := by
  obtain ⟨E, hE⟩ := (hHenselizationIsImmediateIdempotent (adjoinTuple (K ⊔ k⟮u⟯) a)).1
  have hLE : ∀ y ∈ adjoinTuple (K ⊔ k⟮u⟯) a, y ∈ E := fun y hy => by
    have := (hHenselizationIsImmediateIdempotent (adjoinTuple (K ⊔ k⟮u⟯) a)).2.1 hy
    rw [← hE] at this; exact this
  have hEh : ∀ y, y ∈ E → y ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) := fun y hy => by
    have : y ∈ (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := hy
    rwa [hE] at this
  have hhE : ∀ y, y ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K ⊔ k⟮u⟯) a) → y ∈ E := fun y hy => by
    have : y ∈ (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by rw [hE]; exact hy
    exact this
  refine hEh _ ?_
  have hKL : ∀ y ∈ K, y ∈ adjoinTuple (K ⊔ k⟮u⟯) a := fun y hy => sup_adjoin_le_adjoinTuple K u a (le_sup_adjoin u hy)
  have huL : u ∈ adjoinTuple (K ⊔ k⟮u⟯) a := sup_adjoin_le_adjoinTuple K u a (mem_sup_adjoin u)
  have hGensSubAdjoin : insert θ (range Ch.coordinates) ∪ insert u (range a) ⊆ (adjoinTuple (K ⊔ k⟮u⟯) a : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
    rintro s (hs | hs)
    · rcases hs with hs | ⟨l, hs⟩
      · rw [hs]; exact hKL _ (localRing_le_toSubalgebra Ch (root_mem_localRing Ch hstd))
      · rw [← hs]; exact hKL _ (localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l))
    · rcases hs with hs | ⟨i, hs⟩
      · rw [hs]; exact huL
      · rw [← hs]; exact mem_adjoinTuple_sup K u a i
  have hMS : adjoinTuple (K ⊔ k⟮u⟯) a ≤ adjoin k (insert θ (range Ch.coordinates) ∪ insert u (range a)) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact (le_adjoin_root_coordinates hstd).trans (adjoin.mono k _ _ subset_union_left)
    · exact adjoin_le_iff.2 fun y hy => by
        rw [mem_singleton_iff.1 hy]; exact subset_adjoin k _ (Or.inr (mem_insert _ _))
    · exact adjoin_le_iff.2 fun y hy => subset_adjoin k _ (Or.inr (Or.inr hy))
  have hs1 : ‖(e * b)‖ ≤ 1 := norm_mul_le_one_of_norm_le_one H he hb1
  have heb : e * b ∈ adjoinTuple (K ⊔ k⟮u⟯) a := by
    rcases he with he | he <;> rw [he]
    · simpa using hb
    · simpa using neg_mem hb
  have hK : ∀ y (hy : y ∈ K ⊔ k⟮u⟯) (hy' : y ∈ adjoinTuple (K ⊔ k⟮u⟯) a),
      ψ ⟨y, hy'⟩ = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
        (e * b) ⟨y, hy⟩ := fun y hy hy' => hψ1 ⟨y, hy⟩
  refine apply_mem_of_apply_mem_generators hGensSubAdjoin hMS ψ (fun s hs => ?_) x
  rcases hs with hs | hs
  · rcases hs with hs | ⟨l, hs⟩
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [hs]; exact root_mem_sup_adjoin Ch u hstd
      rw [hK s hs' _]
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) = ⟨θ, root_mem_sup_adjoin Ch u hstd⟩ :=
        Subtype.ext hs
      rw [e1]
      exact hhE _ (shiftAction_theta_mem_henselization hHenselizationIsImmediateIdempotent hHF H he htriv hstd hS b hb hb1)
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [← hs]; exact coordinates_mem_sup_adjoin Ch u l
      rw [hK s hs' _]
      have h1 := (isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val hs1).1.1.2 l
        ⟨Ch.coordinates l, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l)⟩ rfl
      simp only [AlgHom.comp_apply] at h1
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) =
          IntermediateField.inclusion (le_sup_adjoin u) ⟨Ch.coordinates l, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l)⟩ :=
        Subtype.ext (by simpa using hs.symm)
      rw [e1, h1]
      refine hLE _ (add_mem (hKL _ (localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l))) ?_)
      split_ifs
      · exact mul_mem huL heb
      · exact zero_mem _
  · rcases hs with hs | ⟨i, hs⟩
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [hs]; exact mem_sup_adjoin u
      rw [hK s hs' _]
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) = ⟨u, mem_sup_adjoin u⟩ :=
        Subtype.ext hs
      rw [e1, shiftAction_apply_u H isPointOverValuation_val hs1]
      exact hLE _ huL
    · have e1 : (⟨s, hGensSubAdjoin (Or.inr (Or.inr ⟨i, hs⟩))⟩ : adjoinTuple (K ⊔ k⟮u⟯) a) = ⟨a i, mem_adjoinTuple_sup K u a i⟩ :=
        Subtype.ext hs.symm
      rw [e1, hψ2 i]
      exact hLE _ (mem_adjoinTuple_sup K u a i)

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
