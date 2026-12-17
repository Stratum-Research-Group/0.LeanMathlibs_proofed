import Desingularization.SemistableReduction.PolydiscInvariance.PullbackSubalgebra
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.PullbackChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def pullbackXCoords (P : K →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) L) : Fin C'.r → K := fun i => partialInv P (C'.x i)
noncomputable def pullbackYCoords (P : K →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) L) : Fin C'.c → K := fun i => partialInv P (C'.y i)
noncomputable def pullbackWCoords (P : K →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) L) : Fin C'.s → K := fun i => partialInv P (C'.W i)

section
variable (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L)
include hL

theorem apply_pullbackXCoords (i) : P (pullbackXCoords P C' i) = C'.x i := apply_partialInv_of_mem_localRing hL C' (C'.x_mem i).1
theorem apply_pullbackYCoords (i) : P (pullbackYCoords P C' i) = C'.y i := apply_partialInv_of_mem_localRing hL C' (C'.y_mem i).1
theorem apply_pullbackWCoords (i) : P (pullbackWCoords P C' i) = C'.W i := apply_partialInv_of_mem_localRing hL C' (C'.W_mem i)
theorem pullbackXCoords_mem (i) : pullbackXCoords P C' i ∈ pullbackSubalgebra P C' := partialInv_mem_pullbackSubalgebra hL C' (C'.x_mem i).1
theorem pullbackYCoords_mem (i) : pullbackYCoords P C' i ∈ pullbackSubalgebra P C' := partialInv_mem_pullbackSubalgebra hL C' (C'.y_mem i).1
theorem pullbackWCoords_mem (i) : pullbackWCoords P C' i ∈ pullbackSubalgebra P C' := partialInv_mem_pullbackSubalgebra hL C' (C'.W_mem i)

theorem pullbackXCoords_ne_zero (i) : pullbackXCoords P C' i ≠ 0 := by
  intro h
  have := apply_pullbackXCoords hL C' i
  rw [h, map_zero] at this
  exact C'.valIndep.1 i this.symm

theorem nonUnits_pullbackSubalgebra_eq_spanIn : Desingularization.LogRegularModels.nonUnits (pullbackSubalgebra P C') = Desingularization.LogRegularModels.spanIn (pullbackSubalgebra P C') (Set.range (pullbackXCoords P C') ∪ Set.range (pullbackYCoords P C')) := by
  ext f
  rw [mem_nonUnits_pullbackSubalgebra_iff]
  constructor
  · rintro ⟨hf, hl⟩
    obtain ⟨a, b, ha, hb, he⟩ := C'.max_eq (P f) ((mem_pullbackSubalgebra_iff C').1 hf) hl
    have hf' : f = ∑ i, partialInv P (a i) * pullbackXCoords P C' i + ∑ j, partialInv P (b j) * pullbackYCoords P C' j := by
      apply (P : K →+* Ω).injective
      simp only [AlgHom.coe_toRingHom, map_add, map_sum, map_mul, apply_pullbackXCoords hL C', apply_pullbackYCoords hL C',
        apply_partialInv_of_mem_localRing hL C' (ha _), apply_partialInv_of_mem_localRing hL C' (hb _)]
      exact he
    show f ∈ Submodule.span (pullbackSubalgebra P C') _
    rw [hf']
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
    · have := Submodule.smul_mem (Submodule.span (pullbackSubalgebra P C') (Set.range (pullbackXCoords P C') ∪ Set.range (pullbackYCoords P C')))
        (⟨partialInv P (a i), partialInv_mem_pullbackSubalgebra hL C' (ha i)⟩ : pullbackSubalgebra P C') (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      simpa [Subalgebra.smul_def] using this
    · have := Submodule.smul_mem (Submodule.span (pullbackSubalgebra P C') (Set.range (pullbackXCoords P C') ∪ Set.range (pullbackYCoords P C')))
        (⟨partialInv P (b j), partialInv_mem_pullbackSubalgebra hL C' (hb j)⟩ : pullbackSubalgebra P C') (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      simpa [Subalgebra.smul_def] using this
  · intro hf
    change f ∈ Submodule.span (pullbackSubalgebra P C') _ at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨pullbackXCoords_mem hL C' i, by rw [apply_pullbackXCoords hL C']; exact (C'.x_mem i).2⟩
      · exact ⟨pullbackYCoords_mem hL C' j, by rw [apply_pullbackYCoords hL C']; exact (C'.y_mem j).2⟩
    | zero => exact ⟨zero_mem _, by simp⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact Valuation.map_add_lt _ hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem a.2 hx.1, ?_⟩
      rw [map_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (le_one_of_mem_localRing C' _ ((mem_pullbackSubalgebra_iff C').1 a.2)) (by positivity) hx.2

theorem apply_aeval_optionElim (f : K) (q : MvPolynomial (Option (Fin C'.s)) k) :
    P (aeval (fun o => Option.elim o f (pullbackWCoords P C')) q) = aeval (fun o => Option.elim o (P f) C'.W) q := by
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext o
  cases o <;> simp [apply_pullbackWCoords hL C']

theorem aeval_optionElim_mem_pullbackSubalgebra {f : K} (hf : f ∈ pullbackSubalgebra P C') (q : MvPolynomial (Option (Fin C'.s)) k) :
    aeval (fun o => Option.elim o f (pullbackWCoords P C')) q ∈ pullbackSubalgebra P C' :=
  aeval_mem_subalgebra _ _ (fun o => by cases o <;> simp [hf, pullbackWCoords_mem hL C']) q

theorem exists_aeval_mem_nonUnits_pderiv_isUnitIn {f : K} (hf : f ∈ pullbackSubalgebra P C') : ∃ q : MvPolynomial (Option (Fin C'.s)) k, q ≠ 0 ∧
    aeval (fun o => Option.elim o f (pullbackWCoords P C')) q ∈ Desingularization.LogRegularModels.nonUnits (pullbackSubalgebra P C') ∧
    Desingularization.LogRegularModels.IsUnitIn (pullbackSubalgebra P C') (aeval (fun o => Option.elim o f (pullbackWCoords P C')) (pderiv none q)) := by
  obtain ⟨G, h1, h2⟩ := C'.res_sep (P f) ((mem_pullbackSubalgebra_iff C').1 hf)
  refine ⟨(optionEquivLeft k (Fin C'.s)).symm G, ?_, ?_, ?_⟩
  · intro hq
    have : G = 0 := by
      have := congrArg (optionEquivLeft k (Fin C'.s)) hq
      simpa using this
    rw [this] at h2
    simp at h2
  · rw [mem_nonUnits_pullbackSubalgebra_iff]
    refine ⟨aeval_optionElim_mem_pullbackSubalgebra hL C' hf _, ?_⟩
    rw [apply_aeval_optionElim hL C', aeval_optionElim_eq_eval, AlgEquiv.apply_symm_apply]
    exact h1
  · rw [isUnitIn_pullbackSubalgebra_iff C' (aeval_optionElim_mem_pullbackSubalgebra hL C' hf _), apply_aeval_optionElim hL C', aeval_optionElim_pderiv_none, AlgEquiv.apply_symm_apply]
    exact h2

theorem isResidueTranscendenceBasis_pullbackWCoords : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (pullbackSubalgebra P C') (pullbackWCoords P C') := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · have hm : aeval (pullbackWCoords P C') p ∈ pullbackSubalgebra P C' := aeval_mem_subalgebra _ _ (pullbackWCoords_mem hL C') p
    rw [isUnitIn_pullbackSubalgebra_iff C' hm, MvPolynomial.comp_aeval_apply]
    have : (fun i => P (pullbackWCoords P C' i)) = C'.W := funext (apply_pullbackWCoords hL C')
    rw [this]
    exact C'.resIndep p hp
  · obtain ⟨q, hq, h1, -⟩ := exists_aeval_mem_nonUnits_pderiv_isUnitIn hL C' hf
    exact ⟨q, hq, h1⟩

theorem eq_fieldRange : L = P.fieldRange := by
  ext z
  rw [hL z, AlgHom.mem_fieldRange]

theorem trdeg_eq_numCoordinates : Algebra.trdeg k K = ((C'.r + C'.c + C'.s : ℕ) : Cardinal.{u}) := by
  rw [C'.dim_eq]
  exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (eq_fieldRange hL).symm)).trdeg_eq
end
end Desingularization.SemistableReduction.CubeTranslations.PullbackChart
