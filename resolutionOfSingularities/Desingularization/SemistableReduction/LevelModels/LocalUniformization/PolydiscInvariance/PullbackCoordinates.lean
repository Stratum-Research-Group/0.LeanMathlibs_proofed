import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PullbackChartRing
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def pullbackXCoord (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.r → K := fun i => partialInv P (C'.x i)
noncomputable def pullbackYCoord (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.c → K := fun i => partialInv P (C'.y i)
noncomputable def pullbackWCoord (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.s → K := fun i => partialInv P (C'.W i)

section
variable (hL : IsImageField P L) (C' : ValuationChart (normValuation Ω) L)
include hL

theorem apply_pullbackXCoord (i) : P (pullbackXCoord P C' i) = C'.x i := apply_partialInv_of_mem_ring hL C' (C'.x_mem i).1
theorem apply_pullbackYCoord (i) : P (pullbackYCoord P C' i) = C'.y i := apply_partialInv_of_mem_ring hL C' (C'.y_mem i).1
theorem apply_pullbackWCoord (i) : P (pullbackWCoord P C' i) = C'.W i := apply_partialInv_of_mem_ring hL C' (C'.W_mem i)

theorem pullbackXCoord_ne_zero (i) : pullbackXCoord P C' i ≠ 0 := by
  intro h
  have := apply_pullbackXCoord hL C' i
  rw [h, map_zero] at this
  exact C'.valIndep.1 i this.symm

theorem apply_pi_div_prod_pullbackXCoord : P (algebraMap k K C'.π / ∏ i, pullbackXCoord P C' i) = C'.x0 := by
  have h0 : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.valIndep.1 i
  rw [map_div₀, P.commutes, map_prod]
  simp only [apply_pullbackXCoord hL C']
  rw [← C'.prod_eq, mul_div_assoc, div_self h0, mul_one]

theorem apply_aeval_optionElim_pullbackWCoord (f : K) (q : MvPolynomial (Option (Fin C'.s)) k) :
    P (aeval (fun o => Option.elim o f (pullbackWCoord P C')) q) = aeval (fun o => Option.elim o (P f) C'.W) q := by
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext o
  cases o <;> simp [apply_pullbackWCoord hL C']

theorem eq_fieldRange : L = P.fieldRange := by
  ext z
  rw [hL z, AlgHom.mem_fieldRange]

theorem trdeg_eq_add_numCoords : Algebra.trdeg k K = ((C'.r + C'.c + C'.s + 0 : ℕ) : Cardinal.{u}) := by
  rw [add_zero, C'.dim_eq]
  exact (P.equivFieldRange.trans (IntermediateField.equivOfEq (eq_fieldRange hL).symm)).trdeg_eq

variable (hc : ∀ c : k, normValuation Ω (algebraMap k Ω c) = vk c)
include hc

theorem pullbackXCoord_mem (i) : pullbackXCoord P C' i ∈ pullbackChartRing (vk := vk) P C' := partialInv_mem_pullbackChartRing hc hL C' (C'.x_mem i).1
theorem pullbackYCoord_mem (i) : pullbackYCoord P C' i ∈ pullbackChartRing (vk := vk) P C' := partialInv_mem_pullbackChartRing hc hL C' (C'.y_mem i).1
theorem pullbackWCoord_mem (i) : pullbackWCoord P C' i ∈ pullbackChartRing (vk := vk) P C' := partialInv_mem_pullbackChartRing hc hL C' (C'.W_mem i)
theorem pi_div_prod_pullbackXCoord_mem : algebraMap k K C'.π / ∏ i, pullbackXCoord P C' i ∈ pullbackChartRing (vk := vk) P C' := by
  rw [mem_pullbackChartRing hc, apply_pi_div_prod_pullbackXCoord hL C']
  exact C'.x0_mem.1

theorem nonunitsIn_pullbackChartRing_eq_span : nonunitsIn (pullbackChartRing (vk := vk) P C') = span (pullbackChartRing (vk := vk) P C')
    ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K C'.π / ∏ i, pullbackXCoord P C' i} ∪ Set.range (pullbackXCoord P C') ∪
      Set.range (pullbackYCoord P C') ∪ Set.range (fun _ : Fin 0 => (1 : K))) := by
  set T : Set K := {f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K C'.π / ∏ i, pullbackXCoord P C' i} ∪ Set.range (pullbackXCoord P C') ∪
      Set.range (pullbackYCoord P C') ∪ Set.range (fun _ : Fin 0 => (1 : K)) with hT
  have key : ∀ (z : Ω) (_ : z ∈ C'.R) (g : K), g ∈ T → partialInv P z * g ∈ Submodule.span (pullbackChartRing (vk := vk) P C') T := by
    intro z hz g hg
    have := Submodule.smul_mem (Submodule.span (pullbackChartRing (vk := vk) P C') T)
      (⟨partialInv P z, partialInv_mem_pullbackChartRing hc hL C' hz⟩ : pullbackChartRing (vk := vk) P C') (Submodule.subset_span hg)
    simpa [Subalgebra.smul_def] using this
  ext f
  rw [mem_nonunitsIn_pullbackChartRing_iff hc]
  constructor
  · rintro ⟨hf, hl⟩
    obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, he⟩ := C'.max_eq (P f) ((mem_pullbackChartRing hc C').1 hf) hl
    have hf' : f = partialInv P a₀ * algebraMap k K ϖ + partialInv P a' * (algebraMap k K C'.π / ∏ i, pullbackXCoord P C' i) +
        ∑ i, partialInv P (a i) * pullbackXCoord P C' i + ∑ j, partialInv P (b j) * pullbackYCoord P C' j := by
      apply (P : K →+* Ω).injective
      simp only [AlgHom.coe_toRingHom, map_add, map_sum, map_mul, apply_pullbackXCoord hL C', apply_pullbackYCoord hL C', apply_pi_div_prod_pullbackXCoord hL C', AlgHom.commutes,
        apply_partialInv_of_mem_ring hL C' (ha _), apply_partialInv_of_mem_ring hL C' (hb _), apply_partialInv_of_mem_ring hL C' ha₀, apply_partialInv_of_mem_ring hL C' ha']
      rw [he, mul_comm a₀]
    show f ∈ Submodule.span (pullbackChartRing (vk := vk) P C') T
    rw [hf']
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.sum_mem _ fun i _ => ?_))
      (Submodule.sum_mem _ fun j _ => ?_)
    · exact key _ ha₀ _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨ϖ, by rw [← hc]; exact hϖ, rfl⟩))))
    · exact key _ ha' _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact key _ (ha i) _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact key _ (hb j) _ (Or.inl (Or.inr ⟨j, rfl⟩))
  · intro hf
    change f ∈ Submodule.span (pullbackChartRing (vk := vk) P C') T at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (((⟨c, hc1, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨i, -⟩
      · exact ⟨(pullbackChartRing (vk := vk) P C').algebraMap_mem (⟨c, le_of_lt hc1⟩ : vk.integer), by rw [P.commutes, hc]; exact hc1⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨pi_div_prod_pullbackXCoord_mem hL C' hc, by rw [apply_pi_div_prod_pullbackXCoord hL C']; exact C'.x0_mem.2⟩
      · exact ⟨pullbackXCoord_mem hL C' hc i, by rw [apply_pullbackXCoord hL C']; exact (C'.x_mem i).2⟩
      · exact ⟨pullbackYCoord_mem hL C' hc j, by rw [apply_pullbackYCoord hL C']; exact (C'.y_mem j).2⟩
      · exact i.elim0
    | zero => exact ⟨zero_mem _, by simp⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact Valuation.map_add_lt _ hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem a.2 hx.1, ?_⟩
      rw [map_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (le_one_of_mem_ring C' _ ((mem_pullbackChartRing hc C').1 a.2)) (by positivity) hx.2

theorem aeval_optionElim_mem_pullbackChartRing {f : K} (hf : f ∈ pullbackChartRing (vk := vk) P C') (q : MvPolynomial (Option (Fin C'.s)) k) (hq : ∀ d, vk (q.coeff d) ≤ 1) :
    aeval (fun o => Option.elim o f (pullbackWCoord P C')) q ∈ pullbackChartRing (vk := vk) P C' :=
  aeval_mem_of_coeff_le_one _ _ (fun o => by cases o <;> simp [hf, pullbackWCoord_mem hL C' hc]) q hq

omit hL hc in
theorem valuation_coeff_pderiv_le {σ : Type} (i : σ) (q : MvPolynomial σ k) (c : NNReal) (hq : ∀ d, vk (q.coeff d) ≤ c) (d : σ →₀ ℕ) :
    vk ((pderiv i q).coeff d) ≤ c := by
  have h1 : vk ((d i : k) + 1) ≤ 1 := add_mem (natCast_mem vk.integer (d i)) (one_mem vk.integer)
  rw [coeff_pderiv, map_mul]
  exact le_trans (mul_le_mul' (hq _) h1) (by rw [mul_one])

theorem exists_isPrimitive_aeval_nonunit_pderiv_isUnit {f : K} (hf : f ∈ pullbackChartRing (vk := vk) P C') : ∃ q : MvPolynomial (Option (Fin C'.s)) k, IsPrimitive vk q ∧
    aeval (fun o => Option.elim o f (pullbackWCoord P C')) q ∈ nonunitsIn (pullbackChartRing (vk := vk) P C') ∧
    IsUnitIn (pullbackChartRing (vk := vk) P C') (aeval (fun o => Option.elim o f (pullbackWCoord P C')) (pderiv none q)) := by
  classical
  obtain ⟨G, h1, h2⟩ := C'.res_sep (P f) ((mem_pullbackChartRing hc C').1 hf)
  set G' : Polynomial (MvPolynomial (Fin C'.s) k) := G.map (MvPolynomial.map (algebraMap (groundValuationRing k (normValuation Ω)) k)) with hG'
  have hGG : G'.map (aeval C'.W : MvPolynomial (Fin C'.s) k →ₐ[k] Ω).toRingHom =
      G.map (aeval C'.W : MvPolynomial (Fin C'.s) (groundValuationRing k (normValuation Ω)) →ₐ[groundValuationRing k (normValuation Ω)] Ω).toRingHom := by
    rw [hG', Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp; rfl
    · intro i; simp
  set q := (optionEquivLeft k (Fin C'.s)).symm G' with hq
  have hq1 : ∀ n, vk (q.coeff n) ≤ 1 := by
    intro n
    rw [← optionEquivLeft_coeff_some_coeff_none, hq, AlgEquiv.apply_symm_apply, hG', Polynomial.coeff_map, MvPolynomial.coeff_map, ← hc]
    exact (MvPolynomial.coeff n.some (G.coeff (n none))).2
  have hd1 : ∀ n, vk ((pderiv none q).coeff n) ≤ 1 := valuation_coeff_pderiv_le none q 1 hq1
  have hder : normValuation Ω (aeval (fun o => Option.elim o (P f) C'.W) (pderiv none q)) = 1 := by
    rw [aeval_optionElim_pderiv_none, hq, AlgEquiv.apply_symm_apply, hGG]; exact h2
  have ht : ∀ o : Option (Fin C'.s), normValuation Ω (Option.elim o (P f) C'.W) ≤ 1 := by
    intro o; cases o
    · exact le_one_of_mem_ring C' _ ((mem_pullbackChartRing hc C').1 hf)
    · exact le_one_of_mem_ring C' _ (C'.W_mem _)
  refine ⟨q, ⟨hq1, ?_⟩, ?_, ?_⟩
  · by_contra hne
    have hlt : ∀ n, vk (q.coeff n) < 1 := fun n => lt_of_le_of_ne (hq1 n) fun h => hne ⟨n, h⟩
    have hlt' : ∀ n, normValuation Ω (algebraMap k Ω ((pderiv none q).coeff n)) < 1 := by
      intro n
      have h1 : vk ((n none : k) + 1) ≤ 1 := add_mem (natCast_mem vk.integer (n none)) (one_mem vk.integer)
      rw [hc, coeff_pderiv, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (hlt _) h1
    exact absurd hder (ne_of_lt (aeval_lt_one_of_coeff_lt_one _ ht _ hlt'))
  · rw [mem_nonunitsIn_pullbackChartRing_iff hc]
    refine ⟨aeval_optionElim_mem_pullbackChartRing hL C' hc hf _ hq1, ?_⟩
    rw [apply_aeval_optionElim_pullbackWCoord hL C', aeval_optionElim_eq_eval_optionEquivLeft, hq, AlgEquiv.apply_symm_apply, hGG]; exact h1
  · rw [isUnitIn_pullbackChartRing_iff hc C' (aeval_optionElim_mem_pullbackChartRing hL C' hc hf _ hd1), apply_aeval_optionElim_pullbackWCoord hL C']
    exact hder

theorem isResidueTranscendenceBasis_pullbackWCoord : IsResidueTranscendenceBasis (pullbackChartRing (vk := vk) P C') (pullbackWCoord P C') := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · have hm : aeval (pullbackWCoord P C') p ∈ pullbackChartRing (vk := vk) P C' := aeval_mem_of_coeff_le_one _ _ (pullbackWCoord_mem hL C' hc) p hp.1
    rw [isUnitIn_pullbackChartRing_iff hc C' hm, MvPolynomial.comp_aeval_apply]
    have : (fun i => P (pullbackWCoord P C' i)) = C'.W := funext (apply_pullbackWCoord hL C')
    rw [this]
    refine C'.resIndep p (fun d => ?_) ?_
    · show normValuation Ω (algebraMap k Ω _) ≤ 1
      rw [hc]; exact hp.1 d
    · obtain ⟨d, hd⟩ := hp.2
      exact ⟨d, by show normValuation Ω (algebraMap k Ω _) = 1; rw [hc]; exact hd⟩
  · obtain ⟨q, hq, h1, -⟩ := exists_isPrimitive_aeval_nonunit_pderiv_isUnit hL C' hc hf
    exact ⟨q, hq, h1⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
