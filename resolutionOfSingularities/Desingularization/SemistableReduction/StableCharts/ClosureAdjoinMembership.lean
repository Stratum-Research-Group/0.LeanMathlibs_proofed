import Desingularization.SemistableReduction.StableCharts.ClosureDerivationContinuity
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable abbrev closureSubring (K : IntermediateField k Ω) : Subring Ω := K.toSubfield.topologicalClosure.toSubring

theorem fourthNormalizer_mem_adjoinUAndS (Y : PushedEmbedding X) : ((X.ν₄ : K) : Ω) ∈ adjoinUAndS Y := (le_sup_left : K ≤ adjoinUAndS Y) (X.ν₄ : K).2

theorem pushVariables_div_parameter_mem_closureAdjoinUAndS (Y : PushedEmbedding X) (i : Fin X.e) : Y.s' i / Y.u ∈ closureAdjoinUAndS Y :=
  le_topologicalClosure _ ((adjoinUAndS Y).div_mem (pushVariables_mem_adjoinUAndS Y i) (parameter_mem_adjoinUAndS Y))

theorem scaledRatio_mem_closureAdjoinUAndS (Y : PushedEmbedding X) (i : Fin X.e) : scaledRatio Y i ∈ closureAdjoinUAndS Y :=
  le_topologicalClosure _ ((adjoinUAndS Y).mul_mem (fourthNormalizer_mem_adjoinUAndS Y) ((adjoinUAndS Y).div_mem (pushVariables_mem_adjoinUAndS Y i) (parameter_mem_adjoinUAndS Y)))

theorem isNullSeriesValue_derivation (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) (D : Derivation k (closureAdjoinUAndS Y) Ω) (M : ℝ≥0)
    (hDb : ∀ g : closureAdjoinUAndS Y, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) (hK : ∀ f : K, D ⟨f, le_closureAdjoinUAndS Y f.2⟩ ∈ K)
    (hu : ∀ g : closureAdjoinUAndS Y, (g : Ω) = Y.u → D g = 0) (hs : ∀ i (g : closureAdjoinUAndS Y), (g : Ω) = Y.s' i → D g = 0)
    (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) (hQ : Y.Q f ∈ closureAdjoinUAndS Y)
    (hP : pointAtZero X (b : K) ∈ closureAdjoinUAndS Y) :
    IsNullSeriesValue (closureSubring K) (scaledRatio Y) (D ⟨Y.Q f, hQ⟩) (D ⟨pointAtZero X (b : K), hP⟩) := by
  obtain ⟨c, hct, hcK, hc0, hsum⟩ := exists_hasSum_fourthExtensionMap_evalPoint hT X b
  have hS := hsum (scaledRatio Y) (norm_scaledRatio_le_one Y)
  rw [show X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) (scaledRatio Y)) b = Y.Q f from (Y.Q_eq b f hf).symm] at hS
  let cE : (Fin X.e →₀ ℕ) → closureAdjoinUAndS Y := fun d => ⟨c d, mem_closureAdjoinUAndS_of_mem_closure Y (hcK d)⟩
  let sE : Fin X.e → closureAdjoinUAndS Y := fun i => ⟨scaledRatio Y i, scaledRatio_mem_closureAdjoinUAndS Y i⟩
  let term : (Fin X.e →₀ ℕ) → closureAdjoinUAndS Y := fun d => cE d * ∏ i, sE i ^ d i
  have hterm : ∀ d, ((term d : closureAdjoinUAndS Y) : Ω) = c d * ∏ i, scaledRatio Y i ^ d i := fun d => by
    simp [term, cE, sE]
  have hSum : HasSum term ⟨Y.Q f, hQ⟩ := by
    have hind : Topology.IsInducing ((closureAdjoinUAndS Y).val) := Topology.IsInducing.subtypeVal
    refine (hind.hasSum_iff term ⟨Y.Q f, hQ⟩).1 ?_
    have : ((closureAdjoinUAndS Y).val ∘ term) = fun d => c d * ∏ i, scaledRatio Y i ^ d i := funext hterm
    rw [this]; exact hS
  have hDS := hSum.map D (continuous_derivation_of_bounded D M hDb)
  set ν : closureAdjoinUAndS Y := ⟨((X.ν₄ : K) : Ω), le_closureAdjoinUAndS Y (X.ν₄ : K).2⟩
  have hν0 : (ν : Ω) ≠ 0 := PushedEmbedding.fourthNormalizer_ne_zero X
  set κ : Ω := D ν / (ν : Ω)
  have hκK : κ ∈ K := K.div_mem (hK (X.ν₄ : K)) (X.ν₄ : K).2
  have hw : ∀ i, D ⟨Y.s' i / Y.u, pushVariables_div_parameter_mem_closureAdjoinUAndS Y i⟩ = 0 := by
    intro i
    have hu0 : Y.u ≠ 0 := fun h => by
      have := (ProductChartPushforward.nnnorm_pushedEmbedding_variables Y).1; rw [h, nnnorm_zero] at this; exact Y.ru_pos.ne this
    have e1 : (⟨Y.s' i / Y.u, pushVariables_div_parameter_mem_closureAdjoinUAndS Y i⟩ : closureAdjoinUAndS Y) * ⟨Y.u, le_topologicalClosure _ (parameter_mem_adjoinUAndS Y)⟩ =
        ⟨Y.s' i, le_topologicalClosure _ (pushVariables_mem_adjoinUAndS Y i)⟩ := Subtype.ext (by simp [div_mul_cancel₀ _ hu0])
    have h2 := congrArg D e1
    rw [D.leibniz, hu ⟨Y.u, le_topologicalClosure _ (parameter_mem_adjoinUAndS Y)⟩ rfl, hs i ⟨Y.s' i, le_topologicalClosure _ (pushVariables_mem_adjoinUAndS Y i)⟩ rfl,
      smul_zero, zero_add, Algebra.smul_def] at h2
    simp only [IntermediateField.algebraMap_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_left hu0
  have hsE : ∀ i, D (sE i) = κ * (sE i : Ω) := by
    intro i
    have e2 : sE i = ν * ⟨Y.s' i / Y.u, pushVariables_div_parameter_mem_closureAdjoinUAndS Y i⟩ := Subtype.ext rfl
    rw [e2, D.leibniz, hw, smul_zero, zero_add, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    simp only [κ]; field_simp
  let c' : (Fin X.e →₀ ℕ) → Ω := fun d => D (cE d) + (d.degree : Ω) * κ * c d
  have hDt : ∀ d, D (term d) = c' d * ∏ i, scaledRatio Y i ^ d i := by
    intro d
    simp only [term, c']
    rw [D.leibniz, derivation_prod_pow_eq_degree_mul D sE κ hsE d, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_prod, IntermediateField.coe_pow]
    simp only [cE, sE]
    ring
  refine ⟨c', ?_, fun d => ?_, ?_, ?_⟩
  · refine squeeze_zero_norm (a := fun d => (M + ‖κ‖) * ‖c d‖) (fun d => ?_) ?_
    · simp only [c']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have h1 := hDb (cE d)
        have h1' : ‖D (cE d)‖ ≤ M * ‖c d‖ := by exact_mod_cast h1
        nlinarith [norm_nonneg κ, norm_nonneg (c d)]
      · rw [norm_mul, norm_mul]
        have h3 : ‖((d.degree : ℕ) : Ω)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one Ω _
        have h4 : ‖((d.degree : ℕ) : Ω)‖ * ‖κ‖ * ‖c d‖ ≤ 1 * ‖κ‖ * ‖c d‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (norm_nonneg _)
        nlinarith [norm_nonneg κ, norm_nonneg (c d), M.2]
    · have := (tendsto_zero_iff_norm_tendsto_zero.1 hct).const_mul (M + ‖κ‖)
      simpa using this
  · simp only [c']
    refine (closureSubring K).add_mem ?_ ((closureSubring K).mul_mem ((closureSubring K).mul_mem ?_ ?_) (hcK d))
    · exact derivation_mem_closure_of_mem_closure (le_closureAdjoinUAndS Y) D M hDb hK (cE d) (hcK d)
    · exact natCast_mem (closureSubring K) _
    · exact Subfield.le_topologicalClosure _ hκK
  · have e0 : cE 0 = ⟨pointAtZero X (b : K), hP⟩ := Subtype.ext hc0
    simp only [c', e0]
    simp [Finsupp.degree]
  · have : (fun d => c' d * monomialValue (scaledRatio Y) d) = (D ∘ term) := funext fun d => (hDt d).symm
    rw [this]; exact hDS

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
