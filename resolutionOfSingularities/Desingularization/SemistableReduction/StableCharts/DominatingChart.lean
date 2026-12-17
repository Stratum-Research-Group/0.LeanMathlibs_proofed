import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.WordLengthBounds
import Desingularization.SemistableReduction.StableCharts.EventuallyInLocalHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ChartMonomialProperties
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
namespace WordRelations
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.DominatingCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem exists_monomialChart_denOver_isAdaptedMonomial [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) (hE : HasLocalMonomialization (normValuation Ω) K)
    (hF : IsFullValuation (normValuation Ω) K) {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) {m : ℝ≥0} (hm : m < 1) :
    ∃ C₁ : MonomialChart (normValuation Ω) K, C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ m < C₁.infLogJacobianValuation ^ 4 := by
  obtain ⟨C₀, hD, hS⟩ := hE A hA S₁ hS₁
  obtain ⟨m', hm1, hm2⟩ := exists_between hm
  set θ := NNReal.sqrt (NNReal.sqrt m') with hθ
  have hθ1 : θ < 1 := by
    rw [hθ, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hm2
  have hθ4 : θ ^ 4 = m' := by
    have : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
    rw [this, hθ, NNReal.sq_sqrt, NNReal.sq_sqrt]
  obtain ⟨C₁, hle, hlt⟩ := ((Desingularization.SemistableReduction.Charts.TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw) K hE C₀).2.2.2 hF θ hθ1
  refine ⟨C₁, hD.of_isDominatedBy hle,
    fun ψ hψ => Desingularization.SemistableReduction.Charts.MonomialDivisibility.isAdaptedMonomial_of_isDominatedBy (Desingularization.SemistableReduction.Charts.TrivialOnBase.coordinateIdealsPrime_of_isTrivialOnBase hw) hle (hS ψ hψ), ?_⟩
  calc m < m' := hm1
    _ = θ ^ 4 := hθ4.symm
    _ < C₁.infLogJacobianValuation ^ 4 := pow_lt_pow_left₀ hlt zero_le (by norm_num)

theorem norm_toAlgEquiv_symm (Φ : IsometricFamily K a) (z : Ω) : ‖Φ.g.symm z‖ = ‖z‖ := by
  have := Φ.iso (Φ.g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem toAlgEquiv_mem_henselization (hHenselImmediate : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) ∧ Φ.g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
  have h0 : f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := mem_henselization_of_mem hHenselImmediate hf
  refine ⟨?_, ?_⟩
  · rw [← Φ.hens_eq]; exact ⟨f, h0, rfl⟩
  · rw [← Φ.hens_eq] at h0
    obtain ⟨y, hy, hyf⟩ := h0
    rw [← hyf, AlgEquiv.symm_apply_apply]; exact hy

theorem exists_dominatingChart_localHenselization_mem [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω))
    (hHenselProductCharts : HenselizationInProductCharts k Ω) (hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hE : HasLocalMonomialization (normValuation Ω) K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (C₀ C' : MonomialChart (normValuation Ω) K) :
    ∃ Ctop : MonomialChart (normValuation Ω) K, C'.IsDominatedBy Ctop ∧
      (∀ t, ∀ f ∈ C₀.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) ∧ (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)) ∧
      ∀ t l jj i, (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) := by
  classical
  have hO := Desingularization.SemistableReduction.Charts.TrivialOnBase.localMonomializationSingleModel_of_isTrivialOnBase hw
  have hHenselImmediate := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw
  have hL : ChartHenselizationClosed k Ω (normValuation Ω) := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Desingularization.SemistableReduction.Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)
  have hP1 : ExistsProductChart k Ω := existsProductChart hw
  have hKa : ∀ f ∈ K, f ∈ adjoinTuple K a := fun f hf => (le_sup_left : K ≤ adjoinTuple K a) hf
  have hz : ∀ t l jj (i : Fin (TH.D + 1)), (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) ∧
      ‖(FF t).g.symm ((TH.ψ t l jj).coeff i)‖ ≤ 1 := fun t l jj i =>
    ⟨(toAlgEquiv_mem_henselization hHenselImmediate (FF t) (TH.ψ_mem t l jj i).1).2, by rw [norm_toAlgEquiv_symm]; exact (TH.ψ_mem t l jj i).2⟩
  obtain ⟨C₂, hC₂⟩ := eventually_and hO hE (eventually_isDominatedBy C') (eventually_and hO hE
    (eventually_forall hO hE C' fun t => eventually_and hO hE
      (eventually_map_mem_localHenselization hHenselProductCharts hL hP1 hO hV hE hG (FF t).g (FF t).iso (fun f hf => (toAlgEquiv_mem_henselization hHenselImmediate (FF t) (hKa f hf)).1) C₀)
      (eventually_map_mem_localHenselization hHenselProductCharts hL hP1 hO hV hE hG (FF t).g.symm (norm_toAlgEquiv_symm (FF t))
        (fun f hf => (toAlgEquiv_mem_henselization hHenselImmediate (FF t) (hKa f hf)).2) C₀))
    (eventually_forall hO hE C' fun t => eventually_forall hO hE C' fun l => eventually_forall hO hE C' fun jj =>
      eventually_forall hO hE C' fun i : Fin (TH.D + 1) => eventually_mem_localHenselization_of_mem_henselization hHenselProductCharts hV hE C' hG (hz t l jj i).1 (hz t l jj i).2))
  obtain ⟨h1, h2, h3⟩ := hC₂ C₂ (MonomialChart.IsDominatedBy.refl C₂)
  refine ⟨C₂, h1, fun t f hf => ⟨(h2 t).1 f hf, (h2 t).2 f hf⟩, fun t l jj i => ?_⟩
  by_cases hi : i ≤ TH.D
  · exact h3 t l jj ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((TH.ψ_deg t l jj).trans_lt (not_le.1 hi)), map_zero]
    exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem (Subalgebra.zero_mem _)

end WordRelations
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
