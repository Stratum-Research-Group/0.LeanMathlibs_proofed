import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.WordSystem
import Desingularization.LogResolution.StableChartRefinement.EventuallyOnCharts
import Desingularization.LogResolution.ValuationCharts.AdaptedMonomials
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace AdaptedTowerDatum
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.DominatingCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem exists_valuationChart_hasMonomialDenominators [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (hF : IsFull (normValuation Ω) K) {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) {m : ℝ≥0} (hm : m < 1) :
    ∃ C₁ : ValuationChart (normValuation Ω) K, C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ m < C₁.infLogJacobianNorm ^ 4 := by
  obtain ⟨C₀, hG₀, hD, hS⟩ := hE A hA S₁ hS₁
  obtain ⟨m', hm1, hm2⟩ := exists_between hm
  set θ := NNReal.sqrt (NNReal.sqrt m') with hθ
  have hθ1 : θ < 1 := by
    rw [hθ, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hm2
  have hθ4 : θ ^ 4 = m' := by
    have : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
    rw [this, hθ, NNReal.sq_sqrt, NNReal.sq_sqrt]
  obtain ⟨C₁, hle, hlt⟩ := ((Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE C₀ hG₀).2.2.2 hF θ hθ1
  refine ⟨C₁, hD.of_isDominatedBy hle,
    fun ψ hψ => Desingularization.LogResolution.LocalUniformizationCharts.MonomialDivisibility.isAdaptedMonomial_of_isDominatedBy (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.coordIdealsPrime_of_isTrivialOn hw) hle (hS ψ hψ), ?_⟩
  calc m < m' := hm1
    _ = θ ^ 4 := hθ4.symm
    _ < C₁.infLogJacobianNorm ^ 4 := pow_lt_pow_left₀ hlt zero_le (by norm_num)

theorem norm_toAlgEquiv_symm_apply (Φ : AutomorphismFamily κg K a) (z : Ω) : ‖Φ.g.symm z‖ = ‖z‖ := by
  have := Φ.iso (Φ.g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

theorem toAlgEquiv_and_symm_mem_henselizationOver [CompleteSpace Ω] (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧ Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  have h0 : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := mem_henselizationOver_of_mem hf
  refine ⟨?_, ?_⟩
  · rw [← Φ.hens_eq]; exact ⟨f, h0, rfl⟩
  · rw [← Φ.hens_eq] at h0
    obtain ⟨y, hy, hyf⟩ := h0
    rw [← hyf, AlgEquiv.symm_apply_apply]; exact hy

theorem exists_isDominatedBy_mem_localHenselization [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω))
    (hHenselProductCharts : HenselizationInProductCharts k Ω) (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (C₀ C' : ValuationChart (normValuation Ω) K) (hC₀ : C₀.IsCenterOfFiniteType κg) (hC' : C'.IsCenterOfFiniteType κg) :
    ∃ Ctop : ValuationChart (normValuation Ω) K, C'.IsDominatedBy Ctop ∧
      (∀ t, ∀ f ∈ C₀.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) ∧ (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)) ∧
      ∀ t l jj i, (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) := by
  classical
  have hO := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.localMonomializationOneModelDirected_of_isTrivialOn hw
  have hKa : ∀ f ∈ K, f ∈ adjoinTuple K a := fun f hf => (le_sup_left : K ≤ adjoinTuple K a) hf
  have hz : ∀ t l jj (i : Fin (TH.D + 1)), (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧
      ‖(FF t).g.symm ((TH.ψ t l jj).coeff i)‖ ≤ 1 := fun t l jj i =>
    ⟨(toAlgEquiv_and_symm_mem_henselizationOver (FF t) (TH.ψ_mem t l jj i).1).2, by rw [norm_toAlgEquiv_symm_apply]; exact (TH.ψ_mem t l jj i).2⟩
  obtain ⟨C₂, hG₂, hC₂⟩ := eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C' hC') (eventuallyOnCharts_and hO hE
    (eventuallyOnCharts_forall hO hE C' hC' fun t => eventuallyOnCharts_and hO hE
      (eventuallyOnCharts_apply_mem_localHenselization hHenselProductCharts hO hV hE hG (FF t).g (FF t).iso (FF t).isUniformlyNearId_toAlgEquiv (fun f hf => (toAlgEquiv_and_symm_mem_henselizationOver (FF t) (hKa f hf)).1) C₀ hC₀)
      (eventuallyOnCharts_apply_mem_localHenselization hHenselProductCharts hO hV hE hG (FF t).g.symm (norm_toAlgEquiv_symm_apply (FF t)) (FF t).isUniformlyNearId_toAlgEquiv_symm
        (fun f hf => (toAlgEquiv_and_symm_mem_henselizationOver (FF t) (hKa f hf)).2) C₀ hC₀))
    (eventuallyOnCharts_forall hO hE C' hC' fun t => eventuallyOnCharts_forall hO hE C' hC' fun l => eventuallyOnCharts_forall hO hE C' hC' fun jj =>
      eventuallyOnCharts_forall hO hE C' hC' fun i : Fin (TH.D + 1) => eventuallyOnCharts_mem_localHenselization hHenselProductCharts hV hE C' hC' hG (hz t l jj i).1 (hz t l jj i).2))
  obtain ⟨h1, h2, h3⟩ := hC₂ C₂ (ValuationChart.IsDominatedBy.refl C₂)
  refine ⟨C₂, h1, fun t f hf => ⟨(h2 t).1 f hf, (h2 t).2 f hf⟩, fun t l jj i => ?_⟩
  by_cases hi : i ≤ TH.D
  · exact h3 t l jj ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((TH.ψ_deg t l jj).trans_lt (not_le.1 hi)), map_zero]
    exact LocalHenselization.mem_localHenselization (fun c hc => centerRing_le_centerSubalgebraAdjoin C₂ (mem_centerRing_of_isCenterOfFiniteType hG₂ c hc)) (Subalgebra.zero_mem _)

end AdaptedTowerDatum
end Desingularization.LogResolution.PushedBall.ChartPointTower
