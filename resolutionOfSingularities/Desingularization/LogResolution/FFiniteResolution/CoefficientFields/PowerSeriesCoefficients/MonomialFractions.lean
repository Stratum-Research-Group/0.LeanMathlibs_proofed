import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartOfAdjoinWithInverse
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PPowerSpanLocalized
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.BoundaryPSpanning
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PerronRefinement
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularChartAlongChain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LocalizedPolynomialChart
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsChartOfAdjoinInClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (N : ℕ) (τ : Fin N → Ω), σ.potential = 0 → IsBoundaryPSpanning p w σ τ →
      ∃ (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω))
        (_hr : 0 < Desingularization.rationalRank (Desingularization.restrict w (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)))
        (_hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
          (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p) (β : Ω),
        (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w C.ambientSubring ∧ σ.U ∈ adicCompletion w C.ambientSubring ∧
        (∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (σ.ch.boundary p w i)) ∧
        (∀ k, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((σ.ch.y k : σ.ch.S) : Ω)) ∧
        IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ ∧
        IsMonomialInCompletion w C.ambientSubring (C.boundary p w) β ∧ w β = w σ.U ∧ σ.U / β ∈ adicCompletion w C.ambientSubring ∧
        (∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}),
          ∃ m ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}), IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m) ∧
        (∀ f ∈ C.ambientSubring, f ∈ closureSubfield w K₀)

def ExistsChartOfAdjoin : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), σ.potential = 0 →
      ∃ (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) (β : Ω),
        (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w C.ambientSubring ∧ σ.U ∈ adicCompletion w C.ambientSubring ∧
        (∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (σ.ch.boundary p w i)) ∧
        (∀ k, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((σ.ch.y k : σ.ch.S) : Ω)) ∧
        IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ ∧
        IsMonomialInCompletion w C.ambientSubring (C.boundary p w) β ∧ w β = w σ.U ∧ σ.U / β ∈ adicCompletion w C.ambientSubring ∧
        (∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}),
          ∃ m ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}), IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem coe_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (s : C.S) :
    ((s : l) : Ω) ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨_, s.2, rfl⟩

theorem exists_prod_pow_mul_inv_mem_adicCompletion (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ∈ R)
    (hx0 : ∀ i, x i ≠ 0) {g : Ω} (hg : IsMonomialInCompletion w R x g) : ∃ m : ℕ, (∏ i, x i) ^ m * g⁻¹ ∈ adicCompletion w R := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hg
  refine ⟨∑ i, (a i).natAbs, ?_⟩
  have e1 : (∏ i, x i) ^ (∑ j, (a j).natAbs) * (e * ∏ i, x i ^ a i)⁻¹ =
      e⁻¹ * ∏ i, x i ^ ((∑ j, (a j).natAbs : ℕ) - (a i)).toNat := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
    rw [mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hle : (a i) ≤ ((∑ j, (a j).natAbs : ℕ) : ℤ) := by
      have h1 : (a i).natAbs ≤ ∑ j, (a j).natAbs :=
        Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : a i ≤ ((a i).natAbs : ℤ) := Int.le_natAbs
      omega
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, ← zpow_add₀ (hx0 i)]
    congr 1; ring
  rw [e1]
  exact (completionSubring w R hw).mul_mem hei ((completionSubring w R hw).prod_mem fun i _ => (completionSubring w R hw).pow_mem (mem_adicCompletion_of_mem w R (hx i)) _)

theorem rationalRank_pos_of_isRankOneFunctionFieldValuation (κ : Subfield Ω) (L : IntermediateField κ Ω) (hv : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    0 < Desingularization.rationalRank (Desingularization.restrict w L) := by
  obtain ⟨x, hx0, hx1⟩ := hv.2.2
  have hpos : 0 < Desingularization.restrict w L x := pos_iff_ne_zero.2 hx0
  have hmem : 1 ∈ {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x} := by
    refine ⟨fun _ => x, fun _ h => hx0 (by simp only at h; rw [h, map_zero]), fun a ha => ?_⟩
    have h1 : Desingularization.restrict w L x ^ a 0 = Desingularization.restrict w L x ^ (0 : ℤ) := by
      rw [zpow_zero]; simpa using ha
    have h2 : a 0 = 0 := zpow_right_injective₀ hpos hx1 h1
    funext i; rw [Subsingleton.elim i 0, h2]; rfl
  exact lt_of_lt_of_le one_pos (le_csSup (ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card κ L hv) hmem)

theorem ne_zero_of_isMonomialInCompletion {R : Subring Ω} {r : ℕ} {x : Fin r → Ω} (hx0 : ∀ i, x i ≠ 0) {g : Ω}
    (hg : IsMonomialInCompletion w R x g) : g ≠ 0 := by
  obtain ⟨e, -, he0, -, a, rfl⟩ := hg
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_closureSubfield_of_mem_ambientSubring (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) :
    ∀ f ∈ C.ambientSubring, f ∈ closureSubfield w K₀ := by
  intro f hf
  obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hf
  have hκ : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ closureSubfield w K₀ := fun x =>
    Subfield.subset_closure (σ.inF _ (σ.l.algebraMap_mem x))
  let F : IntermediateField σ.κ Ω := (closureSubfield w K₀).toIntermediateField hκ
  have hle : σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} ≤ F := by
    refine sup_le (fun x hx => Subfield.subset_closure (σ.inF x hx)) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact Subfield.subset_closure σ.Uin
  exact hle y.2

theorem isPPowerInvariant_of_closure_div_monomial [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) {N : ℕ}
    (τ : Fin N → Ω) (hinv : IsBoundaryPSpanning p w σ τ)
    (hS : (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w C.ambientSubring) (hU : σ.U ∈ adicCompletion w C.ambientSubring)
    (hbd : ∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (σ.ch.boundary p w i))
    (hclos : ∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}),
          ∃ m ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}), IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m) :
    IsPPowerInvariant (p := p) w C.ambientSubring (C.boundary p w) τ := by
  have hvff := GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hB : IsCoordPBasis p w C := chartCoordsArePBasis p Ω w σ.κ _ σ.ffin hvff C
  obtain ⟨i1, i2, hdom, htop⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ _ σ.ffin hvff σ.thickU C hB
  have hw : ∀ y : C.ambientSubring, w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hunit : ∀ y : C.ambientSubring, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ C.ambientSubring := fun y hy => inv_mem_of_valuation_eq_one C.ambientSubring hdom y.2 hy
  have hRC : σ.centerSubring ≤ StepCompletionInclusions.completionSubring w C.ambientSubring := StepCompletionInclusions.centerRing_le_completionSubring (σ := σ.toUniformizationState) hunit hS hU
  have hHat : adicCompletion w σ.centerSubring ⊆ adicCompletion w C.ambientSubring := StepCompletionInclusions.adicCompletion_subset_of_subset w (fun x hx => hRC hx)
  have hτC : ∀ i, τ i ∈ adicCompletion w C.ambientSubring := fun i => hHat (hinv.2 i)
  have hbdC : ∀ i, C.boundary p w i ∈ C.ambientSubring := fun i => coe_mem_ambientSubring C (C.x i)
  have hbd0 : ∀ i, C.boundary p w i ≠ 0 := boundary_ne_zero C
  set μ := ∏ i, σ.ch.boundary p w i with hμdef
  set μp := ∏ i, C.boundary p w i with hμpdef
  have hμp : μp ∈ adicCompletion w C.ambientSubring := (completionSubring w C.ambientSubring hw).prod_mem fun i _ => mem_adicCompletion_of_mem w C.ambientSubring (hbdC i)
  let L := pPowerSpanLocalizedSubring C.ambientSubring hw hμp τ hτC
  have hμ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero σ.ch i
  have hden : ∃ k : ℕ, μp ^ k * μ⁻¹ ∈ adicCompletion w C.ambientSubring := by
    have := fun i => exists_prod_pow_mul_inv_mem_adicCompletion C.ambientSubring hw hbdC hbd0 (hbd i)
    choose m hm using this
    refine ⟨∑ i, m i, ?_⟩
    have e : μp ^ (∑ i, m i) * μ⁻¹ = ∏ i, (μp ^ m i * (σ.ch.boundary p w i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμdef, Finset.prod_inv_distrib]
    rw [e]; exact (completionSubring w C.ambientSubring hw).prod_mem fun i _ => hm i
  have hμR : μ ∈ σ.centerSubring := σ.centerSubring.prod_mem fun i _ => boundary_mem_closure_centerLocalization w σ.ch σ.U i
  have hμinv : μ⁻¹ ∈ L := by
    obtain ⟨m, hm⟩ := exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant (x := σ.ch.boundary p w) (fun i => boundary_mem_closure_centerLocalization w σ.ch σ.U i) hinv.1
    obtain ⟨k, hk⟩ := hden
    have hy : μ ^ (p * m + 1) ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan C.ambientSubring hw hμp τ (pPowerSpan_mono hHat τ hm)
    have hyinv : (μ ^ (p * m + 1))⁻¹ ∈ L := by
      refine inv_mem_pPowerSpanLocalized C.ambientSubring hw hμp τ hτC hy (pow_ne_zero _ hμ0) (m := k * (p * m + 1)) ?_
      have e : μp ^ (k * (p * m + 1)) * (μ ^ (p * m + 1))⁻¹ = (μp ^ k * μ⁻¹) ^ (p * m + 1) := by
        rw [mul_pow, pow_mul, inv_pow]
      rw [e]; exact (completionSubring w C.ambientSubring hw).pow_mem hk _
    have hpow : (μ ^ m) ^ p ∈ L := by
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan C.ambientSubring hw hμp τ ?_
      have := frobenius_mul_mem_pPowerSpan C.ambientSubring hw τ ((pPowerSpanSubring (p := p) C.ambientSubring hw τ hτC).one_mem)
        ((completionSubring w C.ambientSubring hw).pow_mem (hHat (mem_adicCompletion_of_mem w σ.centerSubring hμR)) m)
      simpa using this
    have e : μ⁻¹ = (μ ^ m) ^ p * (μ ^ (p * m + 1))⁻¹ := by
      rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm m p, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    rw [e]; exact L.mul_mem hpow hyinv
  have hRL : ∀ f ∈ adicCompletion w σ.centerSubring, f ∈ L := by
    intro f hf
    obtain ⟨K, a, ha, he⟩ := hinv.1 f hf
    have h1 : μ ^ (p * K) * f ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan C.ambientSubring hw hμp τ (pPowerSpan_mono hHat τ ⟨a, ha, he⟩)
    have e : f = (μ⁻¹) ^ (p * K) * (μ ^ (p * K) * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv _) h1
  have hclR : Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}) ≤ σ.centerSubring := by
    refine Subring.closure_le.2 ?_
    rintro z (hz | hz)
    · obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hz
      exact coe_mem_closure_centerLocalization σ.ch σ.U ⟨s, hs⟩
    · rw [Set.mem_singleton_iff.1 hz]; exact U_mem_closure_centerLocalization σ.ch σ.U
  have hCL : ∀ f ∈ C.ambientSubring, f ∈ L := by
    intro f hf
    obtain ⟨a, ha, m, hm, hmm, rfl⟩ := hclos f hf
    have haL : a ∈ L := hRL a (mem_adicCompletion_of_mem w σ.centerSubring (hclR ha))
    have hmL : m ∈ L := hRL m (mem_adicCompletion_of_mem w σ.centerSubring (hclR hm))
    have hm0 : m ≠ 0 := ne_zero_of_isMonomialInCompletion hbd0 hmm
    obtain ⟨k, hk⟩ := exists_prod_pow_mul_inv_mem_adicCompletion C.ambientSubring hw hbdC hbd0 hmm
    have hminv : m⁻¹ ∈ L := inv_mem_pPowerSpanLocalized C.ambientSubring hw hμp τ hτC hmL hm0 hk
    rw [div_eq_mul_inv]; exact L.mul_mem haL hminv
  exact isPPowerInvariant_of_hasJacobianPBasis w (completionPBasisOfPBasisOfAdicFiner p) hc C.ambientSubring (C.boundary p w) hbdC τ
    (hasJacobianPBasis_of_hasJacobianPBasisCoordinates _ _ τ ⟨i1, i2, hdom, htop, hτC, _, C.absoluteCoords p w,
      fun i => AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C i, hB.1, hB.2,
      fun i => hCL _ (AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C i)⟩)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

theorem existsChartOfAdjoinInClosure_of_existsChartOfAdjoin (hC : ExistsChartOfAdjoin.{u} p) : ExistsChartOfAdjoinInClosure.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ N τ hpot hinv0
  obtain ⟨C, β, hS, hU, hbd, hy, hψm, hβ, hβw, hUβ, hclos⟩ := hC Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot
  have hr := MonomialFractions.rationalRank_pos_of_isRankOneFunctionFieldValuation σ.κ _ (GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff)
  have hI := MonomialFractions.isPPowerInvariant_of_closure_div_monomial hc σ C τ hinv0 hS hU hbd hclos
  refine ⟨C, hr, fun f hf => ?_, β, hS, hU, hbd, hy, hψm, hβ, hβw, hUβ, hclos, MonomialFractions.mem_closureSubfield_of_mem_ambientSubring σ C⟩
  obtain ⟨K, a, ha, he⟩ := hI f hf
  exact ⟨p * K, a, ha, he⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem isMonomialInCompletion_ne_zero {R : Subring Ω} {r : ℕ} {x : Fin r → Ω} (hx0 : ∀ i, x i ≠ 0) {g : Ω}
    (hg : IsMonomialInCompletion w R x g) : g ≠ 0 := by
  obtain ⟨e, -, he0, -, a, rfl⟩ := hg
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))

section
variable (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
include hw

theorem isMonomialInCompletion_one : IsMonomialInCompletion w R x 1 :=
  ⟨1, mem_adicCompletion_of_mem w R R.one_mem, one_ne_zero, by rw [inv_one]; exact mem_adicCompletion_of_mem w R R.one_mem, 0, by simp⟩

include hx0 in
theorem isMonomialInCompletion_mul {f g : Ω} (hf : IsMonomialInCompletion w R x f) (hg : IsMonomialInCompletion w R x g) : IsMonomialInCompletion w R x (f * g) := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  obtain ⟨e', he', he0', hei', a', rfl⟩ := hg
  refine ⟨e * e', (completionSubring w R hw).mul_mem he he', mul_ne_zero he0 he0', ?_, a + a', ?_⟩
  · rw [mul_inv]; exact (completionSubring w R hw).mul_mem hei hei'
  · have : ∏ i, x i ^ (a + a') i = (∏ i, x i ^ a i) * ∏ i, x i ^ a' i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hx0 i)]
    rw [this]; ring

theorem isMonomialInCompletion_of_inv_mem {h : Ω} (hh : h ∈ R) (hh0 : h ≠ 0) (hhi : h⁻¹ ∈ R) : IsMonomialInCompletion w R x h :=
  ⟨h, mem_adicCompletion_of_mem w R hh, hh0, mem_adicCompletion_of_mem w R hhi, 0, by simp⟩

variable (A : Subring Ω)

def monomialFractions : Subring Ω where
  carrier := {f | ∃ a ∈ A, ∃ m ∈ A, IsMonomialInCompletion w R x m ∧ f = a / m}
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, isMonomialInCompletion_one R hw x, by simp⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, isMonomialInCompletion_one R hw x, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, m, hm, hmm, rfl⟩ ⟨a', ha', m', hm', hmm', rfl⟩
    exact ⟨a * m' + m * a', A.add_mem (A.mul_mem ha hm') (A.mul_mem hm ha'), m * m', A.mul_mem hm hm',
      isMonomialInCompletion_mul R hw x hx0 hmm hmm',
      div_add_div _ _ (isMonomialInCompletion_ne_zero hx0 hmm) (isMonomialInCompletion_ne_zero hx0 hmm')⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, m, hm, hmm, rfl⟩ ⟨a', ha', m', hm', hmm', rfl⟩
    exact ⟨a * a', A.mul_mem ha ha', m * m', A.mul_mem hm hm', isMonomialInCompletion_mul R hw x hx0 hmm hmm',
      div_mul_div_comm _ _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, m, hm, hmm, rfl⟩
    exact ⟨-a, A.neg_mem ha, m, hm, hmm, (neg_div _ _).symm⟩

theorem mem_monomialFractions_of_mem {a : Ω} (ha : a ∈ A) : a ∈ monomialFractions R hw x hx0 A :=
  ⟨a, ha, 1, A.one_mem, isMonomialInCompletion_one R hw x, (div_one a).symm⟩

theorem div_mem_monomialFractions {a m : Ω} (ha : a ∈ A) (hm : m ∈ A) (hmm : IsMonomialInCompletion w R x m) : a / m ∈ monomialFractions R hw x hx0 A :=
  ⟨a, ha, m, hm, hmm, rfl⟩

theorem inv_mem_monomialFractions {y : Ω} (hy : y ∈ monomialFractions R hw x hx0 A) (hym : IsMonomialInCompletion w R x y) : y⁻¹ ∈ monomialFractions R hw x hx0 A := by
  obtain ⟨a, ha, m, hm, hmm, rfl⟩ := hy
  have hm0 := isMonomialInCompletion_ne_zero hx0 hmm
  have hy0 := isMonomialInCompletion_ne_zero hx0 hym
  have ha0 : a ≠ 0 := fun h => hy0 (by rw [h, zero_div])
  refine ⟨m, hm, a, ha, ?_, by rw [inv_div]⟩
  have : a = (a / m) * m := by field_simp
  rw [this]; exact isMonomialInCompletion_mul R hw x hx0 hym hmm

include hx0 in
theorem isMonomialInCompletion_pow {f : Ω} (hf : IsMonomialInCompletion w R x f) (N : ℕ) : IsMonomialInCompletion w R x (f ^ N) := by
  induction N with
  | zero => rw [pow_zero]; exact isMonomialInCompletion_one R hw x
  | succ N ih => rw [pow_succ]; exact isMonomialInCompletion_mul R hw x hx0 ih hf

end

theorem val_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (s : C.S) :
    ((s : l) : Ω) ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨_, s.2, rfl⟩

theorem isMonomialInCompletion_of_isUnitTimesMonomial {κ : Subfield Ω} {l L : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (C : CoordinateChart p w κ L)
    (hr : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w l)) (hSpC : (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring)
    (hbdC : ∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) {g : l} (hg : Desingularization.IsUnitTimesMonomial Sp.S Sp.x g) :
    IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (g : Ω) := by
  obtain ⟨e, a, hga⟩ := hg
  have heinv : ((((e⁻¹ : Sp.Sˣ) : Sp.S) : l) : Ω) = ((((e : Sp.S) : l) : Ω))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have : ((e⁻¹ : Sp.Sˣ) : Sp.S) * (e : Sp.S) = 1 := by simp
    have h2 : (((((e⁻¹ : Sp.Sˣ) : Sp.S) * (e : Sp.S) : Sp.S) : l) : Ω) = 1 := by rw [this]; rfl
    rwa [Subalgebra.coe_mul, IntermediateField.coe_mul] at h2
  have he0 : ((((e : Sp.S) : l) : Ω)) ≠ 0 := by
    have : ((e⁻¹ : Sp.Sˣ) : Sp.S) * (e : Sp.S) = 1 := by simp
    have h2 : (((((e⁻¹ : Sp.Sˣ) : Sp.S) * (e : Sp.S) : Sp.S) : l) : Ω) = 1 := by rw [this]; rfl
    rw [Subalgebra.coe_mul, IntermediateField.coe_mul] at h2
    exact right_ne_zero_of_mul_eq_one h2
  refine ⟨(((e : Sp.S) : l) : Ω), mem_adicCompletion_of_mem w C.ambientSubring (hSpC (val_mem_ambientSubring Sp e)), he0, ?_,
    fun j => a (Fin.cast hr j), ?_⟩
  · rw [← heinv]; exact mem_adicCompletion_of_mem w C.ambientSubring (hSpC (val_mem_ambientSubring Sp _))
  · have hz : ∀ (y : l) (n : ℤ), ((y ^ n : l) : Ω) = (y : Ω) ^ n := fun y n => map_zpow₀ l.val y n
    rw [hga]
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, hz, hbdC]
    congr 1
    exact (Fintype.prod_equiv (finCongr hr) _ _ (fun j => rfl)).symm

theorem closure_le_monomialFractions_of_isDenRefinement {κ : Subfield Ω} {l : IntermediateField κ Ω} (S0 Sp : CoordinateChart p w κ l)
    (href : S0.IsDenRefinement p w Sp) (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx0 : ∀ i, x i ≠ 0) (hSpR : (Sp.ambientSubring : Set Ω) ⊆ R) (hunitR : ∀ e ∈ R, w e = 1 → e⁻¹ ∈ R)
    (hmono : ∀ g : l, Desingularization.IsUnitTimesMonomial Sp.S Sp.x g → IsMonomialInCompletion w R x (g : Ω)) (U : Ω) :
    Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) ≤ monomialFractions R hw x hx0 (Subring.closure ((S0.ambientSubring : Set Ω) ∪ {U})) := by
  set A := Subring.closure ((S0.ambientSubring : Set Ω) ∪ {U}) with hAdef
  set T := monomialFractions R hw x hx0 A with hTdef
  have hA0 : ∀ s : S0.S, ((s : l) : Ω) ∈ A := fun s => Subring.subset_closure (Or.inl (val_mem_ambientSubring S0 s))
  have hBS : ∀ z ∈ S0.B, z ∈ S0.S := fun z hz =>
    (S0.loc z).2 ⟨z, hz, 1, S0.B.one_mem, map_one _, (div_one _).symm⟩
  let Ll : Subalgebra κ l :=
    { carrier := {z | ((z : l) : Ω) ∈ T}
      mul_mem' := fun {a b} ha hb => T.mul_mem ha hb
      add_mem' := fun {a b} ha hb => T.add_mem ha hb
      one_mem' := T.one_mem
      zero_mem' := T.zero_mem
      algebraMap_mem' := fun c => mem_monomialFractions_of_mem R hw x hx0 A (hA0 ⟨_, S0.S.algebraMap_mem c⟩) }
  obtain ⟨sF, b, hsA, hbA, hbm, hB⟩ := href.2.1
  obtain ⟨_, hloc⟩ := hB
  have hB'L : (S0.B ⊔ Algebra.adjoin κ ((fun a => a / b) '' (sF : Set l))) ≤ Ll := by
    refine sup_le (fun z hz => mem_monomialFractions_of_mem R hw x hx0 A (hA0 ⟨z, hBS z hz⟩)) (Algebra.adjoin_le ?_)
    rintro _ ⟨a, ha, rfl⟩
    show (((a / b : l)) : Ω) ∈ T
    rw [IntermediateField.coe_div]
    exact div_mem_monomialFractions R hw x hx0 A (hA0 ⟨a, hBS a (hsA a ha)⟩) (hA0 ⟨b, hBS b hbA⟩) (hmono b hbm)
  have hSpT : ∀ s : Sp.S, ((s : l) : Ω) ∈ T := by
    intro s
    obtain ⟨g, hg, h, hh, hv, he⟩ := (hloc (s : l)).1 s.2
    have hv' : w ((h : l) : Ω) = 1 := hv
    have hh0 : ((h : l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
    have hhS : h ∈ Sp.S := (hloc h).2 ⟨h, hh, 1, Subalgebra.one_mem _, map_one _, (div_one h).symm⟩
    have hhR : ((h : l) : Ω) ∈ R := hSpR (val_mem_ambientSubring Sp ⟨h, hhS⟩)
    have hhi : ((h : l) : Ω)⁻¹ ∈ R := hunitR _ hhR hv'
    have e : ((s : l) : Ω) = ((g : l) : Ω) * ((h : l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]
    exact T.mul_mem (hB'L hg) (inv_mem_monomialFractions R hw x hx0 A (hB'L hh) (isMonomialInCompletion_of_inv_mem R hw x hhR hh0 hhi))
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hSpT ⟨s, hs⟩
  · rintro _ rfl
    exact mem_monomialFractions_of_mem R hw x hx0 A (Subring.subset_closure (Or.inr rfl))

theorem exists_eq_div_of_isDenRefinement_of_eq_div_unit_mul_pow {κ : Subfield Ω} {l : IntermediateField κ Ω} (S0 Sp : CoordinateChart p w κ l)
    (href : S0.IsDenRefinement p w Sp) (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx0 : ∀ i, x i ≠ 0) (hSpR : (Sp.ambientSubring : Set Ω) ⊆ R) (hunitR : ∀ e ∈ R, w e = 1 → e⁻¹ ∈ R)
    (hmono : ∀ g : l, Desingularization.IsUnitTimesMonomial Sp.S Sp.x g → IsMonomialInCompletion w R x (g : Ω)) (U b : Ω) (hb : IsMonomialInCompletion w R x b)
    (hclosP : ∀ f ∈ R, ∃ a ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}), ∃ e ∈ R, w e = 1 ∧ ∃ N : ℕ,
        e * b ^ N ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) ∧ f = a / (e * b ^ N)) :
    ∀ f ∈ R, ∃ a ∈ Subring.closure ((S0.ambientSubring : Set Ω) ∪ {U}),
      ∃ m ∈ Subring.closure ((S0.ambientSubring : Set Ω) ∪ {U}), IsMonomialInCompletion w R x m ∧ f = a / m := by
  intro f hf
  have hle := closure_le_monomialFractions_of_isDenRefinement S0 Sp href R hw x hx0 hSpR hunitR hmono U
  obtain ⟨a, ha, e, he, hew, N, hm, rfl⟩ := hclosP f hf
  have he0 : e ≠ 0 := fun h0 => by rw [h0, map_zero] at hew; exact zero_ne_one hew
  have hmm : IsMonomialInCompletion w R x (e * b ^ N) :=
    isMonomialInCompletion_mul R hw x hx0 (isMonomialInCompletion_of_inv_mem R hw x he he0 (hunitR e he hew)) (isMonomialInCompletion_pow R hw x hx0 hb N)
  have hT : a / (e * b ^ N) ∈ monomialFractions R hw x hx0 (Subring.closure ((S0.ambientSubring : Set Ω) ∪ {U})) := by
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ (hle ha) (inv_mem_monomialFractions R hw x hx0 _ (hle hm) hmm)
  exact hT

theorem boundary_ne_zero {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) :
    C.boundary p w i ≠ 0 := by
  have h := C.chart.2.1.1 i
  intro h0; apply h
  exact Subtype.ext h0

theorem valuation_ambientSubring_le_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) :
    ∀ y : C.ambientSubring, w (y : Ω) ≤ 1 := by
  rintro ⟨y, hy⟩
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hy
  obtain ⟨-, -, -, hle, -⟩ := C.regm
  exact hle ⟨s, hs⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime]

def LocalizedPolynomialChartHypothesis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (Sp : CoordinateChart p w κ l) (U c b : Ω), ThickLocalUniformization.IsFFinite κ p → Transcendental l U →
    c ∈ Sp.ambientSubring → b ∈ Sp.ambientSubring → b ≠ 0 → w (U - c) ≤ w b →
    (∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧ w (((U - c) / b) ^ n + ∑ i, a i * ((U - c) / b) ^ (i : ℕ)) < 1) →
    ∀ (hr : Desingularization.rationalRank (Desingularization.restrict w (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω)) = Desingularization.rationalRank (Desingularization.restrict w l)),
    Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω)) = Desingularization.residueTrdeg κ (Desingularization.restrict w l) →
    ∃ C : CoordinateChart p w κ (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω),
      (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring ∧ (U - c) / b ∈ C.ambientSubring ∧
      (∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) ∧
      (∀ e ∈ C.ambientSubring, w e = 1 → e⁻¹ ∈ C.ambientSubring) ∧
      (∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}), ∃ e ∈ C.ambientSubring, w e = 1 ∧ ∃ N : ℕ,
        e * b ^ N ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) ∧ f = a / (e * b ^ N))

section
variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
  {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def HasChartOfAdjoin (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  ∃ (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) (β : Ω),
    (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w C.ambientSubring ∧ σ.U ∈ adicCompletion w C.ambientSubring ∧
    (∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (σ.ch.boundary p w i)) ∧
    (∀ k, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((σ.ch.y k : σ.ch.S) : Ω)) ∧
    IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ ∧
    IsMonomialInCompletion w C.ambientSubring (C.boundary p w) β ∧ w β = w σ.U ∧ σ.U / β ∈ adicCompletion w C.ambientSubring ∧
    (∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}),
      ∃ m ∈ Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}), IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m)

def PolyChartInput (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  ∃ (Sp : CoordinateChart p w σ.κ σ.l) (c b β : Ω), RefinesMonomially p w σ.ch Sp ∧ c ∈ Sp.ambientSubring ∧ b ∈ Sp.ambientSubring ∧ b ≠ 0 ∧
    w (σ.U - c) ≤ w b ∧
    (∃ bl : σ.l, (bl : Ω) = b ∧ Desingularization.IsUnitTimesMonomial Sp.S Sp.x bl) ∧
    (∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧
      w (((σ.U - c) / b) ^ n + ∑ i, a i * ((σ.U - c) / b) ^ (i : ℕ)) < 1) ∧
    (∀ (hr : Desingularization.rationalRank (Desingularization.restrict w (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) =
        Desingularization.rationalRank (Desingularization.restrict w σ.l))
      (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)),
      (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring → (σ.U - c) / b ∈ C.ambientSubring → (∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) →
      (∀ e ∈ C.ambientSubring, w e = 1 → e⁻¹ ∈ C.ambientSubring) → IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ) ∧
    (∃ βl : σ.l, (βl : Ω) = β ∧ Desingularization.IsUnitTimesMonomial Sp.S Sp.x βl) ∧ w β = w σ.U ∧
    σ.U / β ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {(σ.U - c) / b})

theorem hasChartOfAdjoin_of_polyChartInput (hP : LocalizedPolynomialChartHypothesis.{u} p) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hin : PolyChartInput σ) :
    HasChartOfAdjoin σ := by
  obtain ⟨Sp, c, b, β, href, hc, hb, hb0, hUb, ⟨bl, hbl, hblm⟩, hres, hψ, ⟨βl, hβl, hβm⟩, hβw, hUβ⟩ := hin
  have hr : Desingularization.rationalRank (Desingularization.restrict w (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) =
      Desingularization.rationalRank (Desingularization.restrict w σ.l) := σ.rrU.trans σ.rr.symm
  have hd : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) =
      Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) := σ.ddU.trans σ.dd.symm
  obtain ⟨C, hSpC, hT, hbdC, hunit, hclosP⟩ :=
    hP Ω w σ.κ σ.l Sp σ.U c b σ.ffin σ.Utr hc hb hb0 hUb hres hr hd
  have hw := valuation_ambientSubring_le_one C
  have hx0 := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.boundary_ne_zero C
  have hmono : ∀ g : σ.l, Desingularization.IsUnitTimesMonomial Sp.S Sp.x g → IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (g : Ω) :=
    fun g hg => isMonomialInCompletion_of_isUnitTimesMonomial Sp C hr hSpC hbdC hg
  have hS0C : (σ.ch.ambientSubring : Set Ω) ⊆ C.ambientSubring := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hSpC (val_mem_ambientSubring Sp ⟨s, href.1.1 hs⟩)
  have hUC : σ.U ∈ C.ambientSubring := by
    have e : σ.U = c + b * ((σ.U - c) / b) := by field_simp; ring
    have h1 : c + b * ((σ.U - c) / b) ∈ C.ambientSubring := C.ambientSubring.add_mem (hSpC hc) (C.ambientSubring.mul_mem (hSpC hb) hT)
    rwa [← e] at h1
  have hbM : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) b := hbl ▸ hmono bl hblm
  have hclR : Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {(σ.U - c) / b}) ≤ C.ambientSubring :=
    Subring.closure_le.2 (Set.union_subset hSpC (Set.singleton_subset_iff.2 hT))
  refine ⟨C, β, fun z hz => mem_adicCompletion_of_mem w C.ambientSubring (hS0C hz), mem_adicCompletion_of_mem w C.ambientSubring hUC,
    fun i => hmono _ (href.1.2.2 i), fun k => hmono _ (href.2 k), hψ hr C hSpC hT hbdC hunit,
    hβl ▸ hmono βl hβm, hβw, mem_adicCompletion_of_mem w C.ambientSubring (hclR hUβ), ?_⟩
  exact exists_eq_div_of_isDenRefinement_of_eq_div_unit_mul_pow σ.ch Sp href.1 C.ambientSubring hw (C.boundary p w) hx0 hSpC hunit hmono σ.U b hbM hclosP

end

def ForallHasChartOfAdjoin : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), σ.potential = 0 → HasChartOfAdjoin σ

def PolyChartInputOrChartOfAdjoin : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), σ.potential = 0 → PolyChartInput σ ∨ HasChartOfAdjoin σ

variable {p}

theorem forallHasChartOfAdjoin_of_polyChartInputOrChartOfAdjoin (hP : LocalizedPolynomialChartHypothesis.{u} p) (hS : PolyChartInputOrChartOfAdjoin.{u} p) : ForallHasChartOfAdjoin.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot
  rcases hS Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot with h | h
  · exact hasChartOfAdjoin_of_polyChartInput hP σ h
  · exact h

theorem existsChartOfAdjoin_of_forallHasChartOfAdjoin (h : ForallHasChartOfAdjoin.{u} p) : ExistsChartOfAdjoin.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot
  exact h Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot

theorem existsChartOfAdjoinInClosure_of_polyChartInputOrChartOfAdjoin (hP : LocalizedPolynomialChartHypothesis.{u} p) (hS : PolyChartInputOrChartOfAdjoin.{u} p) : ExistsChartOfAdjoinInClosure.{u} p :=
  existsChartOfAdjoinInClosure_of_existsChartOfAdjoin (existsChartOfAdjoin_of_forallHasChartOfAdjoin (forallHasChartOfAdjoin_of_polyChartInputOrChartOfAdjoin hP hS))

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartValuationClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialExponent Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem existsBoundaryPSpanningChart_of_existsChartOfAdjoinInClosure (hC : ExistsChartOfAdjoinInClosure.{u} p) : ExistsBoundaryPSpanningChartAtZeroPotential.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ N τ hpot hinvP
  obtain ⟨C, hr, hinv, β, hS, hU, hbd, hy, hψm, hβ, hβw, hUβ, hclos, hcl⟩ :=
    hC Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ N τ hpot hinvP
  have hI := MonomialFractions.isPPowerInvariant_of_closure_div_monomial hc σ C τ hinvP hS hU hbd hclos
  obtain ⟨hsp, hrk⟩ := chartDataSpansAndRankResidue (p := p) Ω w hc κ₀ K₀ (n + 1) r₀ d₀ ψ K hK σ N τ _ C hr hinv
    (GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff) σ.thickU (inValuationClosure_self w _) (inValuationClosure_self w _)
  have hunit : ∀ y : C.ambientSubring, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ C.ambientSubring :=
    AdicCompletionMembership.regularLocalChartData_inv_mem_of_valuation_eq_one (dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv)
  have hR : σ.centerSubring ≤ StepCompletionInclusions.completionSubring w C.ambientSubring := StepCompletionInclusions.centerRing_le_completionSubring hunit hS hU
  have hRhat : adicCompletion w σ.centerSubring ⊆ adicCompletion w C.ambientSubring := StepCompletionInclusions.adicCompletion_subset_of_subset w (fun x hx => hR hx)
  have hShat : adicCompletion w σ.ch.ambientSubring ⊆ adicCompletion w C.ambientSubring := StepCompletionInclusions.adicCompletion_subset_of_subset w hS
  refine ⟨dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv, β, hψm, ⟨hRhat, hbd⟩, ?_, ⟨hβ, hβw, hUβ⟩,
    hsp, hrk, ?_, hy, ?_, hI⟩
  · intro g hg
    exact monomialTransfersOfHatSubset Ω w σ.ch.ambientSubring C.ambientSubring (σ.ch.boundary p w) (C.boundary p w) hShat hbd g
      (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart σ.ch le_rfl hg)
  · intro A d hinc hx0 hInD f hf
    let D : Subring Ω :=
      { carrier := monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))
        zero_mem' := hInD.1 σ.ch.ambientSubring.zero_mem
        one_mem' := hInD.1 σ.ch.ambientSubring.one_mem
        add_mem' := add_mem_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) A
        mul_mem' := mul_mem_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) A
        neg_mem' := neg_mem_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ A }
    have hle : Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}) ≤ D :=
      Subring.closure_le.2 (Set.union_subset hInD.1 (Set.singleton_subset_iff.2 hInD.2))
    obtain ⟨a, ha, m, hm, hmm, rfl⟩ := hclos f hf
    exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialExponent.div_mem_monomialFractionClosure _ A (hle ha) (hle hm) (monomialTransfersOfHatSubset Ω w _ _ _ _ hinc hx0 m hmm)
      (hinc (mem_adicCompletion_of_mem w C.ambientSubring hf))
  · intro f
    rw [hK]; exact hcl f.1 f.2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem valuation_series_eq_one {T su : Ω} {uu : ℕ → Ω} (hT : w T ≤ 1) (hu0 : w (uu 0) = 1)
    (hu1 : ∀ i, 1 ≤ i → w (uu i) < 1) (hs : ValuationHasSum w (fun i => uu i * T ^ i) su) : w su = 1 := by
  obtain ⟨N, hN⟩ := hs 1 one_pos
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [Finset.sum_range_succ'] at h1
  set S := ∑ i ∈ Finset.range N, uu (i + 1) * T ^ (i + 1) with hSdef
  have hS : w S < 1 := by
    refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hT)).trans_lt (hu1 _ (Nat.succ_pos i))
  have hf0 : w (uu 0 * T ^ 0) = 1 := by rw [pow_zero, mul_one, hu0]
  have htot : w (S + uu 0 * T ^ 0) = 1 := by
    rw [Valuation.map_add_eq_of_lt_right w (hS.trans_le hf0.symm.le), hf0]
  have e : su = (su - (S + uu 0 * T ^ 0)) + (S + uu 0 * T ^ 0) := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (h1.trans_le htot.symm.le), htot]

theorem isMonomialInCompletion_of_boundary_eq {κ : Subfield Ω} {l L : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (C : CoordinateChart p w κ L)
    (hr : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w l)) (hSpC : (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring)
    (hbdC : ∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) {f : Ω} (h : IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) f) :
    IsMonomialInCompletion w C.ambientSubring (C.boundary p w) f := by
  have hle : Sp.ambientSubring ≤ C.ambientSubring := fun x hx => hSpC hx
  obtain ⟨e, he, he0, hei, a, rfl⟩ := h
  refine ⟨e, JacobianPBasis.adicCompletion_mono hle he, he0, JacobianPBasis.adicCompletion_mono hle hei, fun j => a (Fin.cast hr j), ?_⟩
  simp only [hbdC]
  congr 1
  exact (Fintype.prod_equiv (finCongr hr) _ _ (fun j => rfl)).symm

theorem isMonomialInCompletion_mul_of_valuation_eq_one (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1)
    (hunit : ∀ y : R, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ R) {r : ℕ} {x : Fin r → Ω} {m P : Ω} (hm : IsMonomialInCompletion w R x m)
    (hP : P ∈ adicCompletion w R) (hP1 : w P = 1) : IsMonomialInCompletion w R x (m * P) := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, map_zero] at hP1; exact zero_ne_one hP1
  have hPi : P⁻¹ ∈ adicCompletion w R := ClosedBallIdeal.inv_mem_adicCompletion w hunit hP hP1
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨e * P, (completionSubring w R hw).mul_mem he hP, mul_ne_zero he0 hP0, ?_, a, by ring⟩
  rw [mul_inv]; exact (completionSubring w R hw).mul_mem hei hPi

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isMonomialInCompletion_of_eq_mul_series_valuation_one [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (Sp : CoordinateChart p w σ.κ σ.l) (c b ψ₀ G : Ω) (g : ℕ → Ω) (hψ₀ : IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) ψ₀)
    (hg : ∀ k, g k ∈ adicCompletion w Sp.ambientSubring) (hG : ValuationHasSum w (fun k => g k * ((σ.U - c) / b) ^ k) G) (hG1 : w G = 1)
    (hψ : ψ = ψ₀ * G)
    (hr : Desingularization.rationalRank (Desingularization.restrict w (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) =
        Desingularization.rationalRank (Desingularization.restrict w σ.l))
    (C : CoordinateChart p w σ.κ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω))
    (hSpC : (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring) (hT : (σ.U - c) / b ∈ C.ambientSubring)
    (hbdC : ∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) (hunit : ∀ e ∈ C.ambientSubring, w e = 1 → e⁻¹ ∈ C.ambientSubring) :
    IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ := by
  have hvff := GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hB : IsCoordPBasis p w C := chartCoordsArePBasis p Ω w σ.κ _ σ.ffin hvff C
  obtain ⟨i1, i2, hdom, htop⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ _ σ.ffin hvff σ.thickU C hB
  have hII : Ideal.span {x : C.ambientSubring | w (x : Ω) < 1} = IsLocalRing.maximalIdeal C.ambientSubring := by
    apply le_antisymm
    · rw [Ideal.span_le]; intro x hx; exact (hdom x).2.2 hx
    · intro x hx; exact Ideal.subset_span ((hdom x).2.1 hx)
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : C.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : C.ambientSubring | w (x : Ω) < 1}) ^ k := by
    rw [hII]; exact htop
  have hw : ∀ y : C.ambientSubring, w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hle : Sp.ambientSubring ≤ C.ambientSubring := fun x hx => hSpC hx
  have hGC : G ∈ adicCompletion w C.ambientSubring := AdicExpansion.mem_adicCompletion_of_valuationHasSum w C.ambientSubring hw hinj
    (fun k => (completionSubring w C.ambientSubring hw).mul_mem (JacobianPBasis.adicCompletion_mono hle (hg k)) (mem_adicCompletion_of_mem w C.ambientSubring (C.ambientSubring.pow_mem hT k))) hG
  have hm := isMonomialInCompletion_mul_of_valuation_eq_one C.ambientSubring hw (fun y hy => hunit y y.2 hy) (isMonomialInCompletion_of_boundary_eq Sp C hr hSpC hbdC hψ₀) hGC hG1
  rwa [← hψ] at hm

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

variable (p : ℕ) [Fact p.Prime]

variable {p}

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω}
  {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def PolyChartInputUnitSeries (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : Prop :=
  ∃ (Sp : CoordinateChart p w σ.κ σ.l) (c b β : Ω), RefinesMonomially p w σ.ch Sp ∧ c ∈ Sp.ambientSubring ∧ b ∈ Sp.ambientSubring ∧ b ≠ 0 ∧
    w (σ.U - c) ≤ w b ∧
    (∃ bl : σ.l, (bl : Ω) = b ∧ Desingularization.IsUnitTimesMonomial Sp.S Sp.x bl) ∧
    (∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧
      w (((σ.U - c) / b) ^ n + ∑ i, a i * ((σ.U - c) / b) ^ (i : ℕ)) < 1) ∧
    (∃ (ψ₀ G : Ω) (g : ℕ → Ω), IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) ψ₀ ∧ (∀ k, g k ∈ adicCompletion w Sp.ambientSubring) ∧
      ValuationHasSum w (fun k => g k * ((σ.U - c) / b) ^ k) G ∧ w G = 1 ∧ ψ = ψ₀ * G) ∧
    (∃ βl : σ.l, (βl : Ω) = β ∧ Desingularization.IsUnitTimesMonomial Sp.S Sp.x βl) ∧ w β = w σ.U ∧
    σ.U / β ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {(σ.U - c) / b})

theorem polyChartInput_of_unitSeries [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (h : PolyChartInputUnitSeries σ) : PolyChartInput σ := by
  obtain ⟨Sp, c, b, β, href, hc', hb, hb0, hUb, hbm, hres, ⟨ψ₀, G, g, hψ₀, hg, hG, hG1, hψ⟩, hβ⟩ := h
  exact ⟨Sp, c, b, β, href, hc', hb, hb0, hUb, hbm, hres,
    fun hr C hSpC hT hbdC hunit =>
      isMonomialInCompletion_of_eq_mul_series_valuation_one hc σ Sp c b ψ₀ G g hψ₀ hg hG hG1 hψ hr C hSpC hT hbdC hunit, hβ⟩

end

variable (p) in
def PolyChartInputUnitSeriesOrChartOfAdjoin : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), σ.potential = 0 → PolyChartInputUnitSeries σ ∨ HasChartOfAdjoin σ

theorem polyChartInputOrChartOfAdjoin_of_unitSeries (h : PolyChartInputUnitSeriesOrChartOfAdjoin.{u} p) : PolyChartInputOrChartOfAdjoin.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot
  rcases h Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot with h | h
  · exact Or.inl (polyChartInput_of_unitSeries hc σ h)
  · exact Or.inr h

theorem localizedPolynomialChartHypothesis : LocalizedPolynomialChartHypothesis.{u} p := localizedPolynomialChart

theorem existsChartOfAdjoinInClosure_of_unitSeries (hS : PolyChartInputUnitSeriesOrChartOfAdjoin.{u} p) : ExistsChartOfAdjoinInClosure.{u} p :=
  existsChartOfAdjoinInClosure_of_polyChartInputOrChartOfAdjoin localizedPolynomialChartHypothesis (polyChartInputOrChartOfAdjoin_of_unitSeries hS)

theorem existsBoundaryPSpanningChart_of_unitSeries (hS : PolyChartInputUnitSeriesOrChartOfAdjoin.{u} p) : ExistsBoundaryPSpanningChartAtZeroPotential.{u} p :=
  existsBoundaryPSpanningChart_of_existsChartOfAdjoinInClosure (existsChartOfAdjoinInClosure_of_unitSeries hS)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
