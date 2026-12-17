import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RamifiedStepJacobianMembership
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace RefinedCenterRing
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem zpow_mem_of_mem_of_inv_mem (L : Subring Ω) {y : Ω} (h1 : y ∈ L) (h2 : y⁻¹ ∈ L) (n : ℤ) : y ^ n ∈ L := by
  cases n with
  | ofNat n => simpa using L.pow_mem h1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact L.pow_mem h2 _

omit [Fact p.Prime] [CharP Ω p] in
theorem exists_pow_prod_mul_inv_mem_adicCompletion {R : Subring Ω} (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} {x : Fin r → Ω}
    (hx : ∀ i, x i ∈ R) (hx0 : ∀ i, x i ≠ 0) {g : Ω} (hg : IsMonomialInCompletion w R x g) :
    ∃ m : ℕ, (∏ i, x i) ^ m * g⁻¹ ∈ adicCompletion w R := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hg
  let H := completionSubring w R hw
  refine ⟨∑ i, (a i).natAbs, ?_⟩
  have e1 : (∏ i, x i) ^ (∑ j, (a j).natAbs) * (e * ∏ i, x i ^ a i)⁻¹ =
      e⁻¹ * ∏ i, x i ^ ((∑ j, (a j).natAbs) - (a i)).toNat := by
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
  exact H.mul_mem hei (H.prod_mem fun i _ => H.pow_mem (mem_adicCompletion_of_mem w R (hx i)) _)

theorem adicCompletion_subset_pPowerSpanLocalized {R' Rp : Subring Ω} (hw' : ∀ y : R', w (y : Ω) ≤ 1) {μ' : Ω} {N : ℕ} (τ : Fin N → Ω)
    {r : ℕ} (xp : Fin r → Ω) (hxp0 : ∀ i, xp i ≠ 0)
    (hden : ∀ i, ∃ m : ℕ, μ' ^ m * (xp i)⁻¹ ∈ adicCompletion w R')
    (hinc : adicCompletion w Rp ⊆ adicCompletion w R') (hinv : IsPPowerInvariant (p := p) w Rp xp τ) :
    ∀ f ∈ adicCompletion w Rp, f ∈ pPowerSpanLocalized (p := p) (w := w) R' μ' τ := by
  intro f hf
  obtain ⟨K, a, ha, he⟩ := hinv f hf
  choose m hm using hden
  have hD : μ' ^ (∑ i, m i) * (∏ i, xp i)⁻¹ ∈ adicCompletion w R' := by
    have e : μ' ^ (∑ i, m i) * (∏ i, xp i)⁻¹ = ∏ i, (μ' ^ m i * (xp i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
    rw [e]; exact (completionSubring w R' hw').prod_mem fun i _ => hm i
  refine ⟨(∑ i, m i) * K, ?_⟩
  have hx0 : (∏ i, xp i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxp0 i
  have e : μ' ^ (p * ((∑ i, m i) * K)) * f =
      ((μ' ^ (∑ i, m i) * (∏ i, xp i)⁻¹) ^ K) ^ p * ((∏ i, xp i) ^ (p * K) * f) := by
    rw [← pow_mul, mul_pow, ← pow_mul, inv_pow, show (∑ i, m i) * (K * p) = p * ((∑ i, m i) * K) by ring,
      show K * p = p * K by ring, mul_assoc, ← mul_assoc ((∏ i, xp i) ^ (p * K))⁻¹,
      inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [e]
  exact frobenius_mul_mem_pPowerSpan R' hw' τ ⟨a, fun I => hinc (ha I), he⟩ ((completionSubring w R' hw').pow_mem hD K)

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem refinedCenterRing_le_completionSubring (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) {R' : Subring Ω}
    (hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R') (hS : (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w R')
    (hU : σ.U ∈ adicCompletion w R') : refinedCenterRing p σ Sp ≤ StepCompletionInclusions.completionSubring w R' := by
  let H := StepCompletionInclusions.completionSubring w R'
  let T : Subalgebra σ.κ Ω := { H with algebraMap_mem' := fun x => hS (StepCompletionInclusions.coe_mem_ambientSubring Sp x) }
  have hAT : Sp.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} ≤ T :=
    sup_le (fun y hy => hS hy) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hU))
  unfold refinedCenterRing
  refine Subring.closure_le.mpr ?_
  rintro f ⟨g, hg, h, hh, hw1, rfl⟩
  have hgH : g ∈ H := hAT hg
  have hhH : h ∈ adicCompletion w R' := hAT hh
  rw [div_eq_mul_inv]
  exact H.mul_mem hgH (ClosedBallIdeal.inv_mem_adicCompletion w hunit hhH hw1)

theorem ambientSubring_le_refinedCenterRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) :
    Sp.ambientSubring ≤ refinedCenterRing p σ Sp := fun f hf =>
  Subring.subset_closure ⟨f, (le_sup_left : Sp.S.map σ.l.val ≤ Sp.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) hf,
    1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem localization_mem_of_isDenRefinement {κ : Subfield Ω} {l : IntermediateField κ Ω} (C C' : CoordinateChart p w κ l) (href : C.IsDenRefinement p w C')
    (L H : Subring Ω) {μ' : Ω} (hBL : ∀ z ∈ C.B, ((z : l) : Ω) ∈ L) (hκL : ∀ c : κ, (c : Ω) ∈ L)
    (hCH : ∀ s : C'.S, ((s : l) : Ω) ∈ H)
    (hinvL : ∀ y ∈ L, y ≠ 0 → (∃ m : ℕ, μ' ^ m * y⁻¹ ∈ H) → y⁻¹ ∈ L)
    (hbdden : ∀ i, ∃ m : ℕ, μ' ^ m * (C'.boundary p w i)⁻¹ ∈ H) : ∀ s : C'.S, ((s : l) : Ω) ∈ L := by
  obtain ⟨sF, b, hsA, hbA, hbm, hB⟩ := href.2.1
  obtain ⟨_, hloc⟩ := hB
  have hbinv : ((b : l) : Ω) ≠ 0 → ((b : l) : Ω)⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial C' H hCH hbm
    choose m hm using hbdden
    refine hinvL _ (hBL b hbA) hb0 ⟨(∑ i, m i) * k, ?_⟩
    have hx0 : (∏ i, C'.boundary p w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero C' i
    have hD : μ' ^ (∑ i, m i) * (∏ i, C'.boundary p w i)⁻¹ ∈ H := by
      have e : μ' ^ (∑ i, m i) * (∏ i, C'.boundary p w i)⁻¹ = ∏ i, (μ' ^ m i * (C'.boundary p w i)⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
      rw [e]; exact H.prod_mem fun i _ => hm i
    have e : μ' ^ ((∑ i, m i) * k) * ((b : l) : Ω)⁻¹ =
        (μ' ^ (∑ i, m i) * (∏ i, C'.boundary p w i)⁻¹) ^ k * ((∏ i, C'.boundary p w i) ^ k * ((b : l) : Ω)⁻¹) := by
      rw [mul_pow, ← pow_mul, inv_pow, mul_assoc, ← mul_assoc ((∏ i, C'.boundary p w i) ^ k)⁻¹,
        inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
    rw [e]; exact H.mul_mem (H.pow_mem hD k) hk
  let Ll : Subalgebra κ l :=
    { carrier := {z | ((z : l) : Ω) ∈ L}
      mul_mem' := fun {a b} ha hb => L.mul_mem ha hb
      add_mem' := fun {a b} ha hb => L.add_mem ha hb
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hκL c }
  have hB'L : (C.B ⊔ Algebra.adjoin κ ((fun a => a / b) '' (sF : Set l))) ≤ Ll := by
    refine sup_le (fun z hz => hBL z hz) (Algebra.adjoin_le ?_)
    rintro _ ⟨a, ha, rfl⟩
    show (((a / b : l)) : Ω) ∈ L
    by_cases hb0 : ((b : l) : Ω) = 0
    · have : ((a / b : l) : Ω) = 0 := by rw [IntermediateField.coe_div, hb0, div_zero]
      rw [this]; exact L.zero_mem
    · have : ((a / b : l) : Ω) = (a : Ω) * ((b : l) : Ω)⁻¹ := by
        rw [IntermediateField.coe_div, div_eq_mul_inv]
      rw [this]; exact L.mul_mem (hBL a (hsA a ha)) (hbinv hb0)
  intro s
  obtain ⟨g, hg, h, hh, hv, he⟩ := (hloc (s : l)).1 s.2
  have hv' : w ((h : l) : Ω) = 1 := hv
  have hh0 : ((h : l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
  have hhS : (h⁻¹ : l) ∈ C'.S := (hloc _).2 ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
  have hhR : ((h : l) : Ω)⁻¹ ∈ H := by
    have := hCH ⟨h⁻¹, hhS⟩
    rwa [show (((⟨h⁻¹, hhS⟩ : C'.S) : l) : Ω) = ((h : l) : Ω)⁻¹ from IntermediateField.coe_inv (S := l) h] at this
  have e : ((s : l) : Ω) = ((g : l) : Ω) * ((h : l) : Ω)⁻¹ := by
    rw [he, IntermediateField.coe_div, div_eq_mul_inv]
  rw [e]; exact L.mul_mem (hB'L hg) (hinvL _ (hB'L hh) hh0 ⟨0, by simpa using hhR⟩)
end RefinedCenterRing

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RefinedCenterRing

variable (p : ℕ) [Fact p.Prime]

variable {p}

namespace RefinedCenterRing
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem chart_ambientSubring_subset (σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (X : Set Ω) (L : Subring Ω)
    (hinvL : ∀ y ∈ L, y ≠ 0 → (∃ m : ℕ, (∏ i, σ'.ch.boundary p w i) ^ m * y⁻¹ ∈ σ'.centerSubring) → y⁻¹ ∈ L)
    (hDen : BaseLeMonomialFractionRing p w X σ'.ch) (hX : ∀ x ∈ X, x ∈ L) : ∀ f ∈ σ'.ch.ambientSubring, f ∈ L := by
  have hCR : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ σ'.centerSubring := coe_mem_closure_centerLocalization σ'.ch σ'.U
  obtain ⟨sF, b, hsA, hbA, ⟨bl, hbl, hbm⟩, hB⟩ := hDen
  have hAL : Subring.closure X ≤ L := Subring.closure_le.2 fun z hz => hX z hz
  have hbinv : b ≠ 0 → b⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch σ'.centerSubring hCR hbm
    rw [hbl] at hk
    exact hinvL _ (hAL hbA) hb0 ⟨k, hk⟩
  have hBL : ∀ z ∈ σ'.ch.B, ((z : σ'.l) : Ω) ∈ L := by
    intro z hz
    have hz' : ((z : σ'.l) : Ω) ∈ ((σ'.ch.B.map σ'.l.val : Subalgebra σ'.κ Ω) : Set Ω) :=
      Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
    refine (Subring.closure_le.2 ?_) (hB hz')
    rintro y (hy | ⟨c, hc, rfl⟩)
    · exact hAL (Subring.subset_closure hy)
    · by_cases hb0 : b = 0
      · show c / b ∈ L
        rw [hb0, div_zero]; exact L.zero_mem
      · show c / b ∈ L
        rw [div_eq_mul_inv]; exact L.mul_mem (hAL (hsA c hc)) (hbinv hb0)
  have hSL : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ L := by
    intro s
    obtain ⟨g, hg, h, hh, hv, he⟩ := (σ'.ch.loc (s : σ'.l)).1 s.2
    have hv' : w ((h : σ'.l) : Ω) = 1 := hv
    have hh0 : ((h : σ'.l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
    have hhS : (h⁻¹ : σ'.l) ∈ σ'.ch.S := (σ'.ch.loc _).2 ⟨1, σ'.ch.B.one_mem, h, hh, hv, (one_div h).symm⟩
    have hhR : ((h : σ'.l) : Ω)⁻¹ ∈ σ'.centerSubring := by
      have := hCR ⟨h⁻¹, hhS⟩
      rwa [show (((⟨h⁻¹, hhS⟩ : σ'.ch.S) : σ'.l) : Ω) = ((h : σ'.l) : Ω)⁻¹ from
        IntermediateField.coe_inv (S := σ'.l) h] at this
    have e : ((s : σ'.l) : Ω) = ((g : σ'.l) : Ω) * ((h : σ'.l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]; exact L.mul_mem (hBL g hg) (hinvL _ (hBL h hh) hh0 ⟨0, by simpa using hhR⟩)
  intro f hf
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hf
  exact hSL ⟨z, hz⟩

theorem mem_ambientSubring_of_mem_map_base {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {x : Ω}
    (hx : x ∈ ((C.B.map l.val : Subalgebra κ Ω) : Set Ω)) : x ∈ C.ambientSubring := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hx
  have hzS : z ∈ C.S := (C.loc z).2 ⟨z, hz, 1, C.B.one_mem, map_one _, (div_one _).symm⟩
  exact Subalgebra.mem_map.2 ⟨z, hzS, rfl⟩

end RefinedCenterRing

variable (p : ℕ) [Fact p.Prime]

def FoldedNextCoordInInvariantSet : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (rc : StepRecord p w σ.toUniformizationState) {N : ℕ} (τ : Fin N → Ω),
      IsRamifiedStepFull p w σ σ' rc → IsPPowerInvariant (p := p) w σ.centerSubring (σ.ch.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring → rc.fold = true →
      Desingularization.IsRankOneFunctionFieldValuation rc.κ1 (Desingularization.restrict w rc.l1) ∧ σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ

variable {p}

set_option maxHeartbeats 1000000 in
theorem jacobianMembership_of_foldedNextCoordInInvariantSet (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p)
    (hFU : FoldedNextCoordInInvariantSet.{u} p) : JacobianMembership.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ σ' rc N τ hrel hinv hτ hM
  have hrel0 := hrel
  obtain ⟨-, -, hSpS, -, -, -, href, -, -, ⟨-, hcSp⟩, -, -, ⟨ie, hie, hie1⟩, hζ1, ⟨ν, hζ⟩, -, -, hxn, -, -, hκS, -, -,
    hκ1, -, hκFF, -, -, -, -, S1₀, hS1₀, hS1ring, -, hbdM, hF, hT⟩ := hrel
  obtain ⟨_, _, hdom, -, -⟩ := hSI Ω w hc σ'
  set R' := σ'.centerSubring with hR'
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hμ'h : μ' ∈ adicCompletion w R' :=
    (completionSubring w R' hw').prod_mem fun i _ => mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  have hτ' : ∀ i, τ i ∈ adicCompletion w R' := fun i => hM (hτ i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → (∃ m : ℕ, μ' ^ m * y⁻¹ ∈ adicCompletion w R') → y⁻¹ ∈ L := fun y hy hy0 ⟨m, hm⟩ =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 hm
  have hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState
  have hPinv := (isPPowerInvariant_refinedCenterRing_of_refinesMonomially hHat hRefinementLocal w hc σ rc.Sp τ href hinv hτ).1
  have hUh : σ.U ∈ adicCompletion w R' := hM (mem_adicCompletion_of_mem w σ.centerSubring (MonomialCompletionOfClosure.U_mem_centerRing σ.toUniformizationState))
  have hPh : adicCompletion w (refinedCenterRing p σ.toUniformizationState rc.Sp) ⊆ adicCompletion w R' :=
    StepCompletionInclusions.adicCompletion_subset_of_subset w (refinedCenterRing_le_completionSubring σ.toUniformizationState rc.Sp hunit hSpS hUh)
  have hbdden : ∀ i, ∃ m : ℕ, μ' ^ m * (rc.Sp.boundary p w i)⁻¹ ∈ adicCompletion w R' := fun i =>
    exists_pow_prod_mul_inv_mem_adicCompletion hw' (fun i => boundary_mem_closure_centerLocalization w σ'.ch σ'.U i) (fun i => boundary_ne_zero σ'.ch i) (hbdM i)
  have hPL : ∀ f ∈ adicCompletion w (refinedCenterRing p σ.toUniformizationState rc.Sp), f ∈ L :=
    adicCompletion_subset_pPowerSpanLocalized hw' τ (rc.Sp.boundary p w) (fun i => boundary_ne_zero rc.Sp i) hbdden hPh hPinv
  have hSpL : ∀ f ∈ rc.Sp.ambientSubring, f ∈ L := fun f hf =>
    hPL f (mem_adicCompletion_of_mem w _ (ambientSubring_le_refinedCenterRing σ.toUniformizationState rc.Sp hf))
  have hbdL : ∀ i, rc.Sp.boundary p w i ∈ L := fun i =>
    hSpL _ (Subalgebra.mem_map.2 ⟨((rc.Sp.x i : rc.Sp.S) : σ.l), (rc.Sp.x i).2, rfl⟩)
  have hbdiL : ∀ i, (rc.Sp.boundary p w i)⁻¹ ∈ L := fun i =>
    hinvL _ (hbdL i) (boundary_ne_zero rc.Sp i) (hbdden i)
  have hUL : σ.U ∈ L := hPL _ (mem_adicCompletion_of_mem w _ (U_mem_closure_centerLocalization rc.Sp σ.U))
  have hUcL : σ.U - rc.c ∈ L := L.sub_mem hUL (hSpL _ hcSp)
  have hPzL : ∀ a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, (∏ i, rc.Sp.boundary p w i ^ a i) ∈ L := fun a =>
    L.prod_mem fun i _ => zpow_mem_of_mem_of_inv_mem L (hbdL i) (hbdiL i) (a i)
  have hP0 : (∏ i, rc.Sp.boundary p w i ^ ν i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (boundary_ne_zero rc.Sp i)
  have hPinvL : (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ ∈ L := by
    have e : (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ = ∏ i, rc.Sp.boundary p w i ^ (-ν i) := by
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun i _ => (zpow_neg _ _).symm
    rw [e]; exact hPzL _
  have hζL : rc.ζ ∈ L := by
    rw [hζ, div_eq_mul_inv]; exact L.mul_mem (L.pow_mem hUcL _) hPinvL
  have hζ0 : rc.ζ ≠ 0 := fun h0 => by rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  have hζR : rc.ζ ∈ R' := by
    cases hf : rc.fold
    · obtain ⟨-, hc2R, -, -, -, -, -, -, -, -, hU'⟩ := hF hf
      have e : rc.ζ = σ'.U + rc.c2 := by rw [hU']; ring
      rw [e]; exact R'.add_mem (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState) (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hc2R)
    · obtain ⟨S1p, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hζR, -, -, -, -⟩ := hT hf
      exact MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hζR
  have hζiL : rc.ζ⁻¹ ∈ L := hinvL _ hζL hζ0 ⟨0, by simpa using mem_adicCompletion_of_mem w R' (hunit ⟨_, hζR⟩ hζ1)⟩
  have he1 : 1 ≤ rc.e := by rw [hie]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hUc0 : σ.U - rc.c ≠ 0 := by
    intro h0
    apply hζ0
    rw [hζ, h0, zero_pow (by omega), zero_div]
  have hUciL : (σ.U - rc.c)⁻¹ ∈ L := by
    have e : (σ.U - rc.c)⁻¹ = (σ.U - rc.c) ^ (rc.e - 1) * rc.ζ⁻¹ * (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ := by
      obtain ⟨k, hk⟩ : ∃ k, rc.e = k + 1 := ⟨rc.e - 1, by omega⟩
      rw [hζ, inv_div, hk, Nat.add_sub_cancel, pow_succ]
      have hk0 : (σ.U - rc.c) ^ k ≠ 0 := pow_ne_zero _ hUc0
      field_simp
    rw [e]; exact L.mul_mem (L.mul_mem (L.pow_mem hUcL _) hζiL) hPinvL
  have hxnL : ∀ k, rc.xn k ∈ L := fun k => by
    obtain ⟨a, b, hab⟩ := hxn k
    rw [hab]; exact L.mul_mem (hPzL a) (zpow_mem_of_mem_of_inv_mem L hUcL hUciL b)
  have hyL : ∀ i, ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ L := fun i =>
    hSpL _ (Subalgebra.mem_map.2 ⟨((rc.Sp.y i : rc.Sp.S) : σ.l), (rc.Sp.y i).2, rfl⟩)
  have hκSL : ∀ x ∈ rc.κS, x ∈ L := fun x hx =>
    hPL x (JacobianPBasis.adicCompletion_mono (ambientSubring_le_refinedCenterRing σ.toUniformizationState rc.Sp) (hκS x hx))
  let LS : Subalgebra rc.κS Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {x y} hx hy => L.mul_mem hx hy
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hκSL (c : Ω) c.2 }
  have hadj : Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ≤ LS := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · exact hxnL k
    · exact hyL i
  have hS1L : (∀ f ∈ S1₀.ambientSubring, f ∈ adicCompletion w R') → ∀ f ∈ S1₀.ambientSubring, f ∈ L := by
    intro hS1h f hf
    obtain ⟨g, hg, h, hh, hw1, rfl⟩ := (hS1ring f).1 hf
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw1; exact zero_ne_one hw1
    have hhi : h⁻¹ ∈ S1₀.ambientSubring := (hS1ring _).2 ⟨1, Subalgebra.one_mem _, h, hh, hw1, (one_div h).symm⟩
    rw [div_eq_mul_inv]
    exact L.mul_mem (hadj hg) (hinvL _ (hadj hh) hh0 ⟨0, by simpa using hS1h _ hhi⟩)
  have hκ1L : ∀ x ∈ rc.κ1, x ∈ L := fun x hx => hκSL x (hκ1 hx)
  cases hf : rc.fold
  · obtain ⟨-, hc2R, -, hκ', -, hS1R, hDen, -, -, -, hU'⟩ := hF hf
    have hS1L' := hS1L fun f hf => mem_adicCompletion_of_mem w R' (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hS1R hf))
    have hXL : ∀ x ∈ ((S1₀.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω), x ∈ L := fun x hx =>
      hS1L' x (mem_ambientSubring_of_mem_map_base S1₀ hx)
    have hchL := chart_ambientSubring_subset σ'.toUniformizationState _ L
      (fun y hy hy0 ⟨m, hm⟩ => hinvL y hy hy0 ⟨m, mem_adicCompletion_of_mem w R' hm⟩) hDen hXL
    refine ⟨fun x hx => hκ1L x (hκ' ▸ hx), fun S1 hS1 x hx => ?_, ?_⟩
    · rw [show S1 = S1₀ from Option.some.inj (hS1.symm.trans hS1₀)] at hx
      simp only [denominatorGenerators, hf, Bool.false_eq_true, if_false] at hx
      exact hXL x hx
    · rw [hU']; exact L.sub_mem hζL (hchL _ hc2R)
  · obtain ⟨S1p, hS1p, hrefp, -, -, -, -, -, -, hw1S, hHas, -, -, -, hsigW, hsigHom, hsig1, -, -, -, hS1ph, hκ', -, hU0, hU1, hsigR, -, -,
      hmono, -, -⟩ := hT hf
    obtain ⟨hvff, hUL'⟩ := hFU Ω w hc σ σ' rc τ hrel0 hinv hτ hM hf
    have hUL : σ'.U ∈ L := hUL'
    have hS1pr : ∀ f ∈ S1₀.ambientSubring, f ∈ S1p.ambientSubring := StepCompletionInclusions.ambientSubring_subset_of_isDenRefinement hrefp.1
    have hS1L' := hS1L fun f hf => hS1ph (hS1pr f hf)
    have hs1den : ∀ i, ∃ m : ℕ, μ' ^ m * (S1p.boundary p w i)⁻¹ ∈ adicCompletion w R' := by
      intro i
      set t := S1p.boundary p w i with htdef
      have htS : t ∈ S1p.ambientSubring := Subalgebra.mem_map.mpr ⟨((S1p.x i : S1p.S) : rc.l1), (S1p.x i).2, rfl⟩
      have htH : t ∈ adicCompletion w S1p.ambientSubring := mem_adicCompletion_of_mem _ _ htS
      obtain ⟨gl, hgl, hgm⟩ := hmono i
      obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' (coe_mem_closure_centerLocalization σ'.ch σ'.U) hgm
      rw [hgl, ← htdef] at hm
      obtain ⟨H0, -, -, H3, H4, -, -⟩ := hHas
      by_cases hwc : t = rc.w1
      · cases hwl : rc.w1log
        · exfalso
          rcases H3 with ⟨h1, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
          · rw [hwl] at h1; exact Bool.false_ne_true h1
          · exact StepCompletionInclusions.boundary_ne_param S1p i j (hwc.trans hj)
          · exact StepCompletionInclusions.boundary_ne_residueCoord S1p i j (hwc.trans hj)
        · have hU := hU1 hwl
          rw [hwc] at hm
          have hs0 : rc.sig1 rc.w1 ≠ 0 := by
            intro h0
            have h2 := σ'.hU
            rw [hU, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
            exact lt_irrefl _ h2
          have ht : t = rc.sig1 rc.w1 * (1 + σ'.U) := by rw [hwc, hU]; field_simp; ring
          have hu : 1 + σ'.U ∈ R' := R'.add_mem R'.one_mem (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
          have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
          have hui : (1 + σ'.U)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState ⟨_, hu⟩ hu1
          refine ⟨m, mem_adicCompletion_of_mem w R' ?_⟩
          rw [ht, mul_inv, ← mul_assoc]; exact R'.mul_mem hm hui
      · have hser : ValuationHasSum w (fun j => rc.DD1 j t * rc.δ1 ^ j) t := by
          have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => rc.DD1 j t * rc.δ1 ^ j) (fun j hj => by
            show rc.DD1 j t * rc.δ1 ^ j = 0
            rw [H4 j hj t hwc (Or.inl ⟨i, rfl⟩), zero_mul])
          simpa [H0 t htH] using this
        have hst : rc.sig1 t = t := ValuationSummation.valuationHasSum_unique w (hsigW t htS) hser
        rw [hst] at hm
        exact ⟨m, mem_adicCompletion_of_mem w R' hm⟩
    have hS1pL := localization_mem_of_isDenRefinement S1₀ S1p hrefp.1 L (StepCompletionInclusions.completionSubring w R')
      (fun z hz => hS1L' _ (mem_ambientSubring_of_mem_map_base S1₀ (Subalgebra.mem_map.2 ⟨z, hz, rfl⟩)))
      (fun c => hκ1L _ c.2)
      (fun s => hS1ph (Subalgebra.mem_map.2 ⟨_, s.2, rfl⟩)) (fun y hy hy0 h => hinvL y hy hy0 h) hs1den
    have hw1L : rc.w1 ∈ L := by
      obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.mp hw1S
      rw [← hzw]; exact hS1pL ⟨z, hz⟩
    have hS1pL' : ∀ f ∈ S1p.ambientSubring, f ∈ L := fun f hf' => by
      obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.mp hf'
      rw [← hzw]; exact hS1pL ⟨z, hz⟩
    have hsig0 : rc.sig1 0 = 0 := by
      have h := (hsigHom 0 S1p.ambientSubring.zero_mem 0 S1p.ambientSubring.zero_mem).2
      rw [add_zero] at h; linear_combination -h
    have hsigneg : ∀ g ∈ S1p.ambientSubring, rc.sig1 (-g) = -rc.sig1 g := fun g hg => by
      have h := (hsigHom g hg (-g) (S1p.ambientSubring.neg_mem hg)).2
      rw [add_neg_cancel, hsig0] at h; linear_combination -h
    have hsigpow : ∀ g ∈ S1p.ambientSubring, ∀ n : ℕ, rc.sig1 (g ^ n) = rc.sig1 g ^ n := fun g hg n => by
      induction n with
      | zero => simpa using hsig1
      | succ n ih => rw [pow_succ, (hsigHom _ (S1p.ambientSubring.pow_mem hg n) g hg).1, ih, pow_succ]
    let T : Subring Ω :=
      { carrier := {g | g ∈ S1p.ambientSubring ∧ rc.sig1 g ∈ L}
        mul_mem' := fun {a b} ha hb => ⟨S1p.ambientSubring.mul_mem ha.1 hb.1, by
          rw [(hsigHom a ha.1 b hb.1).1]; exact L.mul_mem ha.2 hb.2⟩
        one_mem' := ⟨S1p.ambientSubring.one_mem, by rw [hsig1]; exact L.one_mem⟩
        add_mem' := fun {a b} ha hb => ⟨S1p.ambientSubring.add_mem ha.1 hb.1, by
          rw [(hsigHom a ha.1 b hb.1).2]; exact L.add_mem ha.2 hb.2⟩
        zero_mem' := ⟨S1p.ambientSubring.zero_mem, by rw [hsig0]; exact L.zero_mem⟩
        neg_mem' := fun {a} ha => ⟨S1p.ambientSubring.neg_mem ha.1, by rw [hsigneg a ha.1]; exact L.neg_mem ha.2⟩ }
    have hpowT : ∀ a ∈ S1p.ambientSubring, a ^ p ∈ T := fun a ha => by
      refine ⟨S1p.ambientSubring.pow_mem ha p, ?_⟩
      rw [hsigpow a ha p]
      have hy : rc.sig1 a ∈ adicCompletion w R' := mem_adicCompletion_of_mem w R' (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hsigR ⟨a, ha, rfl⟩))
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
      have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) hy
      simpa using this
    have hsw1 : rc.sig1 rc.w1 ∈ L := by
      have hu : 1 + σ'.U ∈ R' := R'.add_mem R'.one_mem (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
      have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
      have hu0 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hu1; exact zero_ne_one hu1
      have hui : (1 + σ'.U)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState ⟨_, hu⟩ hu1
      cases hwl : rc.w1log
      · have e : rc.sig1 rc.w1 = rc.w1 - σ'.U := by rw [hU0 hwl]; ring
        rw [e]; exact L.sub_mem hw1L hUL
      · have hU := hU1 hwl
        have hs0 : rc.sig1 rc.w1 ≠ 0 := by
          intro h0
          have h2 := σ'.hU
          rw [hU, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
          exact lt_irrefl _ h2
        have hw10 : rc.w1 ≠ 0 := by
          intro h0
          have h2 := σ'.hU
          rw [hU, h0, zero_div, zero_sub, Valuation.map_neg, map_one] at h2
          exact lt_irrefl _ h2
        have e : rc.sig1 rc.w1 = rc.w1 * (1 + σ'.U)⁻¹ := by
          rw [hU, add_sub_cancel, inv_div, mul_div_assoc', mul_div_cancel_left₀ _ hw10]
        rw [e]
        exact L.mul_mem hw1L (hinvL _ (L.add_mem L.one_mem hUL) hu0 ⟨0, by simpa using mem_adicCompletion_of_mem w R' hui⟩)
    have hcT : ∀ t ∈ S1p.ambientSubring, ((∃ i, t = S1p.boundary p w i) ∨ (∃ i, t = ((S1p.y i : S1p.S) : Ω)) ∨
        ∃ i, t = ((S1p.W i : S1p.S) : Ω)) → t ∈ T := by
      intro t htS hcoord
      refine ⟨htS, ?_⟩
      by_cases hwc : t = rc.w1
      · rw [hwc]; exact hsw1
      · obtain ⟨H0, -, -, -, H4, -, -⟩ := hHas
        have hser : ValuationHasSum w (fun j => rc.DD1 j t * rc.δ1 ^ j) t := by
          have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => rc.DD1 j t * rc.δ1 ^ j) (fun j hj => by
            show rc.DD1 j t * rc.δ1 ^ j = 0
            rw [H4 j hj t hwc hcoord, zero_mul])
          simpa [H0 t (mem_adicCompletion_of_mem _ _ htS)] using this
        rw [ValuationSummation.valuationHasSum_unique w (hsigW t htS) hser]
        exact hS1pL' t htS
    have hcoordT : ∀ j, S1p.absoluteCoords p w j ∈ T := by
      intro j
      induction j using Fin.addCases with
      | left j1 =>
        induction j1 using Fin.addCases with
        | left i =>
          simp only [CoordinateChart.absoluteCoords, Fin.append_left]
          exact hcT _ (Subalgebra.mem_map.mpr ⟨((S1p.x i : S1p.S) : rc.l1), (S1p.x i).2, rfl⟩) (Or.inl ⟨i, rfl⟩)
        | right i =>
          simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]
          exact hcT _ (Subalgebra.mem_map.mpr ⟨((S1p.y i : S1p.S) : rc.l1), (S1p.y i).2, rfl⟩)
            (Or.inr (Or.inl ⟨i, rfl⟩))
      | right i =>
        simp only [CoordinateChart.absoluteCoords, Fin.append_right]
        exact hcT _ (Subalgebra.mem_map.mpr ⟨((S1p.W i : S1p.S) : rc.l1), (S1p.W i).2, rfl⟩)
          (Or.inr (Or.inr ⟨i, rfl⟩))
    have hCPB := chartCoordsArePBasis (p := p) Ω w rc.κ1 rc.l1 hκFF hvff S1p
    have hsigL : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ L := fun g hg => by
      obtain ⟨a, ha, rfl⟩ := hCPB.1 g hg
      have : (∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (S1p.absoluteCoords p w) I * a I ^ p) ∈ T :=
        T.sum_mem fun I _ => T.mul_mem (T.prod_mem fun i _ => T.pow_mem (hcoordT i) _) (hpowT _ (ha I))
      exact this.2
    refine ⟨fun x hx => ?_, fun S1 hS1 x hx => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (hκ' x).1 hx
      exact hsigL g (hS1pr _ (StepCompletionInclusions.coe_mem_ambientSubring S1₀ ⟨g, hg⟩))
    · simp only [denominatorGenerators, hf, if_true, hS1p] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact hsigL z (mem_ambientSubring_of_mem_map_base S1p hz)
      · rw [Set.mem_singleton_iff.mp hx]; exact hζL
    · cases hwl : rc.w1log
      · rw [hU0 hwl]; exact L.sub_mem hw1L (hsigL _ hw1S)
      · have hU := hU1 hwl
        obtain ⟨i, hi⟩ : ∃ i, rc.w1 = S1p.boundary p w i := by
          rcases hHas.2.2.2.1 with ⟨-, hi⟩ | ⟨h1, -⟩
          · exact hi
          · rw [hwl] at h1; exact absurd h1 (by decide)
        obtain ⟨gl, hgl, hgm⟩ := hmono i
        obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' (coe_mem_closure_centerLocalization σ'.ch σ'.U) hgm
        rw [hgl, ← hi] at hm
        have hs0 : rc.sig1 rc.w1 ≠ 0 := by
          intro h0
          have h2 := σ'.hU
          rw [hU, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
          exact lt_irrefl _ h2
        have hsL : rc.sig1 rc.w1 ∈ L := hsigL _ hw1S
        rw [hU, div_eq_mul_inv]
        exact L.sub_mem (L.mul_mem hw1L (hinvL _ hsL hs0 ⟨m, mem_adicCompletion_of_mem w R' hm⟩)) L.one_mem

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
