import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.BoundaryPSpanning
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InvariantTransfer
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem centerRing_subset_pPowerSpanLocalized_of_generators (σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (X : Set Ω)
    {N : ℕ} (τ : Fin N → Ω) [IsLocalRing σ'.centerSubring]
    (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1))
    (hτ' : ∀ i, τ i ∈ adicCompletion w σ'.centerSubring)
    (hκ : ∀ x ∈ σ'.κ, x ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ)
    (hDen : BaseLeMonomialFractionRing p w X σ'.ch)
    (hX : ∀ x ∈ X, x ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ)
    (hU : σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) :
    ∀ f ∈ σ'.centerSubring, f ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ := by
  set R' := σ'.centerSubring with hR'
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hCR : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ R' := coe_mem_closure_centerLocalization σ'.ch σ'.U
  have hμ'h : μ' ∈ adicCompletion w R' := (completionSubring w R' hw').prod_mem fun i _ => mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ R' → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 (m := 0) (by simpa using mem_adicCompletion_of_mem w R' h)
  obtain ⟨sF, b, hsA, hbA, ⟨bl, hbl, hbm⟩, hB⟩ := hDen
  have hAL : Subring.closure X ≤ L := Subring.closure_le.2 fun z hz => hX z hz
  have hbinv : b ≠ 0 → b⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR hbm
    rw [hbl] at hk
    exact inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' (hAL hbA) hb0 (mem_adicCompletion_of_mem w R' hk)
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
    have hhR : ((h : σ'.l) : Ω)⁻¹ ∈ R' := by
      have := hCR ⟨h⁻¹, hhS⟩
      rwa [show (((⟨h⁻¹, hhS⟩ : σ'.ch.S) : σ'.l) : Ω) = ((h : σ'.l) : Ω)⁻¹ from
        IntermediateField.coe_inv (S := σ'.l) h] at this
    have e : ((s : σ'.l) : Ω) = ((g : σ'.l) : Ω) * ((h : σ'.l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]; exact L.mul_mem (hBL g hg) (hinvL _ (hBL h hh) hh0 hhR)
  let LΩ : Subalgebra σ'.κ Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {x y} hx hy => L.mul_mem hx hy
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hκ (c : Ω) c.2 }
  have hSA : (σ'.ch.S.map σ'.l.val) ⊔ Algebra.adjoin σ'.κ {σ'.U} ≤ LΩ := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact hSL ⟨z, hz⟩
    · rintro _ rfl
      exact hU
  intro f hf
  refine (Subring.closure_le (t := L)).2 ?_ hf
  rintro _ ⟨g, hg, h, hh, hv, rfl⟩
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hhinv : h⁻¹ ∈ R' := Subring.subset_closure ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
  rw [div_eq_mul_inv]; exact L.mul_mem (hSA hg) (hinvL h (hSA hh) hh0 hhinv)

end JacobianPBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable (p : ℕ) [Fact p.Prime]

def denominatorGenerators {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} {σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (S1 : CoordinateChart p w rc.κ1 rc.l1) : Set Ω :=
  if rc.fold then (match rc.S1p with
      | some S1p => rc.sig1 '' ((S1p.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω)
      | none => ∅) ∪ {rc.ζ}
  else ((S1.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω)

def JacobianMembership : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (rc : StepRecord p w σ.toUniformizationState) {N : ℕ} (τ : Fin N → Ω),
      IsRamifiedStepFull p w σ σ' rc → IsPPowerInvariant (p := p) w σ.centerSubring (σ.ch.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring →
      (∀ x ∈ σ'.κ, x ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) ∧
      (∀ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 →
        ∀ x ∈ denominatorGenerators p rc S1, x ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) ∧
      σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ

variable {p}

theorem baseLeMonomialFractionRing_denominatorGenerators_of_isRamifiedStepFull {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState}
    (h : IsRamifiedStepFull p w σ σ' rc) : ∃ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 ∧
      BaseLeMonomialFractionRing p w (denominatorGenerators p rc S1) σ'.ch := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, hS1, -,
    -, -, hF, hT⟩ := h
  refine ⟨S1, hS1, ?_⟩
  unfold denominatorGenerators
  cases hf : rc.fold
  · simp only [Bool.false_eq_true, if_false]
    exact (hF hf).2.2.2.2.2.2.1
  · obtain ⟨S1p, hS1p, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDen, -, -, -⟩ := hT hf
    simp only [if_true, hS1p]
    exact hDen

theorem boundaryPSpanningStableUnderStepKind_isRamifiedStepFull_of_jacobianMembership (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) (hM1 : MonomialsTransferAlongStep.{u} p)
    (hJ : JacobianMembership.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ hrel hinv
  have hrel' : IsRamifiedStepFull p w σ σ' rc := hrel
  have hM : adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring :=
    (hM1 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc (Or.inr (Or.inr (Or.inl hrel')))).1
  have hτ' : ∀ i, τ i ∈ adicCompletion w σ'.centerSubring := fun i => hM (hinv.2 i)
  obtain ⟨G1, G2, G3⟩ := hJ Ω w hc σ σ' rc τ hrel' hinv.1 hinv.2 hM
  obtain ⟨S1, hS1, hDen⟩ := baseLeMonomialFractionRing_denominatorGenerators_of_isRamifiedStepFull hrel'
  obtain ⟨i1, i2, hdom, htop, m, t, ht, hsp, hind⟩ := hSI Ω w hc σ'
  have hsub := centerRing_subset_pPowerSpanLocalized_of_generators σ'.toUniformizationState (denominatorGenerators p rc S1) τ hdom hτ' G1 hDen (G2 S1 hS1) G3
  exact ⟨isPPowerInvariant_of_hasJacobianPBasis w hHat hc _ (σ'.ch.boundary p w) (fun i => boundary_mem_closure_centerLocalization w σ'.ch σ'.U i) τ
    (hasJacobianPBasis_of_hasJacobianPBasisCoordinates _ _ τ ⟨i1, i2, hdom, htop, hτ', m, t, ht, hsp, hind, fun i => hsub _ (ht i)⟩), hτ'⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
