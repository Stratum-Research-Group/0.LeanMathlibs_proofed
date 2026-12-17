import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

def AffineRingDescendsToIntermediateField (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra (groundValuationRing k w) Ω), IsAffineModel w K A →
    ∃ A' : Subalgebra (groundValuationRing k w) K, A'.FG ∧ (∀ g ∈ A', restrictValuation w K g ≤ 1) ∧ IsFractionRing A' K ∧
      ∀ g : Ω, g ∈ A ↔ ∃ f ∈ A', (f : Ω) = g

def ChartLiftsToAmbient (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.SemistableReduction.TerminalPresentations.IsRankOneValuedFunctionField k (restrictValuation w K) → ∀ r s c : ℕ,
    IsRationalRank (w.comap (algebraMap k Ω)) (restrictValuation w K) r → IsResidueFieldTrdeg (w.comap (algebraMap k Ω)) (restrictValuation w K) s →
    HasTranscendenceBasisOfCard k K (r + s + c) →
    ∀ (π : groundValuationRing k w) (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K) (W : Fin s → K),
      IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W →
      ∃ C : ValuationChart w K, (∀ f : K, f ∈ R ↔ (f : Ω) ∈ C.R) ∧ (∀ ψ : K, Desingularization.SemistableReduction.PositiveCharUniformization.IsMonomial R x ψ → C.IsMonomial (ψ : Ω)) ∧
        ∀ ψ : K, IsPseudouniformizerMultiple R ψ → C.IsGroundMaximalIdealMultiple (ψ : Ω)

theorem hasMonomialLocalUniformization_of_monomialDenominators {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hAff : AffineRingDescendsToIntermediateField k Ω w) (hCh : ChartLiftsToAmbient k Ω w) (K : IntermediateField k Ω) (hv : Desingularization.SemistableReduction.TerminalPresentations.IsRankOneValuedFunctionField k (restrictValuation w K))
    (hE : HasLocalUniformizationMonomialDenominators (w.comap (algebraMap k Ω)) (restrictValuation w K)) : HasMonomialLocalUniformization w K := by
  classical
  obtain ⟨r, s, c, h1, h2, h3, hE⟩ := hE
  intro A hA Ψ hΨ
  obtain ⟨A', a1, a2, a3, hmem⟩ := hAff K A hA
  have hK : ∀ ψ ∈ Ψ, ∃ f : K, (f : Ω) = ψ := fun ψ h => ⟨⟨ψ, (hΨ ψ h).1⟩, rfl⟩
  choose! g hg using hK
  obtain ⟨π, R, x, y, W, hC, hD, hS⟩ := hE A' a1 a2 a3 (Ψ.image g) (by
    intro h0
    obtain ⟨ψ, hψ, h⟩ := Finset.mem_image.1 h0
    exact (hΨ ψ hψ).2 (by rw [← hg ψ hψ, h]; rfl))
  obtain ⟨C, hR, hM, hF⟩ := hCh K hv r s c h1 h2 h3 π R x y W hC
  refine ⟨C, ⟨fun f hf => ?_, fun f hf => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨f', hf', rfl⟩ := (hmem f).1 hf
    exact (hR f').1 (hD.1 hf')
  · have hfK : f ∈ K := by
      obtain ⟨B, hB, hRB⟩ := C.aff
      have hf2 : f ∈ localizationAtCenter w B := by rw [← hRB]; exact hf
      obtain ⟨g1, hg1, h1', hh1, -, hfe⟩ := hf2
      exact (hB.2.2 f).2 ⟨g1, hg1, h1', hh1, hfe⟩
    obtain ⟨a, ha, b, hb, hbM, hab⟩ := hD.2 ⟨f, hfK⟩ ((hR ⟨f, hfK⟩).2 hf)
    refine ⟨(b : Ω), (hmem _).2 ⟨b, hb, rfl⟩, hM b hbM, (hmem _).2 ⟨a, ha, ?_⟩⟩
    have hb0 : (b : K) ≠ 0 := by
      obtain ⟨γ, e, u, hγ, hu, -, -, he⟩ := hbM
      rw [he]
      refine mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hγ) ?_) hu
      exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.2.2.2.2.2.2.2.1 i)
    have : (f : Ω) = ((a / b : K) : Ω) := congrArg Subtype.val (show (⟨f, hfK⟩ : K) = a / b from hab)
    have hb0' : (b : Ω) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
    rw [this]
    push_cast
    rw [div_mul_cancel₀ _ hb0']
  · have hgψ := hg ψ hψ
    obtain ⟨m1, m2, m3⟩ := hS (g ψ) (Finset.mem_image.2 ⟨ψ, hψ, rfl⟩)
    refine ⟨by rw [← hgψ]; exact hM _ m1, fun h => ?_, fun h => ?_⟩
    · rw [← hgψ] at h ⊢; exact (hR _).1 (m2 h)
    · rw [← hgψ] at h ⊢; exact hF _ (m3 h)

def EmbeddedLocalUniformizationOfResolution : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → ∀ p : ℕ, p.Prime → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.ForallAmbientField.{u} p (fun k Ω _ _ _ w => Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields k Ω w)

theorem embeddedLocalUniformizationOfResolution_of_chartLiftsToAmbient (hAff : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0), AffineRingDescendsToIntermediateField k Ω w)
    (hCh : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0), ChartLiftsToAmbient k Ω w) :
    EmbeddedLocalUniformizationOfResolution.{u} := by
  intro hR p hp k Ω _ _ _ w hc _ _ K hK
  have : Fact p.Prime := ⟨hp⟩
  have := hc
  have : CharP k p := RingHom.charP (algebraMap k Ω) (algebraMap k Ω).injective p
  have hG : IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := hK.2.1
  refine hasMonomialLocalUniformization_of_monomialDenominators (hAff k Ω w) (hCh k Ω w) K hK (hR p k (w.comap (algebraMap k Ω)) hG K (restrictValuation w K) ⟨hK.1, fun a => rfl⟩)

def ChartCenterGeneratedByCoordinates (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (π : groundValuationRing k w) (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K)
    (W : Fin s → K), IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W →
    ∀ g ∈ R, restrictValuation w K g < 1 → ∃ (ϖ : k) (a₀ a' : K) (a : Fin r → K) (b : Fin c → K),
      w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ R ∧ a' ∈ R ∧ (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
      g = algebraMap k K ϖ * a₀ + a' * x 0 + ∑ i, a i * x i.succ + ∑ j, b j * y j

def ChartResidueSeparable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (π : groundValuationRing k w) (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K)
    (W : Fin s → K), IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W →
    ∀ g ∈ R, ∃ G : (MvPolynomial (Fin s) (groundValuationRing k w))[X],
      restrictValuation w K ((G.map (MvPolynomial.aeval W).toRingHom).eval g) < 1 ∧
      restrictValuation w K ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval g) = 1

def ChartRingIsLocalizationOfFG (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (π : groundValuationRing k w) (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K)
    (W : Fin s → K), IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W →
    ∃ B : Subalgebra (groundValuationRing k w) K, B.FG ∧ (∀ b ∈ B, restrictValuation w K b ≤ 1) ∧ (∀ f : K, ∃ g ∈ B, ∃ h ∈ B, f = g / h) ∧
      ∀ f : K, f ∈ R ↔ ∃ g ∈ B, ∃ h ∈ B, restrictValuation w K h = 1 ∧ f = g / h

def ChartDimensionsEqInvariants (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (r s c : ℕ), IsRationalRank (w.comap (algebraMap k Ω)) (restrictValuation w K) r →
    IsResidueFieldTrdeg (w.comap (algebraMap k Ω)) (restrictValuation w K) s → HasTranscendenceBasisOfCard k K (r + s + c) →
    r = rationalRank k (restrictValuation w K) ∧ s = residueTrdeg k (restrictValuation w K) ∧ ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

end Desingularization.SemistableReduction.LevelSubrings
