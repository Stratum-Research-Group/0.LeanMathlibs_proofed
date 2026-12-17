import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledExtensionThroughRatFunc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mapsCoeffsInto_scalesByUnit_of_mem_spec_normalization (hB : SpecLocalizationProperties vk) (hScaledMapsCoeffsInto : ScaledDeformationMapsCoeffsIntoNormalization vk) {σ : Type} [Finite σ] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K')
    (τ : PowerSeriesHom vk K σ) (τ' : PowerSeriesHom vk K' σ) (R : Subalgebra vk.integer K) (p h : K) (g : K') (E : Set K') (R' : Subalgebra vk.integer K')
    (hV : IsPurelyTranscendentalBy i v) (hRpt : IsPoint R) (hτ : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hp : p ∈ R) (hp0 : p ≠ 0) (hh : h ∈ R) (hh0 : h ≠ 0)
    (hk : MapsCoeffsInto (rescaleBy (fun _ => h) τ) (R : Set K)) (hs : ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) p)
    (hcoef : ∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f)))
    (hsc : ∀ b, ScalesByUnit ((⊥ : Subalgebra vk.integer K') : Set K') τ' (v b)) (hEf : E.Finite) (hvE : Set.range v ⊆ E)
    (hEform : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'sp : R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))))
    (hg : g ∈ R') : MapsCoeffsInto τ' (R' : Set K') ∧ ScalesByUnit (R' : Set K') τ' (i p * ∏ t, v t) := by
  have hpt := hB.pt hR'pt
  have hfg : ∃ A : Subalgebra vk.integer K', A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A R' := by
    obtain ⟨A, hA, hRA⟩ := hR'pt
    exact ⟨A, hA.1, hA.2.1, (hB.spec_iff.1 hRA).2⟩
  exact hScaledMapsCoeffsInto i v τ τ' R p h g E R' R' hV hRpt hτ hlev hp hp0 hh hh0 hk hs hcoef hsc hEf hvE hEform hR'pt hR'sp le_rfl
    hfg hpt.2.1 hg (fun f hf => hf)

theorem le_one_and_unit_eq_one_of_gaussNorm {σ : Type} {η' η₁' : SeminormPoint vk K'} {R' : Subalgebra vk.integer K'} {φ : K' → MvPowerSeries σ K'}
    (hga : ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (φ f)) (hk : MapsCoeffsInto φ (R' : Set K')) (hm : IsDeformationMap φ) (hcen : η'.HasCenter R') :
    (∀ f ∈ R', η₁'.v f ≤ 1) ∧ (∀ b, IsUnitIn R' b → η₁'.v b = 1) := by
  have hle : ∀ f ∈ R', ∀ d, η'.v (coeff d (φ f)) ≤ 1 := fun f hf d => (hcen.2 _ (hk f hf d)).1
  refine ⟨fun f hf => by rw [hga f hf]; exact gaussNorm_le_one η' (hle f hf), fun b hb => ?_⟩
  have h1 := apply_coeff_le_gaussNorm η' (hle b hb.1) 0
  rw [coeff_zero_eq_constantCoeff_apply, hm b, ExtensionFixing.toFun_eq_one_of_isUnitIn hcen hb] at h1
  have h2 := gaussNorm_le_one η' (hle b hb.1)
  rw [hga b hb.1]; linarith

theorem le_ring_of_mem_spec_normalization (hB : SpecLocalizationProperties vk) {η₁' : SeminormPoint vk K'} (C₁ : FramedSemistableRing η₁') {i : K →ₐ[k] K'} {R : Subalgebra vk.integer K} {E : Set K'}
    {R' : Subalgebra vk.integer K'} (hR'sp : R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))))
    (hiR : ∀ f ∈ R, i f ∈ C₁.R) (hE : ∀ e ∈ E, e ∈ C₁.R) (hunit : ∀ b, IsUnitIn R' b → η₁'.v b = 1) : R' ≤ C₁.R := by
  have hN : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E)) ≤ C₁.R := by
    refine normalization_le_of_isNormal hB (Algebra.adjoin_le ?_) (hB.pt C₁.pt).2.1
    rintro _ (⟨f, hf, rfl⟩ | he)
    · exact hiR f hf
    · exact hE _ he
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hR'sp).2.2 x hx
  have hbC := ExtensionFixing.isUnitIn_of_toFun_eq_one C₁.cen (hN hb) (hunit b hbu)
  rw [div_eq_mul_inv]; exact C₁.R.mul_mem (hN ha) hbC.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
