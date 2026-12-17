import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelPresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem keepsAtForm_points_of_presentationAt (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hTo : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hKo : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hok : IsAdmissibleLevel A L) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ L.formSpace A.variety) {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K}
    (h : IsPresentationAt A L S p) : PresentationPreserves L p (S : Set L.FormField) := by
  obtain ⟨R, hR, rfl⟩ := hS
  have hlev := (isPresentationOverForm_of_isPresentationAt hok h).1
  have hk : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (R : Set A.K) := by
    rcases h with rfl | ⟨m, hm, i, rfl, hle⟩
    · exact hTo.keeps_sp A.c.isTor A.F.inv R hR
    · have hAR : m.A i ≤ R := by
        rw [(hok.pres m hm i).1]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hle hx
      have hsp := hVo.chart_mem A.F.var (m.chart i).2.1 hR hAR
      exact hKo.kloc (m.p i).τ (m.p i).id0 (hKo.kalg (m.chart i).2.2.1).1 (hBo.spec_iff.1 hsp).2
  intro f hf d
  obtain ⟨c, hc⟩ := hlev f d
  exact ⟨c, by change L.incl c ∈ R; rw [hc]; exact hk _ hf d, hc⟩

structure FormValuationHypotheses {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K) : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties M.valuation
  normalized_blowup_charts : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts M.valuation M.FormField
  hCoeffSpan : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties M.valuation
  keep : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable M.valuation M.FormField

section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_of_isIntegral (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) [Finite σ] (τ : PowerSeriesHom vk K σ) {B N : Subalgebra vk.integer K} (hτ : IsDeformationMap τ) (hBf : IsFractionSubalgebra B)
    (hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) (hNn : IsNormal N)
    (h : ∀ f ∈ B, HasCoeffsIn (N : Set K) (τ f)) {x : K} (hx : IsIntegral B x) : HasCoeffsIn (N : Set K) (τ x) := by
  classical
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  choose a ha b hb hb0 hab using hBf
  set d := ∏ t ∈ T, b t with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ B := by
    intro t ht
    rw [hd, ← Finset.mul_prod_erase _ _ ht]
    have : b t * t = a t := by
      have e := hab t
      rw [eq_div_iff (hb0 t)] at e
      rw [mul_comm]; exact e
    rw [mul_comm (b t), mul_assoc, this]
    exact B.mul_mem (Subalgebra.prod_mem _ fun t _ => hb t) (ha t)
  have hdN : ∀ y ∈ Submodule.span B (T : Set K), d * y ∈ B := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact B.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact B.mul_mem r.2 hx
  have hD : τ d ≠ 0 := by
    intro h0; apply hd0; rw [← hτ d, h0, map_zero]
  refine hK.cic hN hNn hD fun n => ?_
  rw [← map_pow, ← map_mul]
  refine h _ (hdN _ ?_)
  have hxn : x ^ n ∈ Algebra.adjoin B {x} := Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) n
  rw [hT]
  exact (Subalgebra.mem_toSubmodule _).2 hxn

theorem mapsCoeffsInto_of_mem_spec_normalizedBlowupChart (hB : SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) [Finite σ] (τ : PowerSeriesHom vk K σ) {S S' : Subalgebra vk.integer K} {𝔟 : Set K} {j : K}
    (hτ : IsDeformationMap τ) (hS : ∀ f ∈ S, HasCoeffsIn (S' : Set K) (τ f)) (hSf : IsFractionSubalgebra S) (h𝔟 : MapsCoeffsInto τ 𝔟) (hj : j ∈ 𝔟) (hj0 : j ≠ 0) (hS' : IsPoint S')
    (hsp : S' ∈ spec (normalization (Algebra.adjoin vk.integer ((S : Set K) ∪ (fun f => f / j) '' 𝔟)))) : MapsCoeffsInto τ S' := by
  set B := Algebra.adjoin vk.integer ((S : Set K) ∪ (fun f => f / j) '' 𝔟) with hBdef
  obtain ⟨-, hloc⟩ := hB.spec_iff.1 hsp
  have hBN : B ≤ normalization B := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have hBS' : B ≤ S' := hBN.trans hloc.1
  have hSB : S ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have key : ∀ f ∈ 𝔟, ∀ d, coeff d (τ f) / j ∈ S' := fun f hf d => hBS' (Algebra.subset_adjoin (Or.inr ⟨_, h𝔟 f hf d, rfl⟩))
  set u : MvPowerSeries σ K := C j⁻¹ * τ j with hu
  have huc : HasCoeffsIn (S' : Set K) u := fun d => by
    rw [hu, coeff_C_mul, inv_mul_eq_div]; exact key j hj d
  have hu1 : constantCoeff u = 1 := by
    rw [hu, map_mul, constantCoeff_C, hτ j, inv_mul_cancel₀ hj0]
  have hU1 : IsUnitIn S' (constantCoeff u) := by
    rw [hu1]; exact ⟨S'.one_mem, one_ne_zero, by rw [inv_one]; exact S'.one_mem⟩
  obtain ⟨huinv, huu⟩ := hA.coefIn_inv huc hU1
  have hdiv : ∀ f ∈ 𝔟, HasCoeffsIn (S' : Set K) (τ (f / j)) := by
    intro f hf
    have hV : HasCoeffsIn (S' : Set K) (C j⁻¹ * τ f) := fun d => by
      rw [coeff_C_mul, inv_mul_eq_div]; exact key f hf d
    have h1 : τ (f / j) * u = C j⁻¹ * τ f := by
      have : τ f = τ (f / j) * τ j := by rw [← map_mul, div_mul_cancel₀ _ hj0]
      rw [this, hu]; ring
    have h2 : τ (f / j) = C j⁻¹ * τ f * u⁻¹ := by
      rw [← h1, mul_assoc, huu, mul_one]
    rw [h2]; exact hasCoeffsIn_mul hV huinv
  have hgen : ∀ f ∈ B, HasCoeffsIn (S' : Set K) (τ f) := by
    refine hK.kadjoin τ ?_
    rintro f (hf | ⟨t, ht, rfl⟩)
    · exact hS f hf
    · exact hdiv t ht
  have hBf : IsFractionSubalgebra B := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hSf x
    exact ⟨a, hSB ha, b, hSB hb, hb0, rfl⟩
  obtain ⟨A₀, hA₀, hA₀S⟩ := hS'
  have hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A S' := ⟨A₀, hA₀.1, hA₀.2.1, (hB.spec_iff.1 hA₀S).2⟩
  have hNn : IsNormal S' := (hB.pt ⟨A₀, hA₀, hA₀S⟩).2.1
  have hnorm : ∀ f ∈ normalization B, HasCoeffsIn (S' : Set K) (τ f) :=
    hK.kadjoin τ fun f hf => hasCoeffsIn_of_isIntegral hK τ hτ hBf hN hNn hgen hf
  exact mapsCoeffsInto_of_isLocalizationOf hA τ hτ hnorm hloc

end

section
variable (hO : GroundValuationHypotheses g) (hs : ExistsFormModelOfDefinedOverForm.{u}) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hL : FormValuationHypotheses L) (hok : IsAdmissibleLevel A L)
include hO hs hL hok

theorem isPoint_of_mem_levelModel {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hm : DefinesLevelModel A L 𝔰) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ levelModel A L 𝔰) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S := by
  obtain ⟨A₀, h1, h2, -⟩ := hL.var.pt (hL.normalized_blowup_charts.var hok.var hm.idl).1 hS
  exact ⟨A₀, h1, h2⟩

theorem presentationPreserves_of_mem_levelModel {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hm : DefinesLevelModel A L 𝔰) {S' : Subalgebra L.valuation.integer L.FormField} (hS' : S' ∈ levelModel A L 𝔰)
    {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K} (h : IsPresentationAt A L S' p) : PresentationPreserves L p (S' : Set L.FormField) := by
  have hpt := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isPoint_of_mem_levelModel hO hs hL hok hm hS'
  obtain ⟨S, hS, j, hj, hj0, A₁, rfl, hsp, hdom⟩ := hS'
  have hp := isPresentationOverForm_of_isPresentationAt hok h
  have hat : IsPresentationAt A L S p := isPresentationAt_of_dominates hs hL.base hL.var hok hS (hL.base.pt hpt).1 hdom h
  have hkS := (presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (keepsAtForm_points_of_presentationAt hO.base hO.var hO.tor hO.keep hok hS hat)
  have hk𝔰 := (presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (hm.sst S hS p hat)
  obtain ⟨A₀, h1, h2, -⟩ := hL.var.pt hok.var hS
  rw [presentationPreserves_iff_mapsCoeffsInto L p hp]
  exact mapsCoeffsInto_of_mem_spec_normalizedBlowupChart hL.base hL.hCoeffSpan hL.keep (levelMove L p hp) (levelPresentation L p hp).id0 (fun f hf d => hdom.1 (hkS f hf d))
    (hL.base.pt ⟨A₀, h1, h2⟩).2.2.1 hk𝔰 hj hj0 hpt hsp

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
