import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FirstChartOfTower
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding ExistsPushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace ValuationChartTower
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding ExistsPushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower hiding exists_firstChart_chartTower
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_valuationChart_forall_exists_chartTower [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1)
    (hB : IsLargeExtension k Ω) (hTK : ExistsTowerOverField k Ω) (hHE : ExistsGradedTrivialExtension k Ω) (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) (hDV : DenseValueGroupOfPositiveCorank k Ω)
    (K : IntermediateField k Ω) (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hE : HasMonomialLocalUniformization (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hPC : HasPositiveCorank (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) (ha : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ}
    (FF : Fin n → ParameterFamily K a) (hG : ∀ t, (FF t).HasGroupLaw) {nA : ℕ} (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1)
    (hℓA : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) {e : ℕ} (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (hT : ThetaPushProperties k Ω p K a FF Θ Θi)
    (Fx : ∀ {e' : ℕ}, EntireLetter k (restrictValuation (normValuation Ω) K) Ω e' → EntireLetter k (restrictValuation (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : IsAffineModel (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) (ρ₀ : ℝ≥0) (hρ₀ : 1 < ρ₀) (D : Finset Ω)
    (hD : ∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) :
    ∃ (C₁ : ValuationChart (normValuation Ω) K) (ρA : ℝ≥0), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
      ∀ S₂ : Finset Ω, (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : K) : Ω)‖₊ = 1 ∧ (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : Ω))) ∧
        1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ HasGroupLawApproximation X ∧ Fx X.Θ X.Θi := by
  classical
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hO := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.localUniformizationOneRingDirected hw
  have hHenselizationIsImmediateField := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hw)
  have hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω) := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)
  have hP1 : ExistsProductChart k Ω := existsProductChart hw
  obtain ⟨C0, hC0⟩ := hF
  obtain ⟨D0, -⟩ := hP1 K C0 N a ha
  let G : ∀ t, GroupLawData (FF t) := fun t => (nonempty_groupLawData hB hHenselizationIsImmediateField (trdeg_finite_of_chart C0) (trdeg_finite_of_chart D0) ha (FF t) (hG t)).some
  let Sc : Finset Ω := (Finset.univ.biUnion fun t => Finset.univ.image fun i => (((G t).c i : K) : Ω)).filter
    (· ≠ 0)
  have hSc : ∀ ψ ∈ S₁ ∪ Sc, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₁ ψ h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨((G t).c i).2, h2⟩
  let θ₀ : ℝ≥0 := Finset.univ.sup fun t => Real.toNNReal (G t).θ
  have hθ₀ : θ₀ < 1 := (Finset.sup_lt_iff one_pos).2 fun t _ => Real.toNNReal_lt_one.2 (G t).θ_lt
  obtain ⟨C₁, X₀, hDen, hSees, hθ₀X, hX₀θ⟩ :=
    hTK p hp1 hB K hV hE ⟨C0, hC0⟩ hPC N a ha n FF nA ℓA hℓA e Θ Θi ⟨hT⟩ A hA (S₁ ∪ Sc) hSc θ₀ hθ₀
  have hdense := hDV hB K hV hE ⟨C0, hC0⟩ hPC
  obtain ⟨r, hrK, hr1, hr2⟩ := hdense θ₀ (min X₀.θ 1) (lt_min hθ₀X hθ₀) (min_le_right _ _)
  have hϖ0 : r ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hr1)
  have hϖ : ∀ t, max (G t).θ 0 ≤ ‖((⟨r, hrK⟩ : K) : Ω)‖ := fun t => by
    rw [← Real.coe_toNNReal']
    have h1 : Real.toNNReal (G t).θ ≤ θ₀ := Finset.le_sup (f := fun t => Real.toNNReal (G t).θ) (Finset.mem_univ t)
    exact_mod_cast (h1.trans hr1.le)
  have hϖX : ‖((⟨r, hrK⟩ : K) : Ω)‖₊ ≤ X₀.θ := hr2.le.trans (min_le_left _ _)
  have hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R := fun t i => by
    by_cases h0 : (((G t).c i : K) : Ω) = 0
    · rw [h0]; exact C₁.R.zero_mem
    · refine mem_ring_of_isAdaptedMonomial (hSees _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
        ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩, h0⟩))) ?_
      have := (G t).hc i
      exact_mod_cast this
  have hgr : ∀ l, IsGradedTrivialLetter k Ω (ℓA l) := fun l P s hP hs f hf => by
    obtain ⟨t, j, hlet⟩ := hℓA l
    exact hlet.2.1 P s (fun g => hP g) hs f hf
  have hAx := fun l => hHE hB K hV hE 1 (ℓA l) (hgr l) C₁
  choose ρl hρl Hl using hAx
  have hρm : Finset.univ.sup ρl < 1 := (Finset.sup_lt_iff one_pos).2 fun l _ => hρl l
  have hm : max (Finset.univ.sup ρl) (max ρ₀⁻¹ X₀.ρ⁻¹) < 1 :=
    max_lt hρm (max_lt (inv_lt_one_of_one_lt₀ hρ₀) (inv_lt_one_of_one_lt₀ X₀.ρ_gt))
  obtain ⟨rA, hrAK, hrA1, hrA2⟩ := hdense _ 1 hm le_rfl
  have hνA0 : rA ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hrA1)
  have hnA : ‖rA‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hνA0
  have hsup : Finset.univ.sup ρl < ‖rA‖₊ := lt_of_le_of_lt (le_max_left _ _) hrA1
  have hle₀ : ‖rA‖₊⁻¹ ≤ ρ₀ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans hρ₀) (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hrA1).le
  have hleX : ‖rA‖₊⁻¹ ≤ X₀.ρ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans X₀.ρ_gt) (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrA1).le
  have hEvA : ∀ l, EventuallyOnCharts (fun D : ValuationChart (normValuation Ω) K => D.IsAdaptedMonomial ((⟨rA, hrAK⟩ : K) : Ω) →
      ∃ (hν : (⟨rA, hrAK⟩ : K) ∈ chartSubring D) (T : _), HenselianLetterExtension (ℓA l) C₁ D ⟨⟨rA, hrAK⟩, hν⟩ T) := fun l => by
    obtain ⟨C0', -, h⟩ := Hl l ⟨rA, hrAK⟩
      (lt_of_le_of_lt (Finset.le_sup (f := ρl) (Finset.mem_univ l)) hsup) hrA2
    exact ⟨C0', h⟩
  have hone : ‖rA‖₊⁻¹ * ‖rA‖₊ = 1 := inv_mul_cancel₀ hnA
  refine ⟨C₁, ‖rA‖₊⁻¹, hDen, fun ψ hψ => hSees ψ (Finset.mem_union_left _ hψ),
    one_lt_inv_of_lt_one hnA hrA2, hle₀, fun S₂ hS₂ => ?_⟩
  have hS₂' : ∀ ψ ∈ S₂ ∪ D.image (fun d => d / rA), ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₂ ψ h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
      exact ⟨K.div_mem (hD d hd).1 hrAK, div_ne_zero (hD d hd).2.1 hνA0⟩
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartTower_of_pushTowerOverChart hB hHE hMemLocalHenselizationEventually hO hL hP1 hHenselizationIsImmediateField hV hE hdense ha hT G X₀ hX₀θ hcR
    ⟨r, hrK⟩ hϖ0 hϖ hϖX ‖rA‖₊⁻¹ ⟨rA, hrAK⟩ hνA0 hrA2 hleX hone.le hEvA Fx hfix _ hS₂'
  refine ⟨X, h1, h2, ?_, fun d hd => ?_, h4, fun ψ hψ => h5 ψ (Finset.mem_union_left _ hψ), h6, h7⟩
  · rw [h2, h3]
    exact hone
  · rw [h3]
    exact h5 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, rfl⟩))

end ValuationChartTower
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
