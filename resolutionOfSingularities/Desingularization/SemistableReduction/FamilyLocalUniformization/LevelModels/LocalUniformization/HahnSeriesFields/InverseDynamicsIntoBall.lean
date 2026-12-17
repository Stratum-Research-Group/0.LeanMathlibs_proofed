import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.PointRestriction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints in
theorem inverseDynamicsMapsIntoBall_of_memHenselization (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.InverseDynamicsMapsIntoBall (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨HA, hA⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.henselianCommutesWithPoint_of_memHenselization hL Z j hj D H₀ hc
  obtain ⟨-, hΘ, hΘi, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, hGa, -, -⟩ := hc
  have := hcs; have := hΩ; have := hk
  refine ⟨HA, fun c ϑ C' S hG hn hϑS π hπ P hPsi _ => ?_⟩
  have hA' := hA c ϑ C' S hG hn hϑS
  obtain ⟨hTh, -, -, hC2, hvl, hx2, hvm, hS⟩ := hG
  obtain ⟨Q₁, hQpt, hQ1, hQa'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.exists_isRestrictionOfPoint_of_isSpecialization hL hB Z j hj c ϑ hTh C' S hS hC2 hx2 hGa π hπ P.1 hPsi.2.1
  have hQa : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → ‖Q₁ f - a i‖ < 1 := fun i f hf => by
    rw [hQa' i f hf]; exact hPsi.2.1 i f hf
  have hΘQ := hA' (Q₁, P.2) π hπ hQ1 hQa hPsi.2.2 hQpt
  rw [hΘ] at hΘQ
  have hq : ∀ i, ‖P.2 i‖ = ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i‖ := fun i => by
    have hvS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.mem_of_mem_localHenselization C' S hS (hvl i)
    rw [hPsi.2.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvS⟩ rfl]
    obtain ⟨γ, hγ, e, he, he1⟩ := hvm i
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.norm_point_eq_of_isInUnitBall C' S hS π hπ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvS⟩ hγ e he he1]
  have hsρ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.nnnorm_specializedParam_le_radius Z hj c hTh.1 P (hq 0) (hq j.succ)
  have hlc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Q₁, P.2) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c P := rfl
  rw [hlc] at hΘQ
  set s := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c P with hs
  have hlev : ∀ l ≤ 6, Q₁ ∈ X.Lev l := by
    obtain ⟨h, π₂, hπ₂, hcomp⟩ := hQpt
    have h6 : Q₁ ∈ X.Lev 6 := by rw [← hcomp]; exact X.lev_top h π₂ hπ₂
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self => exact h6
    | of_succ m _ ih => exact X.lev_anti m ih
  have hP1 : X.mΘ true s Q₁ = P.1 := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_) (fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.apply_ne_zero_of_norm_eq_one X.C₁ P.1 f hf)
    · have hfF : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf)
      let fF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨f, hfF⟩
      have hz := hϑS fF hf
      exact (hΘQ.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).trans (hPsi.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).symm
    · rw [(X.map_apply_eq_of_eq_param Q₁ (hlev 1 (by norm_num)) i f hf).1 true s hsρ]
      exact hQa' i f hf
  rw [hΘi]
  have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z false s P = (Q₁, P.2) := by
    refine Prod.ext ?_ rfl
    show X.mΘ false s P.1 = Q₁
    rw [← hP1]
    exact (X.m_inv Q₁ (hlev 2 (by norm_num)) true).1 s hsρ
  rw [e]
  exact ⟨π, hπ, hQ1, hQa, hPsi.2.2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
