import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ScaledParameterEvalHom
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ConjugateOverGenericPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem liesOver_compAut_theta (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : E.IsPoint σ)
    (hσ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ)) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z (E.restrictPoint σ) P) (s : Fin X.e → Ω)
    (hs : ∀ i, σ (E.parameter i) = s i * P.2 0) (hsm : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z (E.restrictPoint (E.compAut g E.gS σ)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) := by
  have hgu : g Y.u = Y.u := by rw [hg.2.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_fieldRange_embedding Y)]; exact Y.pushedFamily_apply_pushedVar.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hg.2.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_adjoinParams_range_embedding Y i)]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedLetterFamily_aut_param Y i
  have hgv : ∀ i, g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
    intro i; rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hg.2.2.1 l
  have hL : P.1 ∈ X.Lev 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTower_level_subset_of_le X (by omega) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.pointUnderLiesInLevelSix_of_isGaussTuple hB Z hIsGaussTuple hGQ _ P.1 hσ' hP.1)
  have hσu : σ ⟨Y.u, E.adjoin_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0)⟩ = P.2 0 := hP.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_map_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.inv_mem_productChartRing_of_norm_eq_one Z.R₁) (E.restrictPoint σ) (fun f => (hσ'.1 f).1) hσ'.2 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isMonomial_variables Z 0)]
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hP0 : P.2 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hun; exact hu0 (norm_eq_zero.1 hun.symm)
  have ht : ∀ i, σ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E i) = ((σ : E.S →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E)) X.ν₂ * s i := by
    intro i
    have e : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E i * ⟨Y.u, E.adjoin_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0)⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E X.ν₂ * E.parameter i := by
      apply Subtype.ext
      show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u) * Y.u = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * Y.c i
      field_simp
    have e2 := congrArg σ e
    rw [map_mul, map_mul, hσu, hs i] at e2
    have e3 : σ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E i) * P.2 0 = (σ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E X.ν₂) * s i) * P.2 0 := by rw [e2]; ring
    exact mul_right_cancel₀ hP0 e3
  have hρ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hIsGaussTuple hGQ (E.restrictPoint σ)) = (σ : E.S →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E) :=
    RingHom.ext fun r => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.restrictToChartRing_extendedChartTwoPoint_restrictPoint hB hIsGaussTuple hGQ E σ r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
    let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = E.restrictPoint (E.compAut g E.gS σ) f₁
    rw [e₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.letterMove_eq_secondExtension_extendedChartTwoPoint hB Z hIsGaussTuple hGQ (E.restrictPoint σ) hσ' P.1 hP.1 s hsm b]
    let f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨f, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun b' f'' hf'' => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    have hgf : g (f₁ : Ω) = X.T₂ true ((E.S.val : E.S →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom E)) b := by
      rw [hQb, hgQ, hΘ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.subalgebra_val_comp_evalHom]
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    obtain ⟨hmem, hσF⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.point_apply_henselianFunction_of_localHenselization hB E.C E.S (by rw [E.hS, E.hC]) σ hσ
      ((X.h₂ true).hf b ⟨b.1, h12 b.2⟩ rfl) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.evalHom E) (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.subalgebra_val_comp_evalHom]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isAdmissiblePoint_evalPoint_chartTwoRingHom Z _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_secondScale_mul_shiftVar_div_le_one Y))
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    have e1 : (⟨g ((⟨(f₁ : Ω), E.adjoin_le f₁.2⟩ : E.S) : Ω), E.gS _ (E.adjoin_le f₁.2)⟩ : E.S) = ⟨_, hmem⟩ :=
      Subtype.ext hgf
    rw [e1, hσF, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.point_comp_evalHom, hρ]
    have eT : (fun i => σ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.scaledParameter E i)) = fun i => ((σ : E.S →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.baseHom E)) X.ν₂ * s i := funext ht
    rw [eT]
  · intro i f₀ f₁ hf₀ hf₁
    show X.mΘ true s P.1 f₀ = E.restrictPoint (E.compAut g E.gS σ) f₁
    rw [(X.map_apply_eq_of_eq_param P.1 hL i f₀ hf₀).1 true s hsm, hP.1.2 i f₀ f₁ hf₀ hf₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    congr 1
    apply Subtype.ext
    show (f₁ : Ω) = g (f₁ : Ω)
    rw [hf₁, hga]
  · intro i f hf
    show E.restrictPoint (E.compAut g E.gS σ) f = P.2 i
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply, ← hP.2 i f hf, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply]
    congr 1
    apply Subtype.ext
    show g (f : Ω) = f
    rw [hf, hgv]

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
