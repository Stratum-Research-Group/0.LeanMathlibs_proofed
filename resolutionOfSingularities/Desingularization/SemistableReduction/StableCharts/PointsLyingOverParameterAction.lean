import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.PolynomialPointOverSecondChart
import Desingularization.SemistableReduction.StableCharts.ParametersInFieldRange
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem liesOver_compAut_actParameter (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : IsCompatibleAut Z g) (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ)
    (hσ' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ)) (P : Point Z) (hP : LiesOver Z (E.restrictBase σ) P) (s : Fin X.e → Ω)
    (hs : ∀ i, σ (E.param i) = s i * P.2 0) (hsm : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    LiesOver Z (E.restrictBase (E.compAut g E.gS σ)) (actParameter Z true s P) := by
  have hgu : g Y.u = Y.u := by rw [hg.2.1 _ (parameter_mem_adjoinTuple_fieldRange Y)]; exact Y.families_apply_generator_eq.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hg.2.1 _ (param_mem_adjoinTuple_fieldRange Y i)]; exact thetaPlus_apply_param Y i
  have hgv : ∀ i, g (parameterAndGaussVariables Z i) = parameterAndGaussVariables Z i := by
    intro i; rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hg.2.2.1 l
  have hL : P.1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by omega) (underPointInLevelSix_of_isGaussTuple hB Z hGaussTupleAdjoin hGQ _ P.1 hσ' hP.1)
  have hσu : σ ⟨Y.u, E.baseRing_le (variables_mem_productChartRing Z 0)⟩ = P.2 0 := hP.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl,
      norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) (E.restrictBase σ) (fun f => (hσ'.1 f).1) hσ'.2 _ (isMonomial_variables Z 0)]
    simp [variables_zero]
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_parameter Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hP0 : P.2 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hun; exact hu0 (norm_eq_zero.1 hun.symm)
  have ht : ∀ i, σ (scaledParam E i) = ((σ : E.S →+* Ω).comp (pointToHenselization E)) X.ν₂ * s i := by
    intro i
    have e : scaledParam E i * ⟨Y.u, E.baseRing_le (variables_mem_productChartRing Z 0)⟩ = pointToHenselization E X.ν₂ * E.param i := by
      apply Subtype.ext
      show secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
      field_simp
    have e2 := congrArg σ e
    rw [map_mul, map_mul, hσu, hs i] at e2
    have e3 : σ (scaledParam E i) * P.2 0 = (σ (pointToHenselization E X.ν₂) * s i) * P.2 0 := by rw [e2]; ring
    exact mul_right_cancel₀ hP0 e3
  have hρ : restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ (E.restrictBase σ)) = (σ : E.S →+* Ω).comp (pointToHenselization E) :=
    RingHom.ext fun r => restrictToChartRing_secondChartLocPoint_restrictBase hB hGaussTupleAdjoin hGQ E σ r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ hf
    let b : chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = E.restrictBase (E.compAut g E.gS σ) f₁
    rw [e₀, letterMove_eq_secondExtensionMap hB Z hGaussTupleAdjoin hGQ (E.restrictBase σ) hσ' P.1 hP.1 s hsm b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    have hgf : g (f₁ : Ω) = X.T₂ true ((E.S.val : E.S →+* Ω).comp (polynomialPoint E)) b := by
      rw [hQb, hgQ, hΘ, val_comp_polynomialPoint]
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    obtain ⟨hmem, hσF⟩ := exists_mem_localHenselization_apply_henselianFunction hB E.C E.S (by rw [E.hS, E.hC]) σ hσ
      ((X.h₂ true).hf b ⟨b.1, h12 b.2⟩ rfl) (polynomialPoint E) (by rw [val_comp_polynomialPoint]; exact isAdmissible_evalPoint_secondChartRingHom Z _ (norm_secondChartRingHom_secondNormalizer_mul_le_one Y))
    rw [StableHenselization.restrictBase_apply, StableHenselization.compAut_apply]
    have e1 : (⟨g ((⟨(f₁ : Ω), E.baseRing_le f₁.2⟩ : E.S) : Ω), E.gS _ (E.baseRing_le f₁.2)⟩ : E.S) = ⟨_, hmem⟩ :=
      Subtype.ext hgf
    rw [e1, hσF, comp_polynomialPoint_eq_evalPoint, hρ]
    have eT : (fun i => σ (scaledParam E i)) = fun i => ((σ : E.S →+* Ω).comp (pointToHenselization E)) X.ν₂ * s i := funext ht
    rw [eT]
  · intro i f₀ f₁ hf₀ hf₁
    show X.mΘ true s P.1 f₀ = E.restrictBase (E.compAut g E.gS σ) f₁
    rw [(X.moves_apply_coordinate_eq P.1 hL i f₀ hf₀).1 true s hsm, hP.1.2 i f₀ f₁ hf₀ hf₁, StableHenselization.restrictBase_apply, StableHenselization.restrictBase_apply,
      StableHenselization.compAut_apply]
    congr 1
    apply Subtype.ext
    show (f₁ : Ω) = g (f₁ : Ω)
    rw [hf₁, hga]
  · intro i f hf
    show E.restrictBase (E.compAut g E.gS σ) f = P.2 i
    rw [StableHenselization.restrictBase_apply, StableHenselization.compAut_apply, ← hP.2 i f hf, StableHenselization.restrictBase_apply]
    congr 1
    apply Subtype.ext
    show g (f : Ω) = f
    rw [hf, hgv]

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
