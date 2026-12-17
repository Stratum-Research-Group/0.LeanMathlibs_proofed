import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormCompatiblePointThetaChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionUnitBall
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

theorem comp_evalPoint {Ω : Type u} [NormedField Ω] {R : Type u} [CommRing R] {e : ℕ} (j : Ω →+* Ω) (π : R →+* Ω)
    (σ : Fin e → Ω) : j.comp (evalPoint π σ) = evalPoint (j.comp π) (fun i => j (σ i)) := by
  apply RingHom.ext
  intro q
  exact eval₂_comp_left j π σ q

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_thetaPushOnChart_of_isometry (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (bb : Bool) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (P P' : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖restrictedPoint Y f‖) (x x' : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hjP : ∀ r : K, j (P r) = P' r) (hxx : ∀ i, j (x i) = x' i) (hu : j Y.u = Y.u) (b : chartSubring X.C₁) :
    j (thetaPushOnChart X bb P Y.u x b) = thetaPushOnChart X bb P' Y.u x' b := by
  have hadm := isAdmissiblePoint_evalPoint_div_gaussVariable Y hF P hP x hx
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ bb).le.1.1
  have hhf := (X.h₂ bb).hf b ⟨(b : K), hC12 b.2⟩ rfl
  have := henselianFunction_comp_isometry hhf _ hadm (j : Ω →+* Ω) hj
  simp only [thetaPushOnChart]
  change (j : Ω →+* Ω) _ = _
  rw [← this, comp_evalPoint]
  have e1 : (j : Ω →+* Ω).comp (restrictPoint P (chartSubring X.C₂)) = restrictPoint P' (chartSubring X.C₂) := RingHom.ext fun r => hjP r
  have e2 : (fun i => (j : Ω →+* Ω) (restrictPoint P (chartSubring X.C₂) X.ν₂ * (x i / Y.u))) =
      fun i => restrictPoint P' (chartSubring X.C₂) X.ν₂ * (x' i / Y.u) := by
    funext i
    rw [map_mul, map_div₀]
    change j (P _) * (j (x i) / j Y.u) = _
    rw [hjP, hxx, hu]
    rfl
  rw [e1, e2]

theorem thetaPushOnChart_mem_henselization (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y)
    (bb : Bool) (P : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖restrictedPoint Y f‖) (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (M : IntermediateField k Ω) (hPM : ∀ r : K, P r ∈ M) (hxM : ∀ i, x i ∈ M) (huM : Y.u ∈ M) (b : chartSubring X.C₁) :
    thetaPushOnChart X bb P Y.u x b ∈ henselization (normValuation Ω) M := by
  have hadm := isAdmissiblePoint_evalPoint_div_gaussVariable Y hF P hP x hx
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ bb).le.1.1
  have hhf := (X.h₂ bb).hf b ⟨(b : K), hC12 b.2⟩ rfl
  refine apply_mem_henselization_of_isHenselianFunctionWithResidue hw hhf _ hadm M fun z => ?_
  show eval₂ (restrictPoint P (chartSubring X.C₂)) _ z ∈ M
  rw [eval₂_eq']
  refine M.sum_mem fun d _ => M.mul_mem (hPM _) (M.prod_mem fun i _ => pow_mem ?_ _)
  exact M.mul_mem (hPM _) (M.div_mem (hxM i) huM)

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def toFieldRange (P : K →ₐ[k] Ω) : K →ₐ[k] P.fieldRange :=
  (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P).symm)).comp
    (AlgEquiv.ofInjectiveField P : K →ₐ[k] P.range)

theorem coe_toFieldRange (P : K →ₐ[k] Ω) (f : K) : ((toFieldRange P f : P.fieldRange) : Ω) = P f := rfl

theorem algHom_ext_of_eq_on_chartSubring (C : ValuationChart (normValuation Ω) K) (φ ψ : K →ₐ[k] Ω) (h : ∀ b : chartSubring C, φ b = ψ b) : φ = ψ := by
  ext f
  obtain ⟨g, h', rfl⟩ := exists_eq_div_chartSubring C f
  rw [map_div₀, map_div₀, h, h]
end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
