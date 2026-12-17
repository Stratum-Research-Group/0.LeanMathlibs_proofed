import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.ShiftedParameters.ShiftedParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

theorem norm_apply_eq_one_of_mul_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1) (e einv : B)
    (h : (e : Ω) * einv = 1) : ‖π e‖ = 1 := by
  have h1 : e * einv = 1 := Subtype.ext (by simpa using h)
  have h2 : π e * π einv = 1 := by rw [← map_mul, h1, map_one]
  have h3 : ‖π e‖ * ‖π einv‖ = 1 := by rw [← norm_mul, h2, norm_one]
  have a1 := hπ e
  have a2 := hπ einv
  by_contra hne
  have hlt : ‖π e‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π e‖ * ‖π einv‖ < 1 := by
    calc ‖π e‖ * ‖π einv‖ ≤ ‖π e‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem extensionEmbedding_apply_of_eq_variables (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (Z.m + 1)) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) :
    Z.Qb f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
  refine Fin.cases (motive := fun i => (f : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i → Z.Qb f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) (fun h => ?_) (fun j h => ?_) i hf
  · have e : f = ⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.radiusVar_mem_adjoinParams_gaussVar Z⟩ := Subtype.ext (by simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using h)
    rw [e, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.extensionEmbedding_radiusVar]; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars]
  · have h' : (f : Ω) = Z.b j := by simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using h
    rw [Z.Qb_b j f h']; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars]

theorem exists_adjoin_hom_eq_letterMove_of_isAdmissiblePoint [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hGH : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsHomOfHenselianFunctions k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (j : Fin Z.m) (c : Fin X.e → Polynomial k)
    (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ)
    (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ϑ.fieldRange) (hpsi : ∃ hr : C'.r = Z.R₁.r, ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hϑS : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hvS : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S) (P₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val P₀) (hL2 : P₀.1 ∈ X.Lev 2)
    (Q'' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (π₁ π₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁') (ho₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) P₀)) (ho₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π₁' Q'')
    (hInSameUnitBall : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x π₁ π₁') (hc' : ∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i‖₊ ≤ X.ρ)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : IsIntegrallyClosed A) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A)
    (hvR : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Z.R₁.R) (hvA : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ A) (hRA : Z.R₁.R ≤ A)
    (ψ₀ ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hAdm₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ₀ : A →+* Ω)) (hAdm : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ : A →+* Ω))
    (hcl : ∀ f, ‖ψ f - ψ₀ f‖ < 1)
    (hψ₀R : ∀ (f : A) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁)
    (hψR : ∀ (f : A) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁)
    (hψ₀c : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i * ψ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, hvA 0⟩)
    (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R) (hHs1 : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Hs)
    (hHsv : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Hs) (hHsx : ∀ j, Z.R₁.x j ∈ Hs)
    (hrep : ∀ h ∈ Hs, ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g.symm h)
    (hw : ∀ j, ∃ (W : (A →+* Ω) → Ω) (w z₀ : Ω) (hz₀ : z₀ ∈ A), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧
      W (A.val : A →+* Ω) = w ∧ g.symm (Z.R₁.x j) = Z.R₁.x j * w ∧ ‖w - z₀‖ < 1 ∧ ‖w‖ = 1 ∧ z₀⁻¹ ∈ A)
    (hε : ∀ i, ∃ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (γ : k) (e : Ω) (m : Fin Z.R₁.r → ℤ) (W : (A →+* Ω) → Ω) (ε z₀ : Ω)
      (hz₀ : z₀ ∈ A), (f : Ω) = X.C₂.x i ∧ γ ≠ 0 ∧ e ∈ Z.R₁.R ∧ ‖e‖ = 1 ∧ Z.Qb f = algebraMap k Ω γ * e * ∏ j, Z.R₁.x j ^ m j ∧
      Z.Qb f ∈ Hs ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = ε ∧ g.symm (Z.Qb f) = Z.Qb f * ε ∧
      ‖ε - z₀‖ < 1 ∧ ‖ε‖ = 1 ∧ z₀⁻¹ ∈ A) :
    ∃ Γ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ t, ‖Γ t‖ ≤ 1) ∧
      (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs), ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) ∧
      (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a),
        (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → Γ ⟨_, hf⟩ = X.mΘ false (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) Q''.1 f₀) ∧
      (∀ j, ∃ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs),
        ϑ f = C'.x j ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i, ∃ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs),
        (f : Ω) = X.C₂.x i ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs), (f : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i →
        Γ ⟨_, hf⟩ = Q''.2 i) := by
  classical
  have hA₁C : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have : y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at this; exact this
  have hHs1' : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Hs := fun f hf => hHs1 f (hA₁C _ hf)
  obtain ⟨Γ, hΓ⟩ := hGH A hA1 hIC g.symm Hs hrep ψ hAdm
  obtain ⟨Γ₀, hΓ₀⟩ := hGH A hA1 hIC g.symm Hs hrep ψ₀ hAdm₀
  have gΓ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ Hs g.symm Γ := hΓ
  have gΓ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.IsHenselianCompatibleAt A ψ₀ Hs g.symm Γ₀ := hΓ₀
  have h0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.apply_eq_of_isHenselianCompatibleAt_of_isSpecialization hB Z hIsGaussTuple hGQ hg j c ϑ hTh S hϑS hvS P₀ hP₀ hL2 π₁ hπ₁ ho₁ hc' hA hvR hvA ψ₀ hψ₀R hψ₀c Hs hHsR
    hHs1' hHsv Γ₀ gΓ₀
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.apply_eq_letterMove_of_isHenselianCompatibleAt hB Z hIsGaussTuple hGQ hg hA hvR hvA π₁' hπ₁' Q''.1 ho₁'.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) hc' ψ hψR hψc Hs Γ gΓ
  have hcls := fun h => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_sub_lt_one_of_isHenselianCompatibleAt A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ h
  have hrel : ∀ (y : Ω) (hy : y ∈ Hs) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) W ⟨z₀, hz₀⟩ → W (A.val : A →+* Ω) = w → g.symm y = y * w → ‖w - z₀‖ < 1 → ‖w‖ = 1 →
      z₀⁻¹ ∈ A → (∀ (y₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (y₁ : Ω) = y → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖) →
      ‖Γ ⟨y, Algebra.subset_adjoin hy⟩ - Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ <
        ‖Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ := by
    intro y hy w W z₀ hz₀ hW hWv hgw hwz hw1 hzi hπ
    have hyR : y ∈ Z.R₁.R := hHsR hy
    have hyA : y ∈ A := hRA hyR
    have hrel' : ‖ψ ⟨y, hyA⟩ - ψ₀ ⟨y, hyA⟩‖ < ‖ψ₀ ⟨y, hyA⟩‖ := by
      rw [hψR ⟨y, hyA⟩ ⟨y, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a hyR⟩ rfl hyR,
        hψ₀R ⟨y, hyA⟩ ⟨y, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a hyR⟩ rfl hyR]
      exact hπ _ rfl
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_sub_lt_norm_of_isHenselianCompatibleAt A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ ⟨y, Algebra.subset_adjoin hy⟩ hyA w hgw W z₀ hz₀
      hW hWv hwz hw1 hzi hrel').2.2
  refine ⟨Γ, fun t => (hcls t).2.1, fun f hf => ?_, h1, fun j => ?_, fun i => ?_, fun i f hf hfv => ?_⟩
  · have := (hcls ⟨_, hf⟩).1
    rwa [h0 f hf] at this
  · obtain ⟨hr, hps⟩ := hpsi
    obtain ⟨f, hfq, hfϑ⟩ := hps j
    have hxs : Z.Qb f ∈ Hs := hfq ▸ hHsx _
    obtain ⟨W, w, z₀, hz₀, hW, hWv, hgw, hwz, hw1, hzi⟩ := hw (Fin.cast hr j)
    refine ⟨f, Algebra.subset_adjoin hxs, hfϑ, ?_⟩
    have := hrel (Z.Qb f) hxs w W z₀ hz₀ hW hWv (by rw [hfq]; exact hgw) hwz hw1 hzi
      (fun y₁ hy₁ => hInSameUnitBall.2 _ y₁ (hy₁.trans hfq))
    rwa [h0 f _] at this
  · obtain ⟨f, γ, e, m, W, ε, z₀, hz₀, hfx, hγ, heR, he1, hmon, hfHs, hW, hWv, hgε, hεz, hε1, hzi⟩ := hε i
    refine ⟨f, Algebra.subset_adjoin hfHs, hfx, ?_⟩
    have key : ∀ y₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a, (y₁ : Ω) = Z.Qb f → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖ := by
      intro y₁ hy₁
      have heRa : e ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a heR
      have hxRa : ∀ j, Z.R₁.x j ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun j => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a (Z.R₁.x_mem j).1
      have he0 : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he1; exact zero_ne_one he1
      have heinv : e⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a :=
        ⟨1, one_mem _, e, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ _) heR, NNReal.eq (by simpa using he1),
          (one_div e).symm⟩
      have hπe : ‖π₁ ⟨e, heRa⟩‖ = 1 :=
        Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_apply_eq_one_of_mul_eq_one π₁ (fun f => (hπ₁.1 f).1) ⟨e, heRa⟩ ⟨e⁻¹, heinv⟩ (mul_inv_cancel₀ he0)
      have hx0 : ∀ j, Z.R₁.x j ≠ 0 := fun j => Z.R₁.valIndep.1 j
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.norm_map_sub_lt_of_eq_const_mul_prod_zpow π₁' π₁ y₁ ⟨e, heRa⟩ (fun j => ⟨Z.R₁.x j, hxRa j⟩) (fun j => hx0 j) (fun j h0 => ?_)
        (fun j h0 => ?_) m γ hγ (by rw [hy₁, hmon]) (by rw [hπe]; exact hInSameUnitBall.1 _) (fun j => hInSameUnitBall.2 j _ rfl)
      · have := hπ₁'.2 j ⟨_, hxRa j⟩ rfl
        rw [h0, norm_zero] at this
        exact hx0 j (norm_eq_zero.mp this.symm)
      · have := hπ₁.2 j ⟨_, hxRa j⟩ rfl
        rw [h0, norm_zero] at this
        exact hx0 j (norm_eq_zero.mp this.symm)
    have := hrel (Z.Qb f) hfHs ε W z₀ hz₀ hW hWv hgε hεz hε1 hzi key
    rwa [h0 f _] at this
  · have hq : Z.Qb f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto.extensionEmbedding_apply_of_eq_variables Z i f hfv
    have hgs : g.symm (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
      rw [AlgEquiv.symm_apply_eq]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.apply_variables_of_isCompatibleIsometry Z hg i).symm
    have hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (fun π : A →+* Ω => π ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvA i⟩) := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩
    have e1 := (gΓ ⟨Z.Qb f, hf⟩).2 _ hF (by show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i = g.symm (Z.Qb f); rw [hq, hgs])
    rw [← e1]
    show ψ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvA i⟩ = Q''.2 i
    rw [hψR ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvA i⟩ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a (hvR i)⟩ rfl (hvR i)]
    exact ho₁'.2 i _ rfl

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto
