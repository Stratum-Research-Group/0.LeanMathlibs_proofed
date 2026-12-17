import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.RelativelyClose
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

theorem movesBoundaryByUnits_of_isCompatibleIsometry (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : E.MovesBoundaryByUnits g := by
  intro i
  have hx := Z.R₁.boundaryCoord_ne_zero i
  refine ⟨g (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have hmem : g (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by rw [E.hS]; exact h
    exact hmem
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem norm_symm_apply_of_isCompatibleIsometry (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]

theorem movesBoundaryByUnits_symm_of_isCompatibleIsometry (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : E.MovesBoundaryByUnits g.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_of_isCompatibleIsometry hg E i
  have hw1' : ‖g.symm w‖ = 1 := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_symm_apply_of_isCompatibleIsometry hg]; exact hw1
  have hw0 : g.symm w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1'
    exact zero_ne_one hw1'
  refine ⟨(g.symm w)⁻¹, E.inv _ (E.gS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g.symm (Z.R₁.x i) * g.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

theorem isPoint_compAut (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : E.IsPoint σ) : E.IsPoint (E.compAut h hh σ) := by
  refine ⟨fun f => ⟨(hσ.1 ⟨h f, hh _ f.2⟩).1, fun hf => (hσ.1 ⟨h f, hh _ f.2⟩).2 ?_⟩, fun i => Fin.elim0 i⟩
  show ‖h (f : Ω)‖ < 1
  rw [hiso]
  exact hf

theorem norm_apply_eq_one_of_norm_eq_one (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : E.IsPoint σ) (w : Ω) (hw : w ∈ E.S) (hw1 : ‖w‖ = 1) :
    ‖σ ⟨w, hw⟩‖ = 1 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1
    exact zero_ne_one hw1
  have hi := E.inv w hw hw1
  have hm : (⟨w, hw⟩ : E.S) * ⟨w⁻¹, hi⟩ = 1 := Subtype.ext (by simp [hw0])
  have e := congrArg (fun z => ‖σ z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at e
  have a1 := (hσ.1 ⟨w, hw⟩).1
  have a2 := (hσ.1 ⟨w⁻¹, hi⟩).1
  nlinarith [norm_nonneg (σ ⟨w, hw⟩), norm_nonneg (σ ⟨w⁻¹, hi⟩)]

theorem restrictPoint_compAut_boundaryCoord (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (i : Fin Z.R₁.r) (w : Ω) (hw : w ∈ E.S) (he : h (Z.R₁.x i) = Z.R₁.x i * w) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a)
    (hf : (f : Ω) = Z.R₁.x i) :
    E.restrictPoint (E.compAut h hh σ) f = E.restrictPoint σ ⟨Z.R₁.x i, hf ▸ f.2⟩ * σ ⟨w, hw⟩ := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul]
  rw [hf, he]

theorem isCentredPoint_restrictPoint_compAut (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (hr : E.MovesBoundaryByUnits h) (σ : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : E.IsPoint σ) (hσ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint (E.compAut h hh σ)) := by
  have hp := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isPoint_compAut E h hh hiso σ hσ
  refine ⟨fun f => hp.1 ⟨f, E.adjoin_le f.2⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.restrictPoint_compAut_boundaryCoord E h hh σ i w hw he f hf, norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1, mul_one]
  exact hσ'.2 i _ rfl

theorem inSameUnitBall_restrictPoint_compAut (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hr : E.MovesBoundaryByUnits h)
    (σ σ' : E.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : E.IsPoint σ) (hσ' : E.IsPoint σ') (hp : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ))
    (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x (E.restrictPoint σ) (E.restrictPoint σ')) (hc : ∀ f, ‖σ' f - σ f‖ < 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x (E.restrictPoint (E.compAut h hh σ)) (E.restrictPoint (E.compAut h hh σ')) := by
  refine ⟨fun f => hc ⟨h f, hh _ (E.adjoin_le f.2)⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.restrictPoint_compAut_boundaryCoord E h hh σ i w hw he f hf, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.restrictPoint_compAut_boundaryCoord E h hh σ' i w hw he f hf]
  have r1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (E.restrictPoint σ ⟨Z.R₁.x i, hf ▸ f.2⟩) (E.restrictPoint σ' ⟨Z.R₁.x i, hf ▸ f.2⟩) := hs.2 i _ rfl
  have r2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (σ ⟨w, hw⟩) (σ' ⟨w, hw⟩) := by
    unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1]
    exact hc _
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_mul r1 r2

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
