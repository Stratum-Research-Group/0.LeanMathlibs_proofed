import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitNormEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inv_mem_ring_of_norm_eq_one {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (f : Ω) (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, w1, rfl⟩ := hf'
  have wh : ‖h‖ = 1 := by
    change ‖h‖₊ = 1 at w1
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) w1
    simpa using this
  have wg : ‖g‖ = 1 := by rw [norm_div, wh, div_one] at h1; exact h1
  have w1' : normValuation Ω g = 1 := by
    change ‖g‖₊ = 1
    exact NNReal.eq (by simpa using wg)
  have : (g / h)⁻¹ ∈ localizationAtCenter (normValuation Ω) B := ⟨h, hh, g, hg, w1', by rw [inv_div]⟩
  rw [← hRB] at this
  exact this

theorem norm_map_eq_one_of_isCentredPoint {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hR : C.R ≤ B) {r : ℕ}
    {x : Fin r → Ω} (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsCentredPoint B x π) (f : B) (hf : (f : Ω) ∈ C.R) (h1 : ‖(f : Ω)‖ = 1) :
    ‖π f‖ = 1 := by
  have hi := inv_mem_ring_of_norm_eq_one C _ hf h1
  let fi : B := ⟨(f : Ω)⁻¹, hR hi⟩
  have f0 : (f : Ω) ≠ 0 := by
    intro e
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  have hm : f * fi = 1 := Subtype.ext (by simp [fi, f0])
  have e := congrArg π hm
  rw [map_mul, map_one] at e
  have a1 := (hπ.1 f).1
  have a2 := (hπ.1 fi).1
  have : ‖π f‖ * ‖π fi‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg (π f), norm_nonneg (π fi)]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem mem_ring_of_isGroundMaximalIdealMultiple {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (f : Ω) (h : C.IsGroundMaximalIdealMultiple f) : f ∈ C.R := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := h
  exact mul_mem (C.R.algebraMap_mem (⟨ϖ, (Valuation.mem_integer_iff _ _).2
    (by rw [Valuation.comap_apply]; exact hϖ.le)⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) hg

theorem variables_ne_zero (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : allVars Z i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allVars, Fin.cons_zero]
    exact distinguishedVar_ne_zero Y
  · simp only [allVars, Fin.cons_succ]
    intro h
    have h1 := Z.gauss.1 j
    rw [h, map_zero] at h1
    exact (ne_of_gt (Z.r_mem j).1) h1.symm

theorem isMonomial_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (allVars Z i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allVars, Fin.cons_zero]
    exact Z.mono.1
  · simp only [allVars, Fin.cons_succ]
    exact Z.mono.2 j

theorem varsCloseOnGenericBalls : VarsCloseOnGenericBalls (X := X) (Y := Y) := by
  intro Z D H₀ hc s Q _ hb
  obtain ⟨-, h2, -, -, -, -, -, h8, -, -, -, -, -, -, hIF, -, -, -, -⟩ := hc
  rw [h8, h2] at hb
  rcases hb with heq | ⟨π, π', hpt, ho, ho', hsb⟩
  · rw [← heq]
    intro i
    show ‖allVars Z i - allVars Z i‖ < ‖allVars Z i‖
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (variables_ne_zero Z i)
  · have hR : Z.R₁.R ≤ productChartRing Z.R₁ a := fun f hf => BallNormStability.le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) hf)
    intro i
    have hvR : allVars Z i ∈ Z.R₁.R := mem_ring_of_isGroundMaximalIdealMultiple Z.R₁ _ (hIF i)
    let f₀ : productChartRing Z.R₁ a := ⟨allVars Z i, hR hvR⟩
    have e1 : π f₀ = allVars Z i := ho.2 i f₀ rfl
    have e2 : π' f₀ = Q.2 i := ho'.2 i f₀ rfl
    rw [← e1, ← e2]
    refine norm_map_sub_lt_of_isMonomial Z.R₁ (productChartRing Z.R₁ a) hR π π' (fun f hf h1 => ?_) (fun i f hf => hsb.2 i f hf) f₀ (isMonomial_variables Z i)
    rw [norm_map_eq_one_of_isCentredPoint Z.R₁ _ hR π hpt f hf h1]
    exact hsb.1 f

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
