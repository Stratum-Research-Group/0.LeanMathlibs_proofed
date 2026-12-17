import Desingularization.SemistableReduction.StableCharts.UltrametricNormsNearOne
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inv_mem_localRing_of_norm_eq_one {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (f : Ω) (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, w1, rfl⟩ := hf'
  have wh : ‖h‖ = 1 := by
    change ‖h‖₊ = 1 at w1
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) w1
    simpa using this
  have wg : ‖g‖ = 1 := by rw [norm_div, wh, div_one] at h1; exact h1
  have w1' : normValuation Ω g = 1 := by change ‖g‖₊ = 1; exact NNReal.eq (by simpa using wg)
  have : (g / h)⁻¹ ∈ localizationSetAtCenter (normValuation Ω) B := ⟨h, hh, g, hg, w1', by rw [inv_div]⟩
  rw [← hRB] at this
  exact this

theorem norm_apply_eq_one_of_isCentredPoint {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (B : Subalgebra k Ω) (hR : C.R ≤ B) {r : ℕ}
    {x : Fin r → Ω} (π : B →ₐ[k] Ω) (hπ : IsCentredPoint B x π) (f : B) (hf : (f : Ω) ∈ C.R) (h1 : ‖(f : Ω)‖ = 1) :
    ‖π f‖ = 1 := by
  have hi := inv_mem_localRing_of_norm_eq_one C _ hf h1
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

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem mem_localRing_of_isMultipleOfFullMonomial {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (f : Ω) (h : C.IsMultipleOfFullMonomial f) : f ∈ C.R := by
  have hx0 : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => C.valIndep.1 i
  have : f = (f / ∏ i, C.x i) * ∏ i, C.x i := by rw [div_mul_cancel₀ _ hx0]
  rw [this]
  exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem variables_ne_zero (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [parameterAndGaussVariables, Fin.cons_zero]
    exact parameter_ne_zero Y
  · simp only [parameterAndGaussVariables, Fin.cons_succ]
    intro h
    have h1 := Z.gauss.1 j
    rw [h, map_zero] at h1
    exact (ne_of_gt (Z.r_mem j).1) h1.symm

theorem isMonomial_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (parameterAndGaussVariables Z i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [parameterAndGaussVariables, Fin.cons_zero]
    exact Z.mono.1
  · simp only [parameterAndGaussVariables, Fin.cons_succ]
    exact Z.mono.2 j

theorem varsCloseOnGenericBall : VarsCloseOnGenericBall (X := X) (Y := Y) := by
  intro Z D H₀ hc s Q _ hb
  obtain ⟨-, h2, -, -, -, -, -, h8, -, -, -, -, -, -, hIF, -, -, -, -⟩ := hc
  rw [h8, h2] at hb
  rcases hb with heq | ⟨π, π', hpt, ho, ho', hsb⟩
  · rw [← heq]
    intro i
    show ‖parameterAndGaussVariables Z i - parameterAndGaussVariables Z i‖ < ‖parameterAndGaussVariables Z i‖
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (variables_ne_zero Z i)
  · have hR : Z.R₁.R ≤ productChartRing Z.R₁ a := fun f hf => StableToricRefinement.le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) hf)
    intro i
    have hvR : parameterAndGaussVariables Z i ∈ Z.R₁.R := mem_localRing_of_isMultipleOfFullMonomial Z.R₁ _ (hIF i)
    let f₀ : productChartRing Z.R₁ a := ⟨parameterAndGaussVariables Z i, hR hvR⟩
    have e1 : π f₀ = parameterAndGaussVariables Z i := ho.2 i f₀ rfl
    have e2 : π' f₀ = Q.2 i := ho'.2 i f₀ rfl
    rw [← e1, ← e2]
    refine norm_sub_lt_norm_of_isMonomial Z.R₁ (productChartRing Z.R₁ a) hR π π' (fun f hf h1 => ?_) (fun i f hf => hsb.2 i f hf) f₀ (isMonomial_variables Z i)
    rw [norm_apply_eq_one_of_isCentredPoint Z.R₁ _ hR π hpt f hf h1]
    exact hsb.1 f

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
