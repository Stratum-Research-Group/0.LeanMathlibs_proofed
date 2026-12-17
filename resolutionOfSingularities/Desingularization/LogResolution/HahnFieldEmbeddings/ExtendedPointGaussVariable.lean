import Desingularization.LogResolution.HahnFieldEmbeddings.UnitMulLaurentMonomial
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨e, -, he1, a, rfl⟩ := hf
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.monomialCoords_ne_zero C l))

theorem le_adjoinTuple_gaussVars (Z : GaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left

theorem gaussVariable_mem_adjoinTuple : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem gaussVariable_mem_adjoinTuple_gaussVars (Z : GaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) gaussVariable_mem_adjoinTuple

theorem extendedPoint_gaussVariable (Z : GaussExtension Y) : Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, gaussVariable_mem_adjoinTuple⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem extendedPoint_coe_eq_embedding (Z : GaussExtension Y) (f : K) : Z.Qb ⟨(f : Ω), le_adjoinTuple_gaussVars Z f.2⟩ =
    Y.Q ⟨(f : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f.2⟩ := Z.Qb_Q _ _ rfl

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1]

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h
  have := Y.ru_pos
  have e := norm_gaussVariable Y
  rw [h, norm_zero] at e
  exact absurd e (by exact_mod_cast this.ne)

theorem exists_norm_secondScale_div_eq_norm_monomial [CompleteSpace Ω] (hM : Desingularization.LogResolution.LocalUniformizationCharts.ChartMonomialProperties k Ω (normValuation Ω)) (Z : GaussExtension Y) :
    ∃ γ' : Fin Z.R₁.r → ℤ, (∀ i, 0 ≤ γ' i) ∧ ‖((X.ν₂ : K) : Ω) / Y.u‖ = ‖∏ i, Z.R₁.x i ^ γ' i‖ := by
  set ν2 : Ω := ((X.ν₂ : K) : Ω) with hν2
  set ν3 : Ω := ((X.ν₃ : K) : Ω) with hν3
  have h23 : ν2 ∈ X.C₃.R := (X.h₃ true).le.1.1 X.ν₂.2
  have hm3 : X.C₃.IsMonomial ν3 := (X.h₃ true).mono
  have hm2 : X.C₃.IsMonomial ν2 := MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (X.h₂ true).mono
  have h30 : ν3 ≠ 0 := ne_zero_of_isMonomial X.C₃ hm3
  set n2 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨ν2, le_adjoinTuple_gaussVars Z (X.ν₂ : K).2⟩ with hn2
  set n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨ν3, le_adjoinTuple_gaussVars Z (X.ν₃ : K).2⟩ with hn3
  set uu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ with huu
  have hn30 : n3 ≠ 0 := fun h => h30 (congrArg Subtype.val h)
  have huu0 : uu ≠ 0 := fun h => gaussVariable_ne_zero Y (congrArg Subtype.val h)
  have hf1c : ((n2 / n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = ν2 / ν3 := by simp [hn2, hn3]
  have hA1 := Z.above (n2 / n3) (by rw [hf1c]; exact X.ratio.1)
  have hm1 : X.C₃.IsMonomial (((n2 / n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω)) := by
    rw [hf1c, div_eq_mul_inv]; exact MonomialElements.isMonomial_mul _ hm2 (MonomialElements.isMonomial_inv _ hm3)
  have hf2c : ((n3 / uu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = ν3 / Y.u := by simp [hn3, huu]
  have hA2 := Z.nu (n3 / uu) hf2c
  have hR2 : Z.Qb (n3 / uu) ∈ Z.R₁.R := by
    have hP : ∏ i, Z.R₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => MonomialElements.monomialCoords_ne_zero Z.R₁ i
    have e : Z.Qb (n3 / uu) = Z.Qb (n3 / uu) / (∏ i, Z.R₁.x i) * ∏ i, Z.R₁.x i := by
      rw [div_mul_cancel₀ _ hP]
    rw [e]; exact mul_mem hA2 (prod_mem fun i _ => (Z.R₁.x_mem i).1)
  have hA3 := Z.above n3 X.ν₃.2
  have hM2 : Z.R₁.IsMonomial (Z.Qb (n3 / uu)) := by
    rw [map_div₀, huu, extendedPoint_gaussVariable, div_eq_mul_inv]
    exact MonomialElements.isMonomial_mul _ (hA3.2.2 hm3) (MonomialElements.isMonomial_inv _ Z.mono.1)
  have hsplit : n2 / uu = (n2 / n3) * (n3 / uu) := by field_simp
  have hR : Z.Qb (n2 / uu) ∈ Z.R₁.R := by rw [hsplit, map_mul]; exact mul_mem hA1.1 hR2
  have hMo : Z.R₁.IsMonomial (Z.Qb (n2 / uu)) := by
    rw [hsplit, map_mul]; exact MonomialElements.isMonomial_mul _ (hA1.2.2 hm1) hM2
  obtain ⟨ε, hε, hε1, γ', hγ'⟩ := hMo
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε1
  have hpos : ∀ i, 0 ≤ γ' i := by
    refine (hM _ Z.R₁).1 γ' ?_
    have e : ∏ i, Z.R₁.x i ^ γ' i = Z.Qb (n2 / uu) * ε⁻¹ := by rw [hγ']; field_simp
    rw [e]; exact mul_mem hR (MonomialElements.inv_mem_centerRing_of_nnnorm_eq_one _ hε hε1)
  refine ⟨γ', hpos, ?_⟩
  have hq2 : ‖Z.Qb n2‖ = ‖ν2‖ := by
    rw [hn2, extendedPoint_coe_eq_embedding Z (X.ν₂ : K)]
    exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨(X.ν₂ : K), h23⟩ hm2 _ rfl
  have hε1' : ‖ε‖ = 1 := by have h : ‖ε‖₊ = 1 := hε1; rw [← coe_nnnorm, h]; rfl
  have e1 : ‖Z.Qb (n2 / uu)‖ = ‖ν2 / Y.u‖ := by
    rw [map_div₀, norm_div, norm_div, hq2, huu, extendedPoint_gaussVariable]
  rw [← e1, hγ', norm_mul, hε1', one_mul]

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
