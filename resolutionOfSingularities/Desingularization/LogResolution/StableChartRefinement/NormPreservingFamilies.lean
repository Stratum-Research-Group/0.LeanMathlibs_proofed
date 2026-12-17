import Desingularization.LogResolution.StableChartRefinement.PushedChartConditions
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem normValuation_eq_nnnorm (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem exists_mul_eq_of_extendedPoint_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀)
    {f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧
      h ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧ ‖Z.Qb h‖ = 1 ∧ f * h = g := by
  have hf' : Z.Qb f ∈ (Z.R₁.R : Set Ω) := hf
  rw [hG] at hf'
  obtain ⟨g', hg', h', hh', h1, he⟩ := hf'
  have hmap : Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
      (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map Z.Qb := Algebra.adjoin_image _ _ _
  rw [hmap] at hg' hh'
  obtain ⟨g, hg, rfl⟩ := hg'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hn : ‖Z.Qb h‖ = 1 := by
    have : ‖Z.Qb h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  refine ⟨g, h, hg, hh, hn, ?_⟩
  apply Z.Qb.toRingHom.injective
  have h0 : Z.Qb h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  show Z.Qb (f * h) = Z.Qb g
  have e : Z.Qb (f * h) = Z.Qb f * Z.Qb h := map_mul _ _ _
  rw [e, he]
  exact div_mul_cancel₀ (Z.Qb g) h0

theorem apply_mem_centerRing_of_mul_eq {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') {f g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hg : g ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))
    (hh : h ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) (h1 : ‖ϑ h‖ = 1) (he : f * h = g) :
    ϑ f ∈ C'.R := by
  have hmap : Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
      (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map ϑ := Algebra.adjoin_image _ _ _
  show ϑ f ∈ (C'.R : Set Ω)
  rw [hR.1, hmap]
  have h0 : ϑ h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨ϑ g, ⟨g, hg, rfl⟩, ϑ h, ⟨h, hh, rfl⟩, ?_, ?_⟩
  · show ‖ϑ h‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact h1)
  · rw [← he, map_mul, mul_div_cancel_right₀ _ h0]

theorem exists_preservesNormsOn_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → ϑ f ∈ C'.R ∧ ‖ϑ f‖ = ‖Z.Qb f‖ := by
  classical
  obtain ⟨g, h, hg, hh, h1, he⟩ := exists_mul_eq_of_extendedPoint_mem_centerRing hG hf
  refine ⟨{g, h}, fun ϑ hK C' hR => ?_⟩
  have kg : ‖ϑ g‖ = ‖Z.Qb g‖ := hK g (by simp)
  have kh : ‖ϑ h‖ = ‖Z.Qb h‖ := hK h (by simp)
  rw [h1] at kh
  refine ⟨apply_mem_centerRing_of_mul_eq hR hg hh kh he, ?_⟩
  have e1 : ‖ϑ f‖ * ‖ϑ h‖ = ‖ϑ g‖ := by rw [← norm_mul, ← map_mul, he]
  have e2 : ‖Z.Qb f‖ * ‖Z.Qb h‖ = ‖Z.Qb g‖ := by rw [← norm_mul, ← map_mul, he]
  rw [kh, mul_one] at e1
  rw [h1, mul_one] at e2
  rw [e1, e2, kg]

theorem exists_preservesNormsOn_family_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.Qb (F i) ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → ∀ i, ϑ (F i) ∈ C'.R ∧ ‖ϑ (F i)‖ = ‖Z.Qb (F i)‖ := by
  classical
  choose H hH using fun i => exists_preservesNormsOn_mem_centerRing hG (F i) (hF i)
  refine ⟨Finset.univ.biUnion H, fun ϑ hK C' hR i => hH i ϑ (fun x hx => hK x ?_) C' hR⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
