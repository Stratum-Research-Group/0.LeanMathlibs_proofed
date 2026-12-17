import Desingularization.SemistableReduction.StableCharts.ChartPushDownHypotheses
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem exists_mul_eq_mem_adjoin_of_mem_localRing {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀)
    {f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ∧
      h ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ∧ ‖Z.Qb h‖ = 1 ∧ f * h = g := by
  have hf' : Z.Qb f ∈ (Z.R₁.R : Set Ω) := hf
  rw [hG] at hf'
  obtain ⟨g', hg', h', hh', h1, he⟩ := hf'
  have hmap : Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _)) =
      (Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map Z.Qb := Algebra.adjoin_image _ _ _
  rw [hmap] at hg' hh'
  obtain ⟨g, hg, rfl⟩ := hg'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hn : ‖Z.Qb h‖ = 1 := by
    have : ‖Z.Qb h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  refine ⟨g, h, hg, hh, hn, ?_⟩
  apply Z.Qb.toRingHom.injective
  have h0 : Z.Qb h ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  show Z.Qb (f * h) = Z.Qb g
  have e : Z.Qb (f * h) = Z.Qb f * Z.Qb h := map_mul _ _ _
  rw [e, he]; exact div_mul_cancel₀ (Z.Qb g) h0

theorem mem_localRing_of_mul_eq_mem_adjoin {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : MonomialChart (normValuation Ω) ϑ.fieldRange} (hR : HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C') {f g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hg : g ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)))
    (hh : h ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))) (h1 : ‖ϑ h‖ = 1) (he : f * h = g) :
    ϑ f ∈ C'.R := by
  have hmap : Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)) =
      (Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map ϑ := Algebra.adjoin_image _ _ _
  show ϑ f ∈ (C'.R : Set Ω)
  rw [hR, hmap]
  have h0 : ϑ h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  refine ⟨ϑ g, ⟨g, hg, rfl⟩, ϑ h, ⟨h, hh, rfl⟩, ?_, ?_⟩
  · show ‖ϑ h‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact h1)
  · rw [← he, map_mul, mul_div_cancel_right₀ _ h0]

theorem exists_preservesNorms_mem_localRing {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange,
      HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ϑ f ∈ C'.R ∧ ‖ϑ f‖ = ‖Z.Qb f‖ := by
  classical
  obtain ⟨g, h, hg, hh, h1, he⟩ := exists_mul_eq_mem_adjoin_of_mem_localRing hG hf
  refine ⟨{g, h}, fun ϑ hK C' hR => ?_⟩
  have kg : ‖ϑ g‖ = ‖Z.Qb g‖ := hK g (by simp)
  have kh : ‖ϑ h‖ = ‖Z.Qb h‖ := hK h (by simp)
  rw [h1] at kh
  refine ⟨mem_localRing_of_mul_eq_mem_adjoin hR hg hh kh he, ?_⟩
  have e1 : ‖ϑ f‖ * ‖ϑ h‖ = ‖ϑ g‖ := by rw [← norm_mul, ← map_mul, he]
  have e2 : ‖Z.Qb f‖ * ‖Z.Qb h‖ = ‖Z.Qb g‖ := by rw [← norm_mul, ← map_mul, he]
  rw [kh, mul_one] at e1
  rw [h1, mul_one] at e2
  rw [e1, e2, kg]

theorem exists_preservesNorms_forall_mem_localRing {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.Qb (F i) ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange,
      HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ∀ i, ϑ (F i) ∈ C'.R ∧ ‖ϑ (F i)‖ = ‖Z.Qb (F i)‖ := by
  classical
  choose H hH using fun i => exists_preservesNorms_mem_localRing hG (F i) (hF i)
  refine ⟨Finset.univ.biUnion H, fun ϑ hK C' hR i => hH i ϑ (fun x hx => hK x ?_) C' hR⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
