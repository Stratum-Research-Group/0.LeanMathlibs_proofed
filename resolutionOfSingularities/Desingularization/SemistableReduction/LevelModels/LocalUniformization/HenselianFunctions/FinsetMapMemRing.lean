import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageChartHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem exists_mem_adjoin_of_mem_adjoin_image {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (s : Set A) {y : B} (hy : y ∈ Algebra.adjoin R (φ '' s)) :
    ∃ x ∈ Algebra.adjoin R s, φ x = y := by
  rw [Algebra.adjoin_image] at hy
  exact hy

theorem map_mem_adjoin_image {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (s : Set A) {x : A} (hx : x ∈ Algebra.adjoin R s) : φ x ∈ Algebra.adjoin R (φ '' s) := by
  rw [Algebra.adjoin_image]
  exact ⟨x, hx, rfl⟩

theorem exists_mul_mem_adjoin_of_extensionEmbedding_mem_ring {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀)
    {f : adjoinParams (adjoinParams K ![Y.u]) Z.b} (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ g h : adjoinParams (adjoinParams K ![Y.u]) Z.b, g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)) ∧
      h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)) ∧ ‖Z.Qb h‖ = 1 ∧ f * h = g := by
  have hf' : Z.Qb f ∈ (Z.R₁.R : Set Ω) := hf
  rw [hG] at hf'
  obtain ⟨g', hg', h', hh', h1, he⟩ := hf'
  obtain ⟨g, hg, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _ hg'
  obtain ⟨h, hh, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _ hh'
  replace h1 : normValuation Ω (Z.Qb h) = 1 := h1
  replace he : Z.Qb f = Z.Qb g / Z.Qb h := he
  have hn : ‖Z.Qb h‖ = 1 := by
    have : ‖Z.Qb h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]
    rfl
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

theorem map_mem_ring_of_mul_eq_of_norm_eq_one {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : ChartRingEqLocalizationOfImage Z H₀ ϑ C') {f g h : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (hg : g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)))
    (hh : h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))) (h1 : ‖ϑ h‖ = 1) (he : f * h = g) :
    ϑ f ∈ C'.R := by
  show ϑ f ∈ (C'.R : Set Ω)
  rw [hR]
  have h0 : ϑ h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨ϑ g, map_mem_adjoin_image (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _ hg, ϑ h,
    map_mem_adjoin_image (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _ hh, ?_, ?_⟩
  · show ‖ϑ h‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact h1)
  · rw [← he, map_mul, mul_div_cancel_right₀ _ h0]

theorem exists_finset_map_mem_ring_and_norm_eq {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀)
    (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      ChartRingEqLocalizationOfImage Z H₀ ϑ C' → ϑ f ∈ C'.R ∧ ‖ϑ f‖ = ‖Z.Qb f‖ := by
  classical
  obtain ⟨g, h, hg, hh, h1, he⟩ := exists_mul_mem_adjoin_of_extensionEmbedding_mem_ring hG hf
  refine ⟨{g, h}, fun ϑ hK C' hR => ?_⟩
  have kg : ‖ϑ g‖ = ‖Z.Qb g‖ := hK g (by simp)
  have kh : ‖ϑ h‖ = ‖Z.Qb h‖ := hK h (by simp)
  rw [h1] at kh
  refine ⟨map_mem_ring_of_mul_eq_of_norm_eq_one hR hg hh kh he, ?_⟩
  have e1 : ‖ϑ f‖ * ‖ϑ h‖ = ‖ϑ g‖ := by rw [← norm_mul, ← map_mul, he]
  have e2 : ‖Z.Qb f‖ * ‖Z.Qb h‖ = ‖Z.Qb g‖ := by rw [← norm_mul, ← map_mul, he]
  rw [kh, mul_one] at e1
  rw [h1, mul_one] at e2
  rw [e1, e2, kg]

theorem exists_finset_map_mem_ring_and_norm_eq_of_family {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinParams (adjoinParams K ![Y.u]) Z.b) (hF : ∀ i, Z.Qb (F i) ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      ChartRingEqLocalizationOfImage Z H₀ ϑ C' → ∀ i, ϑ (F i) ∈ C'.R ∧ ‖ϑ (F i)‖ = ‖Z.Qb (F i)‖ := by
  classical
  choose H hH using fun i => exists_finset_map_mem_ring_and_norm_eq hG (F i) (hF i)
  refine ⟨Finset.univ.biUnion H, fun ϑ hK C' hR i => hH i ϑ (fun x hx => hK x ?_) C' hR⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
