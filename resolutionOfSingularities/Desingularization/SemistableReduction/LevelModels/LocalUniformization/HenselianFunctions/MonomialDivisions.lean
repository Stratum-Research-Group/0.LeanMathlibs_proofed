import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinImage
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
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem inj {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) : Function.Injective φ := φ.toRingHom.injective

theorem exists_eq_div_of_mem_ring (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {x : Ω} (hx : x ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)), ∃ d ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
      ‖Z.Qb d‖ = 1 ∧ x = Z.Qb n / Z.Qb d := by
  have hx' : x ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
    rw [← hG]; exact hx
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx'
  obtain ⟨n, hn, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hg
  obtain ⟨d, hd, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hh
  refine ⟨n, hn, d, hd, ?_, rfl⟩
  have : ‖Z.Qb d‖₊ = 1 := hw
  simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this

theorem exists_eq_div_of_extensionEmbedding_mem_ring (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {t : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (ht : Z.Qb t ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)), ∃ d ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
      ‖Z.Qb d‖ = 1 ∧ t = n / d := by
  obtain ⟨n, hn, d, hd, h1, he⟩ := exists_eq_div_of_mem_ring Z hG ht
  refine ⟨n, hn, d, hd, h1, inj Z.Qb ?_⟩
  rw [he, map_div₀]

theorem map_div_mem_ring_of_norm_eq_one (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : ChartRingEqLocalizationOfImage Z H₀ ϑ C') {n d : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))) (hd : d ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)))
    (h1 : ‖ϑ d‖ = 1) : ϑ (n / d) ∈ C'.R := by
  have : ϑ (n / d) ∈ (C'.R : Set Ω) := by
    rw [hR, map_div₀]
    refine ⟨ϑ n, map_mem_adjoin_image ϑ hn, ϑ d, map_mem_adjoin_image ϑ hd, ?_, rfl⟩
    rw [normValuation_apply]; exact NNReal.eq (by simpa using h1)
  exact this

theorem map_mem_ring_of_mem_adjoin (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : ChartRingEqLocalizationOfImage Z H₀ ϑ C') {n : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))) : ϑ n ∈ C'.R := by
  have := map_div_mem_ring_of_norm_eq_one Z hR hn (one_mem _) (by simp)
  simpa using this

theorem isMonomial_of_mem_ring_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖ = 1) : C.IsMonomial e :=
  ⟨1, one_ne_zero, e, he, by rw [normValuation_apply]; exact NNReal.eq (by simpa using h1), 0, by simp⟩

theorem isMonomial_mul {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) :
    C.IsMonomial (f * g) := by
  obtain ⟨γ, hγ, e, he, he1, α, rfl⟩ := hf
  obtain ⟨γ', hγ', e', he', he1', α', rfl⟩ := hg
  refine ⟨γ * γ', mul_ne_zero hγ hγ', e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], α + α', ?_⟩
  have hx0 : ∀ i, C.x i ≠ 0 := fun i => C.valIndep.1 i
  simp only [map_mul, Pi.add_apply, zpow_add₀ (hx0 _), Finset.prod_mul_distrib]
  ring

theorem isMonomial_pow {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isMonomial_of_mem_ring_of_norm_eq_one C (one_mem _) (by simp)
  | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
