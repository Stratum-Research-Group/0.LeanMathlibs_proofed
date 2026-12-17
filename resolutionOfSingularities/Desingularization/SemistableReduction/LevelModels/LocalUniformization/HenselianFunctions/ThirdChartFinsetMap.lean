import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartCoordPreimage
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

theorem exists_finset_map_mem_ring_of_thirdChart (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) :
    ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      ChartRingEqLocalizationOfImage Z H₀ ϑ C' → ∀ (b : chartSubring X.C₃) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R := by
  classical
  obtain ⟨B, hB1, hRB⟩ := X.C₃.aff
  obtain ⟨s, hs⟩ := hB1.1
  have hBR : ∀ g ∈ B, g ∈ X.C₃.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hsB : ∀ g ∈ s, g ∈ B := fun g hg => hs ▸ Algebra.subset_adjoin hg
  let F : s → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun g => toAdjoinField Z ⟨g, hBK g (hsB g g.2)⟩
  obtain ⟨H, hH⟩ := exists_finset_map_mem_ring_and_norm_eq_of_family hG F (fun g => (Z.above (F g) (hBR g (hsB g g.2))).1)
  refine ⟨H, fun c ϑ hϑ hK C' hR b f hf => ?_⟩
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (C'.R.comap (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
  have hsT : (s : Set Ω) ⊆ T := fun g hg => ⟨F ⟨g, hg⟩, (hH ϑ hK C' hR ⟨g, hg⟩).1, rfl⟩
  have hBT : B ≤ T := by rw [← hs]; exact Algebra.adjoin_le hsT
  have hb : ((b : K) : Ω) ∈ (X.C₃.R : Set Ω) := b.2
  rw [hRB] at hb
  obtain ⟨g, hg, h, hh, hh1, hgh⟩ := hb
  obtain ⟨fg, hfg, hfg'⟩ := hBT hg
  obtain ⟨fh, hfh, hfh0⟩ := hBT hh
  have hfh' : (fh : Ω) = h := hfh0
  have hfg2 : (fg : Ω) = g := hfg'
  have hhn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_apply, hh1]; rfl
  let bh : chartSubring X.C₃ := ⟨⟨h, hBK h hh⟩, hBR h hh⟩
  have eth := specialization_apply_eq_fourthExtension hB hc hΩ hk hj hϑ bh fh hfh'
  have hcl := (norm_fourthExtension_evalConstantsAtRatio_sub_lt_one (Y := Y) hc hΩ hj c hϑ.1 bh).1
  rw [← eth] at hcl
  have hn1 : ‖ϑ fh‖ = 1 := norm_eq_one_of_norm_sub_lt_one hhn hcl
  have hne : ϑ fh ≠ 0 := by intro e; rw [e, norm_zero] at hn1; exact zero_ne_one hn1
  have hmul : f * fh = fg := by
    apply Subtype.ext
    show (f : Ω) * fh = fg
    rw [hf, hgh, hfh', hfg2]
    have : h ≠ 0 := by intro e; rw [e, norm_zero] at hhn; exact zero_ne_one hhn
    field_simp
  have e1 : ϑ f = ϑ fg * (ϑ fh)⁻¹ := by rw [← hmul, map_mul, mul_inv_cancel_right₀ hne]
  rw [e1]
  exact mul_mem hfg (inv_mem_ring_of_norm_eq_one C' hfh hn1)

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
