import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartVariablePreimages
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

theorem exists_preservesNorms_thirdChart_mem_localRing (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange,
      HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ∀ (b : chartSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R := by
  classical
  obtain ⟨B, hB1, hRB⟩ := X.C₃.aff
  obtain ⟨s, hs⟩ := hB1.1
  have hBR : ∀ g ∈ B, g ∈ X.C₃.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hsB : ∀ g ∈ s, g ∈ B := fun g hg => hs ▸ Algebra.subset_adjoin hg
  let F : s → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun g => ofBase Z ⟨g, hBK g (hsB g g.2)⟩
  obtain ⟨H, hH⟩ := exists_preservesNorms_forall_mem_localRing hG F (fun g => (Z.above (F g) (hBR g (hsB g g.2))).1)
  refine ⟨H, fun c ϑ hϑ hK C' hR b f hf => ?_⟩
  let T : Subalgebra k Ω := (C'.R.comap ϑ).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val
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
  have eth := specializationMap_apply_eq_fourthExtensionMap hB hc hΩ hk hj hϑ bh fh hfh'
  have hcl := (norm_fourthExtensionMap_polynomialConstants_sub_lt_one (Y := Y) hB hc hΩ hj c bh).1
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
  exact mul_mem hfg (inv_mem_localRing_of_norm_eq_one C' hfh hn1)

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
