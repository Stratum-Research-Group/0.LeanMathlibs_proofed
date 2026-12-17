import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.EmbeddingsIntoCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.GoodSetups.ChartRegularityFromEmbeddings
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_regular_off_center_of_embeds (h : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartEmbedsInReesChart.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartRegularOffCenter.{u} := by
  intro k _ A K _ _ _ _ _ 𝔈 IS Q hQ hFG hsm c hcE c' hc'E 𝔓 _ hP
  have hM : ∀ (ν : ℕ × ℕ) (x : K), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2) x → x ∈ Q.piece ν :=
    fun ν x hx => by
      show x ∈ (Q.piece ν : Set K)
      rw [hQ.2 ν]
      exact hx
  have hc : c ∈ Q.piece (0 + 1, 0) := hM _ _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (by simpa using hcE))
  have hc' : c' ∈ Q.piece (0, 0 + 1) := hM _ _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (by simpa using hc'E))
  have hx0 : c' * c' ∈ Q.piece (1, 1) := Q.piece_step 0 1 (Q.mul_mem_piece (0, 0 + 1) (0, 0 + 1) c' c' hc' hc')
  have hex : ∃ g ∈ IS, algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) g ∉ 𝔓 := by
    by_contra hne
    push_neg at hne
    exact hP (Ideal.map_le_iff_le_comap.2 fun g hg => hne g hg)
  obtain ⟨g, hgI, hg⟩ := hex
  have hgm : Algebra.linearMap A K g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := Submodule.mem_map_of_mem hgI
  have hgc : algebraMap A K g * c ∈ Q.piece (0, 0 + 1) := by
    refine hM _ _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem ?_)
    have := Submodule.mul_mem_mul hcE hgm
    rw [Algebra.linearMap_apply, mul_comm c] at this
    simpa using this
  have hx1 : algebraMap A K g * c * c ∈ Q.piece (1, 1) := Q.mul_mem_piece (0, 0 + 1) (0 + 1, 0) _ _ hgc hc
  obtain ⟨ρ, hinj, hval2, hrange⟩ := h A K 𝔈 IS Q hQ c c' hc hc' hcE hc'E
  have hg0 : algebraMap A K g ∈ Q.piece (0, 0) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ g Q.one_mem_piece
  have hval : ρ (algebraMap A _ g) = algebraMap A (Q.Chart hc hc') g := by
    have e1 := hval2 0 _ hg0 (algebraMap A _ g) (by
      rw [pow_zero, mul_one]
      exact IsScalarTower.algebraMap_apply A K _ g)
    have e2 : Q.generator hg0 = algebraMap A Q.bigradedAlgebra g := Subtype.ext rfl
    rw [e1, pow_zero, mul_one, e2, ← IsScalarTower.algebraMap_apply]
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.regular_of_embedding_into_chart k Q hFG hsm hc hc' hx0 g hx1 ρ hinj hval hrange 𝔓 hg

end

end Desingularization.FunctorialResolution.GoodSetups.ChartRegularityFromEmbeddings
