import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.ProductIdeals
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace MulIdeal
variable {k : Type u} [Field k]

lemma mem_blowup_singleton_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hCG : ClosureExtensionProperties k) {K : Type u} [Field K] [Algebra k K]
    {W V : Desingularization.LogRegularModels.Model k K} (P T : Desingularization.LogRegularModels.IdealSheaf k K) (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hV0 : V.Nonempty)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V (mulIdeal P T)) {R' R'' : Subalgebra k K} (hR'V : R' ∈ V) (g : K) (hg : P R' = Desingularization.LogRegularModels.spanIn R' {g})
    (S : Set K) (hS : T R' = Desingularization.LogRegularModels.spanIn R' S)
    (hR'' : R'' ∈ Desingularization.LogRegularModels.normalizedBlowup W (Desingularization.LogRegularModels.extendByClosure V (mulIdeal P T))) (hdom : Desingularization.LogRegularModels.Dominates R'' R') : R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} T := by
  obtain ⟨R0, hR0, j, hj, hj0, A', rfl, hsp, hdom0⟩ := hR''
  have hloc : BirationalAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.mp hsp).1
  have hR0eq : R0 = R' := hV.dom_eq hW hR0 (hVW.1 hR'V) hloc hdom0 hdom
  rw [hR0eq] at hj hsp
  have hVvar : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W hW hVW hV0
  have hcl : Desingularization.LogRegularModels.extendByClosure V (mulIdeal P T) R' = mulIdeal P T R' := (hCG hW hVvar hJ).2.1 R' hR'V
  rw [hcl] at hj hsp
  have hmem := mem_mulIdeal_iff_of_span_singleton P T R' g S hg hS
  obtain ⟨t, ht, rfl⟩ := (hmem j).mp hj
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hj0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hj0
  have himg : (fun f => f / (g * t)) '' mulIdeal P T R' = (fun f => f / t) '' T R' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t', ht', rfl⟩ := (hmem x).mp hx
      exact ⟨t', ht', (mul_div_mul_left t' t hg0).symm⟩
    · rintro ⟨t', ht', rfl⟩
      exact ⟨g * t', (hmem _).mpr ⟨t', ht', rfl⟩, mul_div_mul_left t' t hg0⟩
  rw [himg] at hsp
  exact ⟨R', rfl, t, ht, ht0, _, rfl, hsp, hdom⟩

end MulIdeal

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsWallTorification_of_extendStrictlyStableIdeal (hExtUp : ExtendStrictlyStableIdeal k) (hWO : WallIsInvariantOpen k) (hTS : TorusIdealStrictlyStableOnWall k) (hTG : TorificationBlowupPreservesGoodOnWall k)
    (hB : SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) (hCG : ClosureExtensionProperties k) : Desingularization.SemistableReduction.Cubes.ExistsWallTorification k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  by_cases hV0 : (wall A B i μ M a b Ξ).Nonempty
  · have hop := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).1
    obtain ⟨-, hSI, -, hCo⟩ := hTS A B i μ N M a b Ξ hc hM ha hb hΞ
    obtain ⟨I, d, hI, hnbl, hpull⟩ := hExtUp B Ξ (wall A B i μ M a b Ξ)
      (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) hΞ hop hV0 hSI hCo
    refine ⟨I, d + 1, d.succ_pos, hI, ?_, ?_⟩
    · intro R'' h
      rw [hnbl] at h
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
      exact ⟨R0, hR0, hdom⟩
    · intro R' hR' hw
      have hRV : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hw⟩
      refine ⟨?_, ?_⟩
      · rw [hpull R' hRV, MulIdeal.mulIdeal_powIdeal_mulIdeal_eq_succ]
      · intro hgood R'' hR'' hdom
        refine hTG A B i μ N M a b Ξ hc hM ha hb hΞ R' hRV hgood R'' ?_
        have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
        have hΞidl : Desingularization.LogRegularModels.IsCoherentIdeal B.space Ξ := hΞ.1.1
        have hW := hN.var hXv hΞidl
        obtain ⟨g, hg⟩ := hW.2.2.1 R' hR'
        rw [hnbl] at hR''
        exact MulIdeal.mem_blowup_singleton_of_dominates hB hV hCG (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M) hW.1 hop hV0 hSI.1 hRV g hg _ rfl hR'' hdom
  · refine ⟨Ξ, 1, one_pos, hΞ, fun R'' h => ⟨R'', h, le_rfl, subset_rfl⟩, ?_⟩
    intro R' hR' hw
    exact absurd ⟨R', hR', hw⟩ hV0

end Desingularization.SemistableReduction.BallFamilies
