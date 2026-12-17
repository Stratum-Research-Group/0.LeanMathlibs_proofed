import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IdealMul
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace PrincipalIdealProducts
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma mem_normalizedBlowup_singleton_of_dominates (hB : SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hCG : ExtendByClosureProperties vk) {K : Type u} [Field K] [Algebra k K]
    {W V : ModelSpace vk K} (P T : IdealSheaf vk K) (hW : IsSeparatedVariety W) (hVW : IsOpenSubspace V W) (hV0 : V.Nonempty)
    (hJ : IsCoherentIdealSheaf V (idealMul P T)) {R' R'' : Subalgebra vk.integer K} (hR'V : R' ∈ V) (g : K) (hg : P R' = span R' {g})
    (S : Set K) (hS : T R' = span R' S)
    (hR'' : R'' ∈ normalizedBlowup W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V (idealMul P T))) (hdom : Dominates R'' R') : R'' ∈ normalizedBlowup {R'} T := by
  obtain ⟨R0, hR0, j, hj, hj0, A', rfl, hsp, hdom0⟩ := hR''
  have hloc : CommutativeAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.mp hsp).1
  have hR0eq : R0 = R' := hV.dom_eq hW hR0 (hVW.1 hR'V) hloc hdom0 hdom
  rw [hR0eq] at hj hsp
  have hVvar : IsSeparatedVariety V := hV.openVar K V W hW hVW hV0
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V (idealMul P T) R' = idealMul P T R' := (hCG hW hVvar hJ).2.1 R' hR'V
  rw [hcl] at hj hsp
  have hmem := mem_idealMul_iff_of_principal P T R' g S hg hS
  obtain ⟨t, ht, rfl⟩ := (hmem j).mp hj
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hj0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hj0
  have himg : (fun f => f / (g * t)) '' idealMul P T R' = (fun f => f / t) '' T R' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t', ht', rfl⟩ := (hmem x).mp hx
      exact ⟨t', ht', (mul_div_mul_left t' t hg0).symm⟩
    · rintro ⟨t', ht', rfl⟩
      exact ⟨g * t', (hmem _).mpr ⟨t', ht', rfl⟩, mul_div_mul_left t' t hg0⟩
  rw [himg] at hsp
  exact ⟨R', rfl, t, ht, ht0, _, rfl, hsp, hdom⟩

end PrincipalIdealProducts

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wallTorification_of_torusIdealStrictlyStable (hExtUp : StrictlyStableIdealExtends vk) (hWO : WallIsOpenInvariant vk) (hTS : TorusIdealStrictlyStableOnWall vk) (hTG : GoodOfTorificBlowupOnWall vk)
    (hB : SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hCG : ExtendByClosureProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallTorification vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  by_cases hV0 : (wall A B i μ M a b Ξ).Nonempty
  · have hop := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).1
    obtain ⟨-, hSI, -, hCo⟩ := hTS A B i μ N M a b Ξ hc hM ha hb hΞ
    obtain ⟨I, d, hI, hnbl, hpull⟩ := hExtUp B Ξ (wall A B i μ M a b Ξ)
      (idealMul (pullback B.variety Ξ) (torificIdeal i μ M)) hΞ hop hV0 hSI hCo
    refine ⟨I, d + 1, d.succ_pos, hI, ?_, ?_⟩
    · intro R'' h
      rw [hnbl] at h
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
      exact ⟨R0, hR0, hdom⟩
    · intro R' hR' hw
      have hRV : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hw⟩
      refine ⟨?_, ?_⟩
      · rw [hpull R' hRV, PrincipalIdealProducts.idealMul_idealPow_idealMul_eq_pow_succ]
      · intro hgood R'' hR'' hdom
        refine hTG A B i μ N M a b Ξ hc hM ha hb hΞ R' hRV hgood R'' ?_
        have hXv : IsSeparatedVariety B.variety := B.F.var
        have hΞidl : IsCoherentIdealSheaf B.variety Ξ := hΞ.1.1
        have hW := hN.var hXv hΞidl
        obtain ⟨g, hg⟩ := hW.2.2.1 R' hR'
        rw [hnbl] at hR''
        exact PrincipalIdealProducts.mem_normalizedBlowup_singleton_of_dominates hB hV hCG (pullback B.variety Ξ) (torificIdeal i μ M) hW.1 hop hV0 hSI.1 hRV g hg _ rfl hR'' hdom
  · refine ⟨Ξ, 1, one_pos, hΞ, fun R'' h => ⟨R'', h, le_rfl, subset_rfl⟩, ?_⟩
    intro R' hR' hw
    exact absurd ⟨R', hR', hw⟩ hV0

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
