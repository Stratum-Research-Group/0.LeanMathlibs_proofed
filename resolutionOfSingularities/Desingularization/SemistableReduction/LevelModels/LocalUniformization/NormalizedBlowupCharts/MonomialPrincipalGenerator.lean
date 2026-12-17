import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ComapRadicalSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStable_principalIdealSheaf_prod (hSee : VisibilityProperties vk) (B : LocalizedFrame vk) {ι : Type} (x : ι → B.K) (hx : ∀ a, B.IsStableIdeal (principalIdeal (x a)))
    (s : Finset ι) : B.IsStableIdeal (principalIdeal (∏ b ∈ s, x b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, principalIdealSheaf_one]
    exact (hSee.st B).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← principalIdealSheaf_mul]
    exact ((hSee.st B).2.2 _ _ (hx a) ih).1

theorem isStable_principalIdealSheaf_pow (hSee : VisibilityProperties vk) (B : LocalizedFrame vk) (x : B.K) (hx : B.IsStableIdeal (principalIdeal x)) (n : ℕ) : B.IsStableIdeal (principalIdeal (x ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, principalIdealSheaf_one]
    exact (hSee.st B).1
  | succ n ih =>
    rw [pow_succ, ← principalIdealSheaf_mul]
    exact ((hSee.st B).2.2 _ _ ih hx).1

theorem pullback_principalIdealSheaf (hL : AlgebraicLemmas vk) (B : LocalizedFrame vk) (c : B.K) {y' R' : Subalgebra vk.integer B.K} (hy : CommutativeAlgebra.IsLocalSubalgebra y') (hR' : R' ∈ B.variety)
    (hd : Dominates y' R') : pullback B.variety (principalIdeal c) y' = span y' {c} := by
  rw [hL.idls.pull_at B.F.var hR' hy hd]
  show ((Submodule.span y' (span R' {c}) : Submodule y' B.K) : Set B.K) = _
  rw [submoduleSpan_span_eq_span_of_le hd.1]
  rfl

theorem exists_monomial_generator_of_principal (hL : AlgebraicLemmas vk) (hC : LogTaylorCalculus vk) (B : LocalizedFrame vk) (a : IdealSheaf vk B.K) (ha : B.IsStableIdeal a) {y' R' : Subalgebra vk.integer B.K}
    (hy : IsPoint y') (hR' : R' ∈ B.variety) (hd : Dominates y' R') (hP : IsPrincipalAt (pullback B.variety a) y') :
    ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra vk.integer B.K, y' ≤ O →
      Submodule.span O (a R') = Submodule.span O {m} := by
  obtain ⟨hyL, hyN, -⟩ := hL.base.pt hy
  have hQ : B.F.IsAdmissibleIdeal B.variety a := ha.1
  obtain ⟨g, hg⟩ := hP
  rw [hL.idls.pull_at B.F.var hR' hyL hd] at hg
  obtain ⟨R'', hR'', hdR''⟩ := hL.normalizedBlowup_properties.up B.F.var hQ.1 hR' hyL hyN hd ⟨g, hg⟩
  have hPr'' : IsPrincipalAt (pullback B.variety a) R'' := (hL.normalizedBlowup_properties.var B.F.var hQ.1).2.2.1 R'' hR''
  obtain ⟨m, hm, hma, -⟩ := hC.cn.pr_mono (F := B.F) hQ hQ hR'' hPr''
  obtain ⟨R₂, hR₂, j₀, hj₀, hj₀0, A₂, hA₂, hsp, hd₂⟩ := hR''
  have hR''L : CommutativeAlgebra.IsLocalSubalgebra R'' := (hL.base.spec_iff.1 hsp).1
  have e : R₂ = R' := hL.var.dom_eq B.F.var hR₂ hR' hyL (dominates_trans hdR'' hd₂) hd
  subst e
  rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂] at hma
  have hmy : m ∈ monomials B.boundaryIdeal y' := by
    refine ⟨hdR''.1 hm.1, hm.2.1, ?_⟩
    show pullback B.variety B.F.π y' ⊆ _
    rw [hL.idls.pull_at B.F.var hR₂ hyL hd]
    refine span_subset_radicalSpan (hdR''.1 hm.1) (fun f hf => radicalSpan_mono hdR''.1 (hm.2.2 ?_))
    show f ∈ pullback B.variety B.F.π R''
    rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂]
    exact Submodule.subset_span hf
  refine ⟨m, hmy, fun O hO => ?_⟩
  rw [← submoduleSpan_span_eq_span_of_le (hdR''.1.trans hO) (a R₂), hma, submoduleSpan_span_eq_span_of_le (hdR''.1.trans hO)]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
