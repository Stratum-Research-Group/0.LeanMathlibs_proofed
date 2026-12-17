import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.ComapAndRadical
import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
open scoped BigOperators

namespace Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isStable_principalIdeal_prod (hSee : IdealDominationProperties k) (B : LocalizedFrame k) {ι : Type} (x : ι → B.K) (hx : ∀ a, B.IsStable (principalIdeal (x a)))
    (s : Finset ι) : B.IsStable (principalIdeal (∏ b ∈ s, x b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, principalIdeal_one]
    exact (hSee.st B).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ (hx a) ih).1

theorem isStable_principalIdeal_pow (hSee : IdealDominationProperties k) (B : LocalizedFrame k) (x : B.K) (hx : B.IsStable (principalIdeal x)) (n : ℕ) : B.IsStable (principalIdeal (x ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, principalIdeal_one]
    exact (hSee.st B).1
  | succ n ih =>
    rw [pow_succ, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ ih hx).1

theorem pullback_principalIdeal (hL : LocalAlgebraInputs k) (B : LocalizedFrame k) (c : B.K) {y' R' : Subalgebra k B.K} (hy : BirationalAlgebra.IsLocalSubalgebra y') (hR' : R' ∈ B.space)
    (hd : Desingularization.LogRegularModels.Dominates y' R') : Desingularization.LogRegularModels.pullback B.space (principalIdeal c) y' = Desingularization.LogRegularModels.spanIn y' {c} := by
  rw [hL.idls.pull_at B.F.var hR' hy hd]
  show ((Submodule.span y' (Desingularization.LogRegularModels.spanIn R' {c}) : Submodule y' B.K) : Set B.K) = _
  rw [span_spanIn_of_le hd.1]
  rfl

theorem exists_monomial_generator_of_isPrincipalAt (hL : LocalAlgebraInputs k) (hC : NormCalculus k) (B : LocalizedFrame k) (a : Desingularization.LogRegularModels.IdealSheaf k B.K) (ha : B.IsStable a) {y' R' : Subalgebra k B.K}
    (hy : IsPoint y') (hR' : R' ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates y' R') (hP : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space a) y') :
    ∃ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (a R') = Submodule.span O {m} := by
  obtain ⟨hyL, hyN, -⟩ := hL.base.pt hy
  have hQ : B.F.IsAdmissibleIdeal B.space a := ha.1
  obtain ⟨g, hg⟩ := hP
  rw [hL.idls.pull_at B.F.var hR' hyL hd] at hg
  obtain ⟨R'', hR'', hdR''⟩ := hL.normalizedBlowupChartDescription.up B.F.var hQ.1 hR' hyL hyN hd ⟨g, hg⟩
  have hPr'' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space a) R'' := (hL.normalizedBlowupChartDescription.var B.F.var hQ.1).2.2.1 R'' hR''
  obtain ⟨m, hm, hma, -⟩ := hC.cn.pr_mono (F := B.F) hQ hQ hR'' hPr''
  obtain ⟨R₂, hR₂, j₀, hj₀, hj₀0, A₂, hA₂, hsp, hd₂⟩ := hR''
  have hR''L : BirationalAlgebra.IsLocalSubalgebra R'' := (hL.base.spec_iff.1 hsp).1
  have e : R₂ = R' := hL.var.dom_eq B.F.var hR₂ hR' hyL (dominates_trans hdR'' hd₂) hd
  subst e
  rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂] at hma
  have hmy : m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y' := by
    refine ⟨hdR''.1 hm.1, hm.2.1, ?_⟩
    show Desingularization.LogRegularModels.pullback B.space B.F.π y' ⊆ _
    rw [hL.idls.pull_at B.F.var hR₂ hyL hd]
    refine spanIn_subset_radical (hdR''.1 hm.1) (fun f hf => radical_mono hdR''.1 (hm.2.2 ?_))
    show f ∈ Desingularization.LogRegularModels.pullback B.space B.F.π R''
    rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂]
    exact Submodule.subset_span hf
  refine ⟨m, hmy, fun O hO => ?_⟩
  rw [← span_spanIn_of_le (hdR''.1.trans hO) (a R₂), hma, span_spanIn_of_le (hdR''.1.trans hO)]
end Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
