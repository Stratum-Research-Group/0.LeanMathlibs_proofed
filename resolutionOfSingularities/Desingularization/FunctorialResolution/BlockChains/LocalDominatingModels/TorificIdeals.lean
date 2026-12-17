import Desingularization.SemistableReduction.LocalDominatingModels.TorificIdeals
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.WallCenterData
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b r : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : Desingularization.LogRegularModels.IdealSheaf k B.K} {d : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.weightIdeal_subset (R : Subalgebra k B.K) (l : ℕ) : weightIdeal i μ l R ⊆ R :=
  fun f hf => mem_of_mem_span_of_subset (by intro x h; exact h.1) f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.torificIdeal_subset (R : Subalgebra k B.K) : torificIdeal i μ M R ⊆ R := fun f hf =>
  mem_of_mem_span_of_subset (by rintro _ ⟨a, ha, rfl⟩; exact prod_mem fun l _ => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.weightIdeal_subset R _ (ha l)) f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_monomials_span_torificIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N)
    (m : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.WallCenterData A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'')
    (hcond : u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullAlong i A.space s ∧ IsLogRegularAtCenterOnBlowup A.F s w) :
    ∃ T₀ ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R', span R' (torificIdeal i μ M R') = span R' T₀ := by
  have h1m : (1 : B.K) ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R' := one_mem_monomials (pullback_subset B.F B.F.idl R')
  rcases hcond with hv | ⟨s, hs, rfl, hgs⟩
  · obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup t.c2.1
    have hμ : μ ∈ R' := hdb.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.mem_monomials_of_isOneVariableCube Fm hc Rb hb0).1
    have hU : Desingularization.LogRegularModels.IsUnitIn R' μ := by
      by_contra hn
      have := ((t.c2.2.2 μ hμ).2).2 hn
      rw [hv] at this; exact lt_irrefl _ this
    set p : B.K := ∏ l : Fin M, μ ^ (l : ℕ)
    have hp : p ∈ torificIdeal i μ M R' :=
      subset_span ⟨fun l => μ ^ (l : ℕ), fun l => subset_span ⟨pow_mem hμ _, 1, by simp⟩, rfl⟩
    have hpi : p⁻¹ ∈ R' := by
      simp only [p, ← Finset.prod_inv_distrib, ← inv_pow]
      exact prod_mem fun l _ => pow_mem hU.2.2 _
    refine ⟨{1}, Set.singleton_subset_iff.2 h1m, le_antisymm ?_ ?_⟩
    · rw [span_le]; intro x hx
      exact mem_span_singleton.2 ⟨⟨x, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.torificIdeal_subset R' hx⟩, mul_one x⟩
    · rw [span_le, Set.singleton_subset_iff]
      have : (⟨p⁻¹, hpi⟩ : R') • p ∈ span R' (torificIdeal i μ M R') := smul_mem _ _ (subset_span hp)
      have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ hU.2.1
      have e : (⟨p⁻¹, hpi⟩ : R') • p = 1 := inv_mul_cancel₀ hp0
      rw [e] at this; exact this
  · have lbt : IsLogBlowupPoint B.uniformizerIdeal R₀ R' := C.lb.trans B.pp m.sΞ.1 t.c0.1 t.g0 t.lb1 t.lb2
    have hmono := Fm.torMono A B i μ N hc s hs.1 u t.hu w t.hr hgs R₀ R' t.c0 lbt
    let T₀ : Set B.K := {x | ∃ q : Fin M → B.K, (∀ l ∈ (Finset.univ : Finset (Fin M)),
      q l ∈ weightIdeal i μ (l : ℕ) R' ∩ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R') ∧ x = ∏ l ∈ Finset.univ, q l}
    refine ⟨T₀, ?_, le_antisymm ?_ ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact prod_mem_monomials h1m _ _ fun l hl => (hq l hl).2
    · rw [span_le]; intro x hx
      have hG : {f | ∃ q : Fin M → B.K, (∀ l : Fin M, q l ∈ weightIdeal i μ (l : ℕ) R') ∧ f = ∏ l, q l} ⊆
          (span R' T₀ : Set B.K) := by
        rintro _ ⟨q, hq, rfl⟩
        exact prod_mem_spanIn_prod Finset.univ q (fun l : Fin M => weightIdeal i μ (l : ℕ) R' ∩ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R')
          (fun l _ => (hmono l) ▸ hq l)
      exact span_le.2 hG hx
    · rw [span_le]; rintro _ ⟨q, hq, rfl⟩
      exact subset_span (subset_span ⟨q, fun l => (hq l (Finset.mem_univ _)).1, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isLogBlowupPoint_of_wallCenterData (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N)
    (m : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.WallCenterData A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'')
    (hcond : u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullAlong i A.space s ∧ IsLogRegularAtCenterOnBlowup A.F s w) : IsLogBlowupPoint B.uniformizerIdeal R' R'' := by
  obtain ⟨T₀, hT₀, eT⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_monomials_span_torificIdeal L C Fm hc m t hcond
  obtain ⟨hicl, -⟩ := m.tor R' t.c2.1 t.ow2
  have pX2 : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X₂) R' := (L.normalizedBlowupChartDescription.var B.F.var m.s2.1.1).2.2.1 R' t.c2.1
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono m.s2.1 m.s2.1 t.c2.1 pX2
  have h1m : (1 : B.K) ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R' := one_mem_monomials (pullback_subset B.F B.F.idl R')
  have eQ : span R' (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback B.space X₂) d) (torificIdeal i μ M) R') = span R' (({g ^ d} : Set B.K) * T₀) := by
    rw [span_mulIdeal le_rfl, powIdeal_eq_spanIn_pow eg d, eT]
    unfold Desingularization.LogRegularModels.spanIn; rw [span_span, span_mul_span]
  have hic : Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.pullback B.space X₃ R') = Desingularization.LogRegularModels.integralClosureIdeal R' (({g ^ d} : Set B.K) * T₀) := by
    rw [hicl, ← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback B.space X₂) d) (torificIdeal i μ M) R'), ← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L (({g ^ d} : Set B.K) * T₀)]
    unfold Desingularization.LogRegularModels.spanIn; rw [eQ]
  have hTm : ({g ^ d} : Set B.K) * T₀ ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R' := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]
    exact mul_mem_monomials (pow_mem_monomials h1m hgm d) (hT₀ hy)
  exact C.lb.mono m.s2.1 m.s3.1 t.hu t.c2 t.c3 t.d32 hTm hic

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isSlice_of_isWallModelSequence (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hM : 0 < M)
    (m : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a b Ξ X₁ X₂ X₃ d r) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsSlice A B i μ M a b Ξ r := by
  refine ⟨m.sr, fun u w ws => ?_⟩
  obtain ⟨R₀, R₁, R', R'', t⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_wallCenterData L C Fm hc hM m ws
  have gdr : IsLogRegularAtCenterOnBlowup A.F r w := ⟨_, t.cr, t.gq⟩
  have sa : A.ModelBoundsTaylorNorm r a w := C.cn.pr_see A.pp m.sr.1 m.sa.1 t.hw gdr ⟨_, t.cr, t.pa⟩
  have sb : A.ModelBoundsTaylorNorm r b w := C.cn.pr_see A.pp m.sr.1 m.sb.1 t.hw gdr ⟨_, t.cr, t.pb⟩
  have sr' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc m.sr
  have sW := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_wallIdeal C Fm hc M m.sa m.sb
  have sY := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C sr' sW
  have gdY : IsLogRegularAtCenterOnBlowup B.F (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b)) u := ⟨R'', ⟨t.nw, t.c3.2⟩, t.g3⟩
  have seeYΞ := C.cn.pr_see B.pp sY.1 m.sΞ.1 t.hu gdY ⟨R'', ⟨t.nw, t.c3.2⟩, t.pΞ⟩
  have gdpr : IsLogRegularAtCenterOnBlowup B.F (pullAlong i A.space r) u := (Fm.cubeGood A B i Unit _ _ hc r m.sr.1 u t.hu w t.hr gdr).1
  have upa := (C.see.up A B i Unit _ _ hc r a m.sr.1 m.sa.1 u t.hu w t.hr gdr).2 sa
  have upb := (C.see.up A B i Unit _ _ hc r b m.sr.1 m.sb.1 u t.hu w t.hr gdr).2 sb
  have hw' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_wallIdeal C Fm hc hM m.sa m.sb sr' t.hu upa upb
  have srr := ((C.see.ops B _ _ _ sr'.1 sr'.1 sr'.1 u t.hu).2.2.2.2.2 gdpr).1
  have sY' := (C.see.ops B _ _ _ sr'.1 sr'.1 sW.1 u t.hu).1.2 ⟨srr, hw'.1⟩
  refine ⟨sa, sb, C.see.trans B _ _ _ sr' sY m.sΞ u t.hu sY' seeYΞ, fun hcond => ?_⟩
  have lb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isLogBlowupPoint_of_wallCenterData L C Fm hc m t hcond
  obtain ⟨-, he3, -⟩ := C.lb.good B.pp m.s2.1 m.s3.1 t.hu t.c2 t.c3 t.g2 lb
  have pY := (L.normalizedBlowupChartDescription.var B.F.var sY.1.1).2.2.1 R'' t.nw
  have pr := ((C.cn.pr_mul m.s3.1 sr'.1 sW.1 t.c3.1).1 pY).1
  have s3r := C.cn.pr_see B.pp m.s3.1 sr'.1 t.hu ⟨R'', t.c3, t.g3⟩ ⟨R'', t.c3, pr⟩
  exact C.see.trans B _ _ _ m.sΞ m.s1 sr' u t.hu t.e1.1 (C.see.trans B _ _ _ m.s1 m.s2 sr' u t.hu t.e2.1
    (C.see.trans B _ _ _ m.s2 m.s3 sr' u t.hu he3.1 s3r))
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
