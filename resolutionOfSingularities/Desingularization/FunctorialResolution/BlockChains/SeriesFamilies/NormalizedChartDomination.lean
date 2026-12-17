import Desingularization.SemistableReduction.SeriesFamilies.NormalizedChartDomination
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealDefs
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.ne_zero_of_isOneVariableCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) : μ ≠ 0 := by
  intro h
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  rw [h] at ht
  exact ht isAlgebraic_zero

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.exists_dominated_mem_space_of_normalizedChart (hB : SubalgebraSpectrumProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hM : 0 < M) {D : Subalgebra k A.K} {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hDU : Desingularization.LogRegularModels.spec D ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (hDa : ∀ R ∈ Desingularization.LogRegularModels.spec D, Desingularization.LogRegularModels.pullback A.space a R = Desingularization.LogRegularModels.spanIn R {f})
    (hDb : ∀ R ∈ Desingularization.LogRegularModels.spec D, Desingularization.LogRegularModels.pullback A.space b R = Desingularization.LogRegularModels.spanIn R {g})
    (hE : Desingularization.LogRegularModels.IsAffineChart (normalizedChart i D (μ ^ M * i (g / f)) μ)) :
    ∀ R' ∈ Desingularization.LogRegularModels.spec (normalizedChart i D (μ ^ M * i (g / f)) μ), ∃ Rc ∈ B.space, Desingularization.LogRegularModels.Dominates R' Rc := by
  intro R' hR'
  set w := μ ^ M * i (g / f) with hw
  set E := normalizedChart i D w μ
  have hμ0 : μ ≠ 0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.ne_zero_of_isOneVariableCube hc
  obtain ⟨hR'loc, hER'⟩ := hB.spec_iff.mp hR'
  have hR'n : BirationalAlgebra.IsNormal R' := (hB.pt ⟨E, hE, hR'⟩).2.1
  set R'' := R'.comap i
  have hDR'' : D ≤ R'' := fun d hd => hER'.1 (map_mem_normalizedChart i D w μ hd)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hR'loc) hDR''
  have hU := hDU hR₁
  obtain ⟨Rx, hRx, j, -, -, affineChart, -, -, hdomx⟩ := hU.1
  have hdomRx : Desingularization.LogRegularModels.Dominates R'' Rx := dominates_trans hdom₁ hdomx
  have hwR : w⁻¹ ∈ R' := hER'.1 (inv_unit_mem_normalizedChart i D w μ)
  have hμR : μ ∈ R' := hER'.1 (mu_mem_normalizedChart i D w μ)
  have key : ∀ p ∈ powIdeal A.F.π N Rx, i p / μ ∈ R' := by
    intro p hp
    apply mem_of_pow_mem_of_isNormal hR'n hM
    have hπ : A.F.π Rx ⊆ A.uniformizerIdeal R₁ := fun q hq => subset_spanIn _ _ ⟨Rx, hRx, hdomx, hq⟩
    have hp1 : p ∈ ((Submodule.span R₁ (A.uniformizerIdeal R₁) ^ N : Submodule R₁ A.K) : Set A.K) :=
      span_pow_subset_span_pow hdomx.1 hπ N hp
    have hp2 : p ^ M ∈ powIdeal A.uniformizerIdeal (N * M) R₁ := by
      show p ^ M ∈ ((Submodule.span R₁ (A.uniformizerIdeal R₁) ^ (N * M) : Submodule R₁ A.K) : Set A.K)
      rw [pow_mul]; exact Submodule.pow_mem_pow _ hp1 M
    have hg1 : g ∈ Desingularization.LogRegularModels.pullback A.space b R₁ := by rw [hDb R₁ hR₁]; exact subset_spanIn _ _ rfl
    have hpg : p ^ M * g ∈ Desingularization.LogRegularModels.pullback A.space a R₁ := hU.2.2 (subset_spanIn _ _ ⟨_, hp2, g, hg1, rfl⟩)
    rw [hDa R₁ hR₁, mem_spanIn_singleton] at hpg
    obtain ⟨r, hr, hpr⟩ := hpg
    have hir : i r ∈ R' := hdom₁.1 hr
    have e : (i p / μ) ^ M = w⁻¹ * i r := by
      have h2 := congrArg i hpr
      simp only [map_mul, map_pow] at h2
      have hif : i f ≠ 0 := (map_ne_zero i).2 hf
      have hig : i g ≠ 0 := (map_ne_zero i).2 hg
      rw [div_pow, hw, map_div₀]
      field_simp
      linear_combination h2
    rw [e]; exact mul_mem hwR hir
  have hC : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((Rx.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ a : Unit, (fun f => i f / (fun _ : Unit => μ) a) '' powIdeal A.F.π ((fun _ : Unit => N) a) Rx)) ≤ R' := by
    apply normalize_le_of_isNormal hB hR'n
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hdomRx.1 hy
    · exact hμR
    · obtain ⟨_, ⟨_, rfl⟩, hx⟩ := hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact key p hp
  obtain ⟨Rc, ⟨hRc, hdomc⟩, -⟩ := hB.centre hR'loc hC
  refine ⟨Rc, ?_, hdomc⟩
  show Rc ∈ B.F.X
  rw [hc.X_eq]
  have hmapRc : Rx.map i ≤ Rc := by
    intro x hx
    apply (hB.spec_iff.mp hRc).2.1
    apply le_normalize
    apply Algebra.subset_adjoin
    exact Or.inl (Or.inl hx)
  refine ⟨Rx, hRx, ⟨hmapRc, ?_⟩, hRc⟩
  · rintro x ⟨hx, hxu⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    have hRcx : i y ∈ Rc := hmapRc hx
    refine ⟨hRcx, fun hu => hxu ?_⟩
    have hu' : Desingularization.LogRegularModels.IsUnitIn R'' y := isUnit_comap_of_isUnit_map i (isUnit_of_le hdomc.1 hu)
    have hyU : Desingularization.LogRegularModels.IsUnitIn Rx y := by
      by_contra hn
      exact (hdomRx.2 ⟨hy, hn⟩).2 hu'
    refine ⟨hx, hu.2.1, ?_⟩
    rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hyU.2.2, rfl⟩

end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
