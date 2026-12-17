import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousNormalizedChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_pow_subset_span_pow {R R' : Subalgebra vk.integer K} {X Y : Set K} (h : R ≤ R') (hXY : X ⊆ Y) (n : ℕ) :
    ((Submodule.span R X ^ n : Submodule R K) : Set K) ⊆ ((Submodule.span R' Y ^ n : Submodule R' K) : Set K) := by
  rw [Submodule.span_pow, Submodule.span_pow]
  intro x hx
  exact span_mono (Set.pow_subset_pow_left hXY) (span_mono_subalgebra (S := X ^ n) h hx)

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem mu_ne_zero_of_isCubeInOneVariable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) : μ ≠ 0 := by
  intro h
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  rw [h] at ht
  exact ht isAlgebraic_zero

theorem exists_dominates_of_mem_spec_normalizedChart (hB : SpecLocalizationProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M) {D : Subalgebra vk.integer A.K} {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hDU : spec D ⊆ wallQuotientOpen A N M a b) (hDa : ∀ R ∈ spec D, pullback A.variety a R = span R {f})
    (hDb : ∀ R ∈ spec D, pullback A.variety b R = span R {g})
    (hE : GlobalPrincipalization.IsAffineChart (normalizedChart i D (μ ^ M * i (g / f)) μ)) :
    ∀ R' ∈ spec (normalizedChart i D (μ ^ M * i (g / f)) μ), ∃ Rc ∈ B.variety, Dominates R' Rc := by
  intro R' hR'
  set w := μ ^ M * i (g / f) with hw
  set E := normalizedChart i D w μ
  have hμ0 : μ ≠ 0 := mu_ne_zero_of_isCubeInOneVariable hc
  obtain ⟨hR'loc, hER'⟩ := hB.spec_iff.mp hR'
  have hR'n : CommutativeAlgebra.IsNormal R' := (hB.pt ⟨E, hE, hR'⟩).2.1
  set R'' := R'.comap (i.restrictScalars vk.integer)
  have hDR'' : D ≤ R'' := fun d hd => hER'.1 (map_mem_normalizedChart i D w μ hd)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hR'loc) hDR''
  have hU := hDU hR₁
  obtain ⟨Rx, hRx, j, -, -, affineChart, -, -, hdomx⟩ := hU.1
  have hdomRx : Dominates R'' Rx := dominates_trans hdom₁ hdomx
  have hwR : w⁻¹ ∈ R' := hER'.1 (inv_unit_mem_normalizedChart i D w μ)
  have hμR : μ ∈ R' := hER'.1 (mu_mem_normalizedChart i D w μ)
  have key : ∀ p ∈ idealPow A.F.π N Rx, i p / μ ∈ R' := by
    intro p hp
    apply mem_of_pow_mem_of_isNormal hR'n hM
    have hπ : A.F.π Rx ⊆ A.boundaryIdeal R₁ := fun q hq => subset_span _ _ ⟨Rx, hRx, hdomx, hq⟩
    have hp1 : p ∈ ((Submodule.span R₁ (A.boundaryIdeal R₁) ^ N : Submodule R₁ A.K) : Set A.K) :=
      span_pow_subset_span_pow hdomx.1 hπ N hp
    have hp2 : p ^ M ∈ idealPow A.boundaryIdeal (N * M) R₁ := by
      show p ^ M ∈ ((Submodule.span R₁ (A.boundaryIdeal R₁) ^ (N * M) : Submodule R₁ A.K) : Set A.K)
      rw [pow_mul]; exact Submodule.pow_mem_pow _ hp1 M
    have hg1 : g ∈ pullback A.variety b R₁ := by rw [hDb R₁ hR₁]; exact subset_span _ _ rfl
    have hpg : p ^ M * g ∈ pullback A.variety a R₁ := hU.2.2 (subset_span _ _ ⟨_, hp2, g, hg1, rfl⟩)
    rw [hDa R₁ hR₁, mem_span_singleton] at hpg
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
  have hC : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((Rx.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ a : Unit, (fun f => i f / (fun _ : Unit => μ) a) '' idealPow A.F.π ((fun _ : Unit => N) a) Rx)) ≤ R' := by
    apply normalization_le_of_isNormal hB hR'n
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
  have hmapRc : Rx.map (i.restrictScalars vk.integer) ≤ Rc := by
    intro x hx
    apply (hB.spec_iff.mp hRc).2.1
    apply le_normalization
    apply Algebra.subset_adjoin
    exact Or.inl (Or.inl hx)
  refine ⟨Rx, hRx, ⟨hmapRc, ?_⟩, hRc⟩
  · rintro x ⟨hx, hxu⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    have hRcx : i y ∈ Rc := hmapRc hx
    refine ⟨hRcx, fun hu => hxu ?_⟩
    have hu' : IsUnitIn R'' y := isUnitIn_comap i (isUnitIn_of_le hdomc.1 hu)
    have hyU : IsUnitIn Rx y := by
      by_contra hn
      exact (hdomRx.2 ⟨hy, hn⟩).2 hu'
    refine ⟨hx, hu.2.1, ?_⟩
    rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hyU.2.2, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
