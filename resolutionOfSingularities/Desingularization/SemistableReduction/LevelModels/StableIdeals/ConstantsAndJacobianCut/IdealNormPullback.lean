import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.Domination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_iff_of_dominates {R S : Subalgebra vk.integer K} (h : Dominates S R) {f : K} (hf : f ∈ R) : IsUnitIn S f ↔ IsUnitIn R f :=
  ⟨isUnitIn_of_dominates h hf, fun ⟨h1, h2, h3⟩ => ⟨h.1 h1, h2, h.1 h3⟩⟩

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R S : Subalgebra vk.integer K} (hc : w.HasCenter S) (h : Dominates S R) : w.HasCenter R := by
  refine ⟨h.1.trans hc.1, fun f hf => ⟨(hc.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (h.1 hf)).2, isUnitIn_iff_of_dominates h hf]

theorem le_idealNorm {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hR : R ∈ W) (hc : w.HasCenter R)
    (hJ : ∀ R' ∈ W, J R' ⊆ R') {f : K} (hf : f ∈ J R) : w.v f ≤ idealNorm W J w := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f', hf', rfl⟩
    exact (hc'.2 f' (hJ R' hR' hf')).1
  · exact ⟨R, hR, hc, f, hf, rfl⟩

theorem idealNorm_le {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ R ∈ W, w.HasCenter R → ∀ f ∈ J R, w.v f ≤ t) : idealNorm W J w ≤ t := by
  apply Real.sSup_le _ ht
  rintro s ⟨R, hR, hc, f, hf, rfl⟩
  exact h R hR hc f hf

theorem idealNorm_congr {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint vk K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem idealSheaf_subset (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : J R ⊆ R := (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).1

theorem exists_mem_ne_zero (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hX) hJ hR
  exact ⟨f, hT ▸ Submodule.subset_span hfT, hf⟩

theorem span_span_of_le {R₀ R : Subalgebra vk.integer K} (h : R₀ ≤ R) (S : Set K) : span R (span R₀ S) = span R S := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x = (⟨a, h a.2⟩ : R) • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem pullback_mono {X : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R, I R ⊆ J R) (S : Subalgebra vk.integer K) :
    pullback X I S ⊆ pullback X J S :=
  Submodule.span_mono fun _ ⟨R, hR, hd, hf⟩ => ⟨R, hR, hd, h R hf⟩

theorem mem_pullback_of_dominates {X : ModelSpace vk K} {J : IdealSheaf vk K} {S R : Subalgebra vk.integer K} (hR : R ∈ X) (hd : Dominates S R) {f : K}
    (hf : f ∈ J R) : f ∈ pullback X J S := Submodule.subset_span ⟨R, hR, hd, hf⟩

theorem span_singleton_subset_of_mem {S : Subalgebra vk.integer K} {T : Set K} {t : K} (ht : t ∈ span S T) :
    span S {t} ⊆ span S T := by
  unfold span at *
  exact (Submodule.span_singleton_le_iff_mem _ _).2 ht

theorem one_mem_idealPow {I : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : (1 : K) ∈ I R) (n : ℕ) : (1 : K) ∈ idealPow I n R := by
  have h1 : (1 : K) ∈ Submodule.span R (I R) := Submodule.subset_span h
  have := Submodule.pow_mem_pow (Submodule.span R (I R)) h1 n
  simpa [idealPow] using this

theorem idealPow_zero (I : IdealSheaf vk K) : idealPow I 0 = CommutativeAlgebra.oneIdeal := by
  funext R
  ext x
  simp only [idealPow, pow_zero, CommutativeAlgebra.oneIdeal, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem exists_isUnitIn_of_one_mem_span (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} (hξ : CommutativeAlgebra.IsLocalSubalgebra ξ) {S : Set K} (hS : S ⊆ ξ)
    (h : (1 : K) ∈ span ξ S) : ∃ f ∈ S, IsUnitIn ξ f := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  have hsub : S ⊆ nonunitsIn ξ := fun f hf => ⟨hS hf, hn f hf⟩
  have : (1 : K) ∈ nonunitsIn ξ := by
    rw [← hB.nonU_add hξ]
    exact Submodule.span_mono hsub h
  exact this.2 ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩

theorem exists_eq_mul_of_mem_span_singleton {S : Subalgebra vk.integer K} {t f : K} (h : f ∈ span S {t}) : ∃ r ∈ S, f = r * t := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨a, a.2, rfl⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
