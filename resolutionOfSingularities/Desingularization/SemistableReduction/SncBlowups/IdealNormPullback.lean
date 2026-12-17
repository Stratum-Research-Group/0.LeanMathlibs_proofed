import Desingularization.SemistableReduction.SncBlowups.Domination
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_iff_of_dominates {R S : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S R) {f : K} (hf : f ∈ R) : Desingularization.LogRegularModels.IsUnitIn S f ↔ Desingularization.LogRegularModels.IsUnitIn R f :=
  ⟨isUnitIn_of_dominates h hf, fun ⟨h1, h2, h3⟩ => ⟨h.1 h1, h2, h.1 h3⟩⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hc : w.HasCenter S) (h : Desingularization.LogRegularModels.Dominates S R) : w.HasCenter R := by
  refine ⟨h.1.trans hc.1, fun f hf => ⟨(hc.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (h.1 hf)).2, isUnitIn_iff_of_dominates h hf]

theorem le_idealNorm {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W) (hc : w.HasCenter R)
    (hJ : ∀ R' ∈ W, J R' ⊆ R') {f : K} (hf : f ∈ J R) : w.v f ≤ Desingularization.LogRegularModels.idealNorm W J w := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f', hf', rfl⟩
    exact (hc'.2 f' (hJ R' hR' hf')).1
  · exact ⟨R, hR, hc, f, hf, rfl⟩

theorem idealNorm_le {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ R ∈ W, w.HasCenter R → ∀ f ∈ J R, w.v f ≤ t) : Desingularization.LogRegularModels.idealNorm W J w ≤ t := by
  apply Real.sSup_le _ ht
  rintro s ⟨R, hR, hc, f, hf, rfl⟩
  exact h R hR hc f hf

theorem idealNorm_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    Desingularization.LogRegularModels.idealNorm W I w = Desingularization.LogRegularModels.idealNorm W J w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem apply_subset_of_isCoherentIdeal (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).1

theorem exists_ne_zero_mem_of_isCoherentIdeal (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hX) hJ hR
  exact ⟨f, hT ▸ Submodule.subset_span hfT, hf⟩

theorem spanIn_spanIn_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R₀ S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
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

theorem pullback_mono {X : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R, I R ⊆ J R) (S : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback X I S ⊆ Desingularization.LogRegularModels.pullback X J S :=
  Submodule.span_mono fun _ ⟨R, hR, hd, hf⟩ => ⟨R, hR, hd, h R hf⟩

theorem mem_pullback_of_dominates {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S R : Subalgebra k K} (hR : R ∈ X) (hd : Desingularization.LogRegularModels.Dominates S R) {f : K}
    (hf : f ∈ J R) : f ∈ Desingularization.LogRegularModels.pullback X J S := Submodule.subset_span ⟨R, hR, hd, hf⟩

theorem spanIn_singleton_subset {S : Subalgebra k K} {T : Set K} {t : K} (ht : t ∈ Desingularization.LogRegularModels.spanIn S T) :
    Desingularization.LogRegularModels.spanIn S {t} ⊆ Desingularization.LogRegularModels.spanIn S T := by
  unfold Desingularization.LogRegularModels.spanIn at *
  exact (Submodule.span_singleton_le_iff_mem _ _).2 ht

theorem one_mem_pow_of_one_mem {I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ I R) (n : ℕ) : (1 : K) ∈ powIdeal I n R := by
  have h1 : (1 : K) ∈ Submodule.span R (I R) := Submodule.subset_span h
  have := Submodule.pow_mem_pow (Submodule.span R (I R)) h1 n
  simpa [powIdeal] using this

theorem pow_zero_eq_oneIdeal (I : Desingularization.LogRegularModels.IdealSheaf k K) : powIdeal I 0 = BirationalAlgebra.oneIdeal := by
  funext R
  ext x
  simp only [powIdeal, pow_zero, BirationalAlgebra.oneIdeal, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem exists_isUnitIn_of_one_mem_spanIn (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hξ : BirationalAlgebra.IsLocalSubalgebra ξ) {S : Set K} (hS : S ⊆ ξ)
    (h : (1 : K) ∈ Desingularization.LogRegularModels.spanIn ξ S) : ∃ f ∈ S, Desingularization.LogRegularModels.IsUnitIn ξ f := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  have hsub : S ⊆ Desingularization.LogRegularModels.nonUnits ξ := fun f hf => ⟨hS hf, hn f hf⟩
  have : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    rw [← hB.nonU_add hξ]
    exact Submodule.span_mono hsub h
  exact this.2 ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩

theorem exists_eq_mul_of_mem_spanIn_singleton {S : Subalgebra k K} {t f : K} (h : f ∈ Desingularization.LogRegularModels.spanIn S {t}) : ∃ r ∈ S, f = r * t := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨a, a.2, rfl⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
