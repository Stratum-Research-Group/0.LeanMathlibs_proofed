import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₀ : Subalgebra k K} (hw : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have h := hw.2 f (hd.1 hf)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  constructor
  · intro hn hu; exact hn (isUnitIn_of_le hd.1 hu)
  · intro hn hu
    have : f ∈ Desingularization.LogRegularModels.nonUnits R₀ := ⟨hf, hn⟩
    exact (hd.2 this).2 hu

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (y : Subalgebra k K) {f : K} (hf : f ∈ y) :
    Desingularization.LogRegularModels.IsUnitIn (y.map i) (i f) ↔ Desingularization.LogRegularModels.IsUnitIn y f := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hinv
    have hf0 : f ≠ 0 := fun h => h0 (by simp [h])
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
      exact hgi
    exact ⟨hf, hf0, this ▸ hg⟩
  · rintro ⟨-, h0, hinv⟩
    refine ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, (map_ne_zero i).2 h0, ?_⟩
    rw [← map_inv₀]
    exact Subalgebra.mem_map.2 ⟨_, hinv, rfl⟩

theorem hasCenter_of_isRestriction (i : K →ₐ[k] K') {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : Cubes.IsRestriction i u w)
    {Z : Subalgebra k K'} {Y : Subalgebra k K} (hu : u.HasCenter Z) (hd : Desingularization.LogRegularModels.Dominates Z (Y.map i)) : w.HasCenter Y := by
  have hu' := hasCenter_of_dominates hu hd
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hu'.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  · have h := hu'.2 (i f) (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
    rw [hr.2 f, isUnitIn_map_iff i Y hf] at *
    exact h

theorem v_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem v_pow (w : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (Subalgebra.pow_mem _ hx n) _ hx, ih, pow_succ]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset (R : Subalgebra k K) {G : Set K} (hG : G ⊆ R) : Desingularization.LogRegularModels.spanIn R G ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hG h
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact Subalgebra.mul_mem _ a.2 hx

theorem spanIn_subset_spanIn_of_subset (R : Subalgebra k K) {G H : Set K} (h : G ⊆ Desingularization.LogRegularModels.spanIn R H) : Desingularization.LogRegularModels.spanIn R G ⊆ Desingularization.LogRegularModels.spanIn R H := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_mono (R : Subalgebra k K) {G H : Set K} (h : G ⊆ H) : Desingularization.LogRegularModels.spanIn R G ⊆ Desingularization.LogRegularModels.spanIn R H := by
  intro x hx
  exact (Submodule.span_mono h) hx

theorem mem_spanIn_of_mem (R : Subalgebra k K) {G : Set K} {x : K} (h : x ∈ G) : x ∈ Desingularization.LogRegularModels.spanIn R G :=
  Submodule.subset_span h

theorem v_le_of_mem_spanIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenter R) {G : Set K} (hG : G ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ g ∈ G, w.v g ≤ M) : ∀ x ∈ Desingularization.LogRegularModels.spanIn R G, w.v x ≤ M := by
  intro x hx
  have hxR := spanIn_subset R hG hx
  change x ∈ Submodule.span R G at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hM x h
  | zero => rw [v_zero]; exact hM0
  | add x y hx' hy' hx hy =>
    have hx1 := spanIn_subset R hG hx'
    have hy1 := spanIn_subset R hG hy'
    exact (w.add x (hw.1 hx1) y (hw.1 hy1)).trans (max_le (hx hx1) (hy hy1))
  | smul a x hx' hx =>
    have hx1 := spanIn_subset R hG hx'
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hw.1 a.2) _ (hw.1 hx1)]
    have ha := (hw.2 a a.2).1
    calc w.v a * w.v x ≤ 1 * M := mul_le_mul ha (hx hx1) (w.nonneg _) zero_le_one
      _ = M := one_mul M

theorem pull_subset (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : ∀ R₀ ∈ W, J R₀ ⊆ R₀) (R : Subalgebra k K) : Desingularization.LogRegularModels.pullback W J R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

theorem pullAlong_subset (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : ∀ R ∈ V, J R ⊆ R) (R' : Subalgebra k K') :
    pullAlong i V J R' ⊆ R' := by
  apply spanIn_subset
  rintro g ⟨R, hR, hd, f, hf, rfl⟩
  exact hd.1 (Subalgebra.mem_map.2 ⟨f, hJ R hR hf, rfl⟩)

theorem hasZeroConstantCoeffIn_mono {σ σ' : Type} {z x : Subalgebra k K} (h : z ≤ x) {c : σ → MvPowerSeries σ' K}
    (hc : HasZeroConstantCoeffIn (z : Set K) c) : HasZeroConstantCoeffIn (x : Set K) c :=
  fun i => ⟨fun d => h ((hc i).1 d), (hc i).2⟩

end
end Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
