import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem normalization_le {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : Desingularization.LogRegularModels.normalization A ≤ R :=
  fun x hx => hR x (isIntegral_of_le h (mem_normalization_iff.1 hx))

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun y hy =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_le.2 h

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a =>
      have e : r • x = (⟨r, h r.2⟩ : R') • x := rfl
      rw [e]
      exact Submodule.smul_mem _ _ a

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le h S))
    (spanIn_subset_spanIn_of_subset fun x hx => subset_spanIn R' _ (subset_spanIn R S hx))

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ a b => exact R.add_mem a b
  | smul r x _ a => exact R.mul_mem r.2 a

theorem spanIn_union_spanIn_singleton (R : Subalgebra k K) (f g : K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R {f} ∪ Desingularization.LogRegularModels.spanIn R {g}) = Desingularization.LogRegularModels.spanIn R {f, g} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro x (hx | hx)
    · exact spanIn_subset_spanIn_of_subset (fun y hy => subset_spanIn R _ (by rw [Set.mem_singleton_iff.1 hy]; exact Or.inl rfl)) hx
    · exact spanIn_subset_spanIn_of_subset (fun y hy => subset_spanIn R _ (by rw [Set.mem_singleton_iff.1 hy]; exact Or.inr rfl)) hx
  · apply spanIn_subset_spanIn_of_subset
    rintro x (rfl | rfl)
    · exact subset_spanIn R _ (Or.inl (subset_spanIn R _ rfl))
    · exact subset_spanIn R _ (Or.inr (subset_spanIn R _ rfl))

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_mem_spec_of_dominates (hB : SubalgebraSpectrumProperties k) {R R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.spec R) (hd : Desingularization.LogRegularModels.Dominates R' R) : R' = R := by
  obtain ⟨-, hle, hfr⟩ := hB.spec_iff.1 h
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfr x hx
  have hbU : Desingularization.LogRegularModels.IsUnitIn R b := by
    by_contra hc
    exact (hd.2 ⟨hb, hc⟩).2 hu
  rw [div_eq_mul_inv]
  exact R.mul_mem ha hbU.2.2

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isNormal_of_mem_isNormalVariety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) :
    IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact (hB.pt ⟨A, hA, hRA⟩).2.1

theorem seminormPoint_ext {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (hR : w.R = w'.R) (hv : ∀ x, w.v x = w'.v x) : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  simp only at hR hv
  subst hR
  have := funext hv
  subst this
  rfl

theorem eq_of_isRestriction {K' : Type u} [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {z : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K}
    (h : IsRestriction i z w) (h' : IsRestriction i z w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun x => (h.2 x).trans (h'.2 x).symm

theorem exists_ne_zero_mem_of_isCoherentIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R}
    (hR : R ∈ W) : ∃ x ∈ J R, x ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨x, hxT, hx0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hW) hJ hR
  exact ⟨x, hT ▸ subset_spanIn R T hxT, hx0⟩

end
end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
