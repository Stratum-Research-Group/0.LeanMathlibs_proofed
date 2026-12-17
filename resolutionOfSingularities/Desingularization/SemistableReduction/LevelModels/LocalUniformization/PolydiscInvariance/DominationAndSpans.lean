import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalization_iff {A : Subalgebra vk.integer K} {x : K} : x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem isIntegral_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem normalization_le {A R : Subalgebra vk.integer K} (hR : IsNormal R) (h : A ≤ R) : GlobalPrincipalization.normalization A ≤ R :=
  fun x hx => hR x (isIntegral_mono h (mem_normalization_iff.1 hx))

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun y hy =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := Submodule.subset_span

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T :=
  Submodule.span_le.2 h

theorem span_subset_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) : span R S ⊆ span R' S := by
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

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R' (span R S) = span R' S :=
  Set.Subset.antisymm (span_subset_span_of_subset_span (span_subset_span_of_le h S))
    (span_subset_span_of_subset_span fun x hx => subset_span R' _ (subset_span R S hx))

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ a b => exact R.add_mem a b
  | smul r x _ a => exact R.mul_mem r.2 a

theorem span_union_span_singleton_eq_span_pair (R : Subalgebra vk.integer K) (f g : K) :
    span R (span R {f} ∪ span R {g}) = span R {f, g} := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro x (hx | hx)
    · exact span_subset_span_of_subset_span (fun y hy => subset_span R _ (by rw [Set.mem_singleton_iff.1 hy]; exact Or.inl rfl)) hx
    · exact span_subset_span_of_subset_span (fun y hy => subset_span R _ (by rw [Set.mem_singleton_iff.1 hy]; exact Or.inr rfl)) hx
  · apply span_subset_span_of_subset_span
    rintro x (rfl | rfl)
    · exact subset_span R _ (Or.inl (subset_span R _ rfl))
    · exact subset_span R _ (Or.inr (subset_span R _ rfl))

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_mem_spec_of_dominates (hB : SpecLocalizationProperties vk) {R R' : Subalgebra vk.integer K} (h : R' ∈ spec R) (hd : Dominates R' R) : R' = R := by
  obtain ⟨-, hle, hfr⟩ := hB.spec_iff.1 h
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfr x hx
  have hbU : IsUnitIn R b := by
    by_contra hc
    exact (hd.2 ⟨hb, hc⟩).2 hu
  rw [div_eq_mul_inv]
  exact R.mul_mem ha hbU.2.2

theorem isOpenSubspace_self (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isNormal_of_mem_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) :
    IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact (hB.pt ⟨A, hA, hRA⟩).2.1

theorem seminormPoint_ext {w w' : SeminormPoint vk K} (hR : w.R = w'.R) (hv : ∀ x, w.v x = w'.v x) : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  simp only at hR hv
  subst hR
  have := funext hv
  subst this
  rfl

theorem isRestriction_unique {K' : Type u} [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {z : SeminormPoint vk K'} {w w' : SeminormPoint vk K}
    (h : IsRestriction i z w) (h' : IsRestriction i z w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun x => (h.2 x).trans (h'.2 x).symm

theorem exists_ne_zero_mem_of_isCoherentIdealSheaf (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R}
    (hR : R ∈ W) : ∃ x ∈ J R, x ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨x, hxT, hx0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hW) hJ hR
  exact ⟨x, hT ▸ subset_span R T hxT, hx0⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
