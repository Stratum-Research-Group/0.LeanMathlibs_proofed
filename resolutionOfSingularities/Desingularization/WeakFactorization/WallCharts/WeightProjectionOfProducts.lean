import Desingularization.WeakFactorization.WallCharts.WeightProjection
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (i : K →ₐ[k] L) {μ : L} (ht : Transcendental i.fieldRange μ) (A : Subalgebra k L) (hinv : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant i μ A)

theorem weightProjection_sum {ι : Type*} (s : Finset ι) (f : ι → A) (n : ℤ) :
    weightProjection i ht A hinv n (∑ j ∈ s, f j) = ∑ j ∈ s, weightProjection i ht A hinv n (f j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, weightProjection_zero]
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, weightProjection_add, ih]

theorem weightProjection_mul (n : ℤ) (x y : A) : ∃ s : Finset ℤ,
    weightProjection i ht A hinv n (x * y) = ∑ u ∈ s, weightProjection i ht A hinv u x * weightProjection i ht A hinv (n - u) y := by
  obtain ⟨s, hs⟩ := sum_weightProjection i ht A hinv x
  refine ⟨s, ?_⟩
  have hx : x = ∑ m ∈ s, (⟨weightProjection i ht A hinv m x, weightProjection_mem i ht A hinv m x⟩ : A) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (hs s subset_rfl).symm
  conv_lhs => rw [hx, Finset.sum_mul, weightProjection_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := weightProjection_homogeneous_mul i ht A hinv (n := u) (j := n - u)
    (a := ⟨weightProjection i ht A hinv u x, weightProjection_mem i ht A hinv u x⟩)
    (weightProjection_weight i ht A hinv u x) y
  have e : u + (n - u) = n := by omega
  rw [e] at h
  exact h

theorem weightProjection_mem_of_adjoin (T : Set L) (hT : A = Algebra.adjoin k T) (hThom : ∀ t ∈ T, Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous i μ t)
    (R : Subalgebra k L) (hAR : A ≤ R) (I : Submodule R L) (Z : ℤ → Prop) (hZ0 : ¬ Z 0)
    (hgen : ∀ t ∈ T, ∀ w, Z w → Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ w t → t ∈ I)
    (hmul : ∀ u v : ℤ, Z (u + v) → ¬ Z u → ¬ Z v → ∀ a b : L, a ∈ A → b ∈ A → Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ u a → Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ v b →
      a * b ∈ I)
    (x : A) (w : ℤ) (hw : Z w) : weightProjection i ht A hinv w x ∈ I := by
  have hmemA : ∀ z ∈ Algebra.adjoin k T, z ∈ A := fun z hz => by rw [hT]; exact hz
  have hsmul : ∀ r z : L, r ∈ R → z ∈ I → r * z ∈ I := fun r z hr hz =>
    I.smul_mem (⟨r, hr⟩ : R) hz
  suffices key : ∀ z (hz : z ∈ Algebra.adjoin k T), ∀ w, Z w →
      weightProjection i ht A hinv w ⟨z, hmemA z hz⟩ ∈ I by
    exact key x (by rw [← hT]; exact x.2) w hw
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem t htT =>
    intro w hw
    obtain ⟨l, hl⟩ := hThom t htT
    by_cases hwl : w = l
    · subst hwl
      rw [weightProjection_of_weight_eq i ht A hinv (x := ⟨t, hmemA t (Algebra.subset_adjoin htT)⟩) hl]
      exact hgen t htT w hw hl
    · rw [weightProjection_of_weight_ne i ht A hinv (x := ⟨t, hmemA t (Algebra.subset_adjoin htT)⟩) hl hwl]
      exact I.zero_mem
  | algebraMap c =>
    intro w hw
    have h0 : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ 0 (algebraMap k L c) :=
      ⟨algebraMap k K c, by rw [AlgHom.commutes, zpow_zero, mul_one]⟩
    have hw0 : w ≠ 0 := fun h => hZ0 (h ▸ hw)
    rw [weightProjection_of_weight_ne i ht A hinv
      (x := ⟨algebraMap k L c, hmemA _ (Subalgebra.algebraMap_mem _ c)⟩) h0 hw0]
    exact I.zero_mem
  | add a b ha hb iha ihb =>
    intro w hw
    show weightProjection i ht A hinv w (⟨a, hmemA a ha⟩ + ⟨b, hmemA b hb⟩) ∈ I
    rw [weightProjection_add]
    exact I.add_mem (iha w hw) (ihb w hw)
  | mul a b ha hb iha ihb =>
    intro w hw
    show weightProjection i ht A hinv w (⟨a, hmemA a ha⟩ * ⟨b, hmemA b hb⟩) ∈ I
    obtain ⟨s, hs⟩ := weightProjection_mul i ht A hinv w ⟨a, hmemA a ha⟩ ⟨b, hmemA b hb⟩
    rw [hs]
    refine Submodule.sum_mem _ fun u _ => ?_
    have hxA := weightProjection_mem i ht A hinv u ⟨a, hmemA a ha⟩
    have hyA := weightProjection_mem i ht A hinv (w - u) ⟨b, hmemA b hb⟩
    by_cases hu : Z u
    · rw [mul_comm]
      exact hsmul _ _ (hAR hyA) (iha u hu)
    · by_cases hv : Z (w - u)
      · exact hsmul _ _ (hAR hxA) (ihb (w - u) hv)
      · have hsum : Z (u + (w - u)) := by
          have e : u + (w - u) = w := by omega
          rw [e]; exact hw
        exact hmul u (w - u) hsum hu hv _ _ hxA hyA
          (weightProjection_weight i ht A hinv u _) (weightProjection_weight i ht A hinv (w - u) _)

end Desingularization.WeakFactorization.WallCharts
