import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.WeightedOrderSum
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K}

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = R :=
  Set.Subset.antisymm (spanIn_subset_self (Set.singleton_subset_iff.mpr R.one_mem))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span rfl) (NormalAffineChart.isUnitIn_one R))

theorem ne_top_of_two_le_ncard_components {π : IdealSheaf k K} {η : Subalgebra k K} (h : 2 ≤ (components V π η).ncard) : η ≠ ⊤ := by
  rintro rfl
  have hsub : components V π ⊤ ⊆ {⊤} := fun ξ hξ => by
    have := hξ.2.1
    exact Set.mem_singleton_iff.mpr (top_le_iff.mp this)
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

theorem isOpenSubspace_setOf_not_le (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (hV : IsNormalVariety V) (F : Set (Subalgebra k K)) (hF : F.Finite)
    (hFV : ∀ ρ ∈ F, ρ ∈ V ∧ ρ ≠ ⊤) : IsOpenSubspace {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ F, ¬ R₁ ≤ ρ} V := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ (∅ : Set (Subalgebra k K)), ¬ R₁ ≤ ρ} = V := by ext; simp
    rw [this]; exact isOpenSubspace_self hV
  | @insert ρ F _ _ ih =>
    have h1 := (hI.closure hV (hFV ρ (Set.mem_insert _ _)).1 (hFV ρ (Set.mem_insert _ _)).2).2
    have h2 := ih (fun ρ' hρ' => hFV ρ' (Set.mem_insert_of_mem _ hρ'))
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ insert ρ F, ¬ R₁ ≤ ρ'} =
        {R₁ | R₁ ∈ V ∧ ¬ R₁ ≤ ρ} ∩ {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ F, ¬ R₁ ≤ ρ'} := by
      ext R₁; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_inter_iff, forall_eq_or_imp]; tauto
    rw [this]; exact hVar.inter h1 h2

theorem isUnitIn_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (h1 : (1 : K) ∈ π R) (hm : m ∈ boundaryMonoid π R) :
    IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := hm.2.2 h1
  rw [one_pow] at hn
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  have hg' : (g : K) * m = 1 := hg
  refine ⟨hm.1, hm.2.1, ?_⟩
  have : m⁻¹ = (g : K) := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm.2.1]; exact hg'
  rw [this]; exact g.2

theorem exists_prime_mem_pullback (hGS : IsGoodLogSetting X π₀ V) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : k) ∧ ∀ R' ∈ V, (p : K) ∈ pullback X π₀ R' := by
  obtain ⟨p, hp, hpu, hpX⟩ := hGS.2.2.2.2.2.1
  refine ⟨p, hp, hpu, fun R' hR' => ?_⟩
  obtain ⟨R₀, hR₀, hdom⟩ := hGS.2.2.2.1 R' hR'
  exact Submodule.subset_span ⟨R₀, hR₀, hdom, hpX R₀ hR₀⟩

theorem exists_prime_mem_pullback_of_spec_subset (hGS : IsGoodLogSetting X π₀ V) {A : Subalgebra k K} (hAV : spec A ⊆ V) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : k) ∧ ∀ R' ∈ spec A, (p : K) ∈ pullback X π₀ R' := by
  obtain ⟨p, hp, hpu, h⟩ := exists_prime_mem_pullback hGS
  exact ⟨p, hp, hpu, fun R' hR' => h R' (hAV hR')⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
