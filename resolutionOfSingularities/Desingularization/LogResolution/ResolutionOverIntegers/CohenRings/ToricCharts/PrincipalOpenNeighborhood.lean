import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ChartAxiomsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalOfMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarSubdivisionDescription
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def HasPrincipalOpenNeighborhood (A R : Subalgebra Λ K) (P : Subalgebra Λ K → Prop) : Prop :=
  ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec A, IsUnitIn R' s → P R'

theorem isUnitIn_of_mul_isUnitIn_left {R : Subalgebra Λ K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact R.mul_mem hy h.2.2

theorem isUnitIn_pow {R : Subalgebra Λ K} {x : K} (hx : IsUnitIn R x) : ∀ n : ℕ, IsUnitIn R (x ^ n)
  | 0 => by rw [pow_zero]; exact isUnitIn_one R
  | n + 1 => by rw [pow_succ]; exact isUnitIn_mul (isUnitIn_pow hx n) hx

theorem HasPrincipalOpenNeighborhood.and (hB : ChartAxioms Λ) {A R : Subalgebra Λ K} {P₁ P₂ : Subalgebra Λ K → Prop} (h₁ : HasPrincipalOpenNeighborhood A R P₁) (h₂ : HasPrincipalOpenNeighborhood A R P₂) :
    HasPrincipalOpenNeighborhood A R (fun R' => P₁ R' ∧ P₂ R') := by
  obtain ⟨s₁, hs₁, hu₁, hP₁⟩ := h₁
  obtain ⟨s₂, hs₂, hu₂, hP₂⟩ := h₂
  refine ⟨s₁ * s₂, A.mul_mem hs₁ hs₂, isUnitIn_mul hu₁ hu₂, fun R' hR' hu => ?_⟩
  have hAR : A ≤ R' := (hB.spec_iff.1 hR').2.1
  refine ⟨hP₁ R' hR' (isUnitIn_of_mul_isUnitIn_left (hAR hs₁) (hAR hs₂) hu), ?_⟩
  have hu' : IsUnitIn R' (s₂ * s₁) := by rw [mul_comm]; exact hu
  exact hP₂ R' hR' (isUnitIn_of_mul_isUnitIn_left (hAR hs₂) (hAR hs₁) hu')

theorem HasPrincipalOpenNeighborhood.mono {A R : Subalgebra Λ K} {P P' : Subalgebra Λ K → Prop} (h : HasPrincipalOpenNeighborhood A R P) (hP : ∀ R', P R' → P' R') :
    HasPrincipalOpenNeighborhood A R P' := by
  obtain ⟨s, hs, hu, hP'⟩ := h
  exact ⟨s, hs, hu, fun R' hR' hu' => hP R' (hP' R' hR' hu')⟩

theorem HasPrincipalOpenNeighborhood.true (A R : Subalgebra Λ K) : HasPrincipalOpenNeighborhood A R (fun _ => True) :=
  ⟨1, A.one_mem, isUnitIn_one R, fun _ _ _ => trivial⟩

theorem HasPrincipalOpenNeighborhood.forall_mem_finset (hB : ChartAxioms Λ) {ι : Type*} {A R : Subalgebra Λ K} (P : ι → Subalgebra Λ K → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, HasPrincipalOpenNeighborhood A R (P i)) : HasPrincipalOpenNeighborhood A R (fun R' => ∀ i ∈ s, P i R') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (HasPrincipalOpenNeighborhood.true A R).mono fun _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine (HasPrincipalOpenNeighborhood.and hB h1 h2).mono fun R' hR' i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hR'.1
    · exact hR'.2 i hi

theorem HasPrincipalOpenNeighborhood.forall_of_fintype (hB : ChartAxioms Λ) {ι : Type*} [Fintype ι] {A R : Subalgebra Λ K} (P : ι → Subalgebra Λ K → Prop)
    (h : ∀ i, HasPrincipalOpenNeighborhood A R (P i)) : HasPrincipalOpenNeighborhood A R (fun R' => ∀ i, P i R') :=
  (HasPrincipalOpenNeighborhood.forall_mem_finset hB P Finset.univ (fun i _ => h i)).mono fun _ hR' i => hR' i (Finset.mem_univ i)

theorem HasPrincipalOpenNeighborhood.forall_mem_of_finite (hB : ChartAxioms Λ) {A R : Subalgebra Λ K} {S : Set K} (hS : S.Finite) (P : K → Subalgebra Λ K → Prop)
    (h : ∀ x ∈ S, HasPrincipalOpenNeighborhood A R (P x)) : HasPrincipalOpenNeighborhood A R (fun R' => ∀ x ∈ S, P x R') :=
  (HasPrincipalOpenNeighborhood.forall_mem_finset hB P hS.toFinset (fun x hx => h x (hS.mem_toFinset.1 hx))).mono
    fun _ hR' x hx => hR' x (hS.mem_toFinset.2 hx)

theorem mem_spanIn_of_le {R R' : Subalgebra Λ K} (h : R ≤ R') {T : Set K} {x : K} (hx : x ∈ spanIn R T) : x ∈ spanIn R' T := by
  unfold spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ (⟨(c : K), h c.2⟩ : R') ha

theorem HasPrincipalOpenNeighborhood.mem_spanIn (hB : ChartAxioms Λ) {A R : Subalgebra Λ K} (hR : R ∈ spec A) {T : Set K} {x : K} (hx : x ∈ spanIn R T) :
    HasPrincipalOpenNeighborhood A R (fun R' => x ∈ spanIn R' T) := by
  obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 hx
  refine ⟨b, hbA, hbU, fun R' hR' hbR' => ?_⟩
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR').2.1
  have h1 : b * x ∈ spanIn R' T := mem_spanIn_of_le hAR' hb
  have e : x = b⁻¹ * (b * x) := by rw [← mul_assoc, inv_mul_cancel₀ hbU.2.1, one_mul]
  show x ∈ spanIn R' T
  rw [e]
  unfold spanIn at h1 ⊢
  rw [SetLike.mem_coe] at h1 ⊢
  exact Submodule.smul_mem _ (⟨b⁻¹, hbR'.2.2⟩ : R') h1

theorem spanIn_subset {R : Subalgebra Λ K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul c a _ ha =>
    show (c : K) * a ∈ R
    exact R.mul_mem c.2 ha

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
