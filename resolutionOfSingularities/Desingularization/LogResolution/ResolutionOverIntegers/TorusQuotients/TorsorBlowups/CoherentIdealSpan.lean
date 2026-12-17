import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem spanIn_mono_subalgebra {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 ha
  refine mem_spanIn_singleton_iff.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  simp

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R R') (h2 : Dominates R' R'') : Dominates R R'' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_eq_of_isCoherentIdeal [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : spanIn R (J R) = J R := by
  obtain ⟨A, hA, hRA, hAW⟩ := hv.pt hW hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA, spanIn_spanIn]

theorem exists_ne_zero_mem_of_isCoherentIdeal [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAW⟩ := hv.pt hW hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hJ A hA hAW
  exact ⟨f, by rw [hS R hRA]; exact Submodule.subset_span hfS, hf0⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem dominates_comapBase {R' R : Subalgebra k K'} (h : Dominates R' R) : Dominates (comapBase (K := K) R') (comapBase (K := K) R) := by
  refine ⟨fun x hx => (mem_comapBase (K := K)).2 (h.1 ((mem_comapBase (K := K)).1 hx)), fun x hx => ?_⟩
  obtain ⟨hxR, hxn⟩ := hx
  have hx' := (mem_comapBase (K := K)).1 hxR
  refine ⟨(mem_comapBase (K := K)).2 (h.1 hx'), fun hu => ?_⟩
  have hn : ¬ IsUnitIn R (algebraMap K K' x) := fun hu' => hxn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.isUnitIn_comapBase_iff.2 hu')
  exact (h.2 ⟨hx', hn⟩).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.isUnitIn_comapBase_iff.1 hu)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
