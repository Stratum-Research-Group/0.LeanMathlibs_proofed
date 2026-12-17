import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryStratification
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryOrders
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset_span_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) {S : Set K} : span R S ⊆ span ξ S := by
  intro x hx
  unfold span at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have e : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem radical_subset_radical_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) {S : Set K} : radical R S ⊆ radical ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, span_subset_span_of_le h hn⟩

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m z : K} : z ∈ span R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold span
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radical_singleton {R : Subalgebra vk.integer K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radical R {m}) (hy : y ∈ radical R {m}) :
    x + y ∈ radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ span R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_span_singleton.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_span_singleton.2 ⟨r, ?_⟩⟩
  have e := congrArg Subtype.val hr
  simpa using e

theorem mul_mem_radical_singleton {R : Subalgebra vk.integer K} {m x : K} (r : R) (hx : x ∈ radical R {m}) : (r : K) * x ∈ radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_span_singleton.1 ha
  refine mem_span_singleton.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem span_subset_radical_singleton {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radical R {m}) :
    span R S ⊆ radical R {m} := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [span]⟩
  | add a b _ _ ha hb => exact add_mem_radical_singleton hm ha hb
  | smul r a _ ha => exact mul_mem_radical_singleton r ha

theorem mem_radical_of_mem_radical_mul {R : Subalgebra vk.integer K} {m f : K} (r : K) (hr : r ∈ R) (h : f ∈ radical R {r * m}) : f ∈ radical R {m} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨s, hs⟩ := mem_span_singleton.1 hn
  exact ⟨hf, n, mem_span_singleton.2 ⟨s * ⟨r, hr⟩, by rw [← hs]; push_cast; ring⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryOrders

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryOrders
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) {f : K} (hf : IsUnitIn R f) : IsUnitIn ξ f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isPoint_of_mem {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := VarietyProperties.exists_isAffineChart_mem_spec hW hR
  exact ⟨A, hA, hRA⟩

section
variable {X : ModelSpace vk K} {π₀ : IdealSheaf vk K}

theorem isCoherentIdealSheaf_pullback (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodModel X π₀ W) : IsCoherentIdealSheaf W (pullback X π₀) :=
  (hI.pull_idl hG.1 (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hG.2.2.1) hG.2.2.2.1 hG.2.1).1

theorem pullback_subset (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodModel X π₀ W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    pullback X π₀ R ⊆ R :=
  ModelProperties.apply_subset (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hG.2.2.1) (isCoherentIdealSheaf_pullback hI hG) hR

theorem one_mem_monomials_pullback (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodModel X π₀ W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    (1 : K) ∈ monomials (pullback X π₀) R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset hI hG hR hf, 1, mem_span_singleton.2 ⟨⟨f, pullback_subset hI hG hR hf⟩, by simp⟩⟩⟩

theorem mem_monomials_pullback_of_le (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hG : IsGoodModel X π₀ W) {R ξ : Subalgebra vk.integer K} (hR : R ∈ W)
    (hξ : ξ ∈ W) (h : R ≤ ξ) {m : K} (hm : m ∈ monomials (pullback X π₀) R) : m ∈ monomials (pullback X π₀) ξ := by
  refine ⟨h hm.1, hm.2.1, ?_⟩
  rw [hI.gen hG.2.2.1 (isCoherentIdealSheaf_pullback hI hG) hR hξ h]
  exact span_subset_radical_singleton (h hm.1) (fun f hf => radical_subset_radical_of_le h (hm.2.2 hf))

end

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := mem_span_singleton.1 ha
  obtain ⟨s, hs⟩ := mem_span_singleton.1 hb
  exact ⟨hfR, a + b, mem_span_singleton.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem div_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R)
    (hd : m / m' ∈ R) : m / m' ∈ monomials π R := by
  refine ⟨hd, div_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  have h := hm.2.2 hf
  have e : m = m' * (m / m') := by field_simp [hm'.2.1]
  rw [e] at h
  exact mem_radical_of_mem_radical_mul m' hm'.1 h

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.BoundaryOrders
