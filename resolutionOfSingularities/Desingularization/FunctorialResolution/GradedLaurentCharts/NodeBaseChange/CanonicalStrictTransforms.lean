import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_strictTransformSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ X) (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) : x * s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G := by
  obtain ⟨hsX, N, y, hy, he⟩ := hs
  refine ⟨X.mul_mem hx hsX, N, x * y, ?_, by rw [mul_assoc, he]⟩
  have h := Submodule.smul_mem _ (⟨x, hx⟩ : X) hy
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_span {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ R) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) (D : Fin r) :
    ∀ y ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}, ∀ c : ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c y ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X} := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem g hg =>
    intro c
    have hgR : g ∈ R := hGR hg.1
    have hgI : (⟨g, hgR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G := Ideal.subset_span hg.1
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component g, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_homogeneous D c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n g)]
    split_ifs
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hRX G _ (hG _ hgI n (hR g hgR n))
    · exact Submodule.zero_mem _
  | zero =>
    intro c
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    intro c
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add]
    exact Submodule.add_mem _ (ha c) (hb c)
  | smul x a _ ha =>
    intro c
    rw [Subalgebra.smul_def, smul_eq_mul, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Finset.sum_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D c a (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _), mul_comm]
    have h := Submodule.smul_mem _ (⟨_, hX _ x.2 n⟩ : X) (ha (c - n D))
    rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_strictTransformSet {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ R) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) {a : K} {μ : Fin r → ℤ} (D : Fin r)
    {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G := by
  obtain ⟨hsX, N, y, hy, he⟩ := hs
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hX D 0 hsX, N, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D ((N : ℤ) * μ D) y, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_span hRX hX hR hGR hG D y hy _, ?_⟩
  rw [← he, single_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_single]
  congr 2
  simp

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := {z | ∃ β ∈ X, z = β * f}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_multiples {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {f x s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ X) (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X f) :
    x * s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X f := by
  obtain ⟨β, hβ, rfl⟩ := hs
  exact ⟨x * β, X.mul_mem hx hβ, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_multiples {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (D : Fin r) {a : K} {μ : Fin r → ℤ}
    {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X (single μ a)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X (single μ a) := by
  obtain ⟨β, hβ, rfl⟩ := hs
  exact ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hX D _ hβ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_single D 0 β μ a⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_of_mem_multiples {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ X) {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X f) (hW : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {f} := by
  obtain ⟨β, hβ, rfl⟩ := hs
  refine ⟨(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X _).2 ⟨X.mul_mem hβ hf, hW⟩, X.mul_mem hβ hf, ?_⟩
  have e : (⟨β * f, X.mul_mem hβ hf⟩ : X) = ⟨β, hβ⟩ * ⟨f, hf⟩ := rfl
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_multiples_of_mem_contraction {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {f}) : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X f := by
  obtain ⟨-, hsX, hI⟩ := hs
  have h : s ∈ Submodule.span X {w | w ∈ ({f} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ w ∈ X} :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span (le_refl X) {f} _ hI
  clear hI hsX
  induction h using Submodule.span_induction with
  | mem y hy => exact ⟨1, X.one_mem, by rw [one_mul]; exact hy.1⟩
  | zero => exact ⟨0, X.zero_mem, by rw [zero_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨β1, h1, rfl⟩ := ha
    obtain ⟨β2, h2, rfl⟩ := hb
    exact ⟨β1 + β2, X.add_mem h1 h2, by ring⟩
  | smul x a _ ha =>
    obtain ⟨β, hβ, rfl⟩ := ha
    exact ⟨x * β, X.mul_mem x.2 hβ, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) (hW : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) :=
  ⟨(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X _).2 ⟨hs.1, hW⟩, hs.1, Ideal.subset_span hs⟩

end

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_span {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ : K →+* K'} {B : Set K'} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G ∧ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X} := by
  induction hy using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span ⟨⟨g, hg.1, rfl⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hg.2⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul x a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have h := Submodule.smul_mem _ (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) ha
    rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_contraction_strictTransform {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ : K →+* K'} {B : Set K'} {D : Fin r} {a : K} {μ : Fin r → ℤ}
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hf : single μ a ∈ X) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (φ a) μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G)) := by
  obtain ⟨hy0, hyX, hyI⟩ := hy
  have hy0' := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy0
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet hf G _ hyI
  have hst : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (φ a) μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G) :=
    ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hyX, N, _, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_span hN, by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, ← map_pow, ← map_mul]⟩
  exact ⟨(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hyX, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra φ D hy0'.2⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hyX, Ideal.subset_span hst⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_contraction_single {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ : K →+* K'} {B : Set K'} {D : Fin r} {a : K} {μ : Fin r → ℤ}
    (hf : single μ a ∈ X) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {single μ a}) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) {single μ (φ a)} := by
  have hy0' := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy.1
  obtain ⟨β, hβ, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_multiples_of_mem_contraction hy
  have hm : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (single μ (φ a)) :=
    ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ β, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hβ, by rw [he, map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]⟩
  have hf' : (single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_of_mem_multiples hf' hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra φ D hy0'.2)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
