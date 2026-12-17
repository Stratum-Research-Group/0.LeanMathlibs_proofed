import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.RadicalAndReduced
open scoped TensorProduct

section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.isReduced_of_formallyUnramified_of_isDomain (A T : Type u) [CommRing A] [IsDomain A] [CommRing T] [Algebra A T]
    [Module.Flat A T] [Algebra.FormallyUnramified A T] [Algebra.EssFiniteType A T] : IsReduced T := by
  let K := FractionRing A
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := T)) := by
    have h1 : Function.Injective ((Algebra.ofId A K).toLinearMap.rTensor T) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective A K)
    have h2 : ⇑(Algebra.TensorProduct.includeRight (R := A) (A := K) (B := T)) =
        ((Algebra.ofId A K).toLinearMap.rTensor T) ∘ (TensorProduct.lid A T).symm := by
      ext x
      simp [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one]
    rw [h2]
    exact h1.comp (TensorProduct.lid A T).symm.injective
  have : IsReduced (K ⊗[A] T) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective _ hinj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.isRadical_map_of_isPrime {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Module.Flat O O']
    [Algebra.FormallyUnramified O O'] [Algebra.EssFiniteType O O'] (q : Ideal O) [q.IsPrime] :
    (q.map (algebraMap O O')).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  have : Module.Flat (O ⧸ q) (O' ⧸ q.map (algebraMap O O')) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor O' q).toLinearEquiv
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.isReduced_of_formallyUnramified_of_isDomain (O ⧸ q) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.eq_bot_of_lt_span_singleton {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hxm : x ∈ maximalIdeal R) (P : Ideal R) [hP : P.IsPrime] (h : P < Ideal.span {x}) : P = ⊥ := by
  have hx : x ∉ P := fun hx => h.not_ge (by rwa [Ideal.span_le, Set.singleton_subset_iff])
  have hle : P ≤ maximalIdeal R • P := by
    intro y hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (h.le hy)
    have hz : z ∈ P := (hP.mem_or_mem hy).resolve_right hx
    rw [mul_comm]
    exact Submodule.smul_mem_smul hxm hz
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) P (IsNoetherian.noetherian P) hle
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.exists_mem_eq_mul_unit {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (I : Ideal O) (x : O') (hx : x ≠ 0) (h : I.map (algebraMap O O') = Ideal.span {x}) :
    ∃ f ∈ I, ∃ w : O', IsUnit w ∧ algebraMap O O' f = x * w := by
  by_contra hall
  push Not at hall
  let J : Ideal O' := Ideal.span {a | ∃ f ∈ I, algebraMap O O' f = x * a}
  have hJ : J ≤ maximalIdeal O' := by
    rw [Ideal.span_le]
    rintro a ⟨f, hf, hfa⟩
    by_contra ha
    exact hall f hf a (IsLocalRing.notMem_maximalIdeal.mp ha) hfa
  have hmap : I.map (algebraMap O O') ≤ J * Ideal.span {x} := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hmem : algebraMap O O' f ∈ Ideal.span {x} := h ▸ Ideal.mem_map_of_mem _ hf
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    exact Ideal.mem_mul_span_singleton.mpr ⟨a, Ideal.subset_span ⟨f, hf, by rw [← ha, mul_comm]⟩, ha⟩
  have hxx : x ∈ J * Ideal.span {x} := hmap (h ▸ Ideal.mem_span_singleton_self x)
  obtain ⟨j, hj, hjx⟩ := Ideal.mem_mul_span_singleton.mp hxx
  have hu : IsUnit (1 - j) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits j (hJ hj)
  apply hx
  have h0 : (1 - j) * x = 0 := by rw [sub_mul, one_mul, hjx, sub_self]
  exact (hu.mul_right_eq_zero).mp h0

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.RadicalAndReduced
