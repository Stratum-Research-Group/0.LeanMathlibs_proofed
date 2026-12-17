import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeAlgebra
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isAlgebraic_of_adjoin_range_union_eq_top (i : K →ₐ[k] K') (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin i.fieldRange (Set.range v)) K' := by
  set S := i.fieldRange
  set A := Algebra.adjoin S (Set.range v)
  let B : Subalgebra k K' := A.restrictScalars k
  let F := (fractionSubalgebra B).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨i z, ?_, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩
      show i z ∈ A
      have : i z = algebraMap S K' ⟨i z, ⟨z, rfl⟩⟩ := rfl
      rw [this]
      exact A.algebraMap_mem _
    · exact ⟨v a, (Algebra.subset_adjoin ⟨a, rfl⟩ : v a ∈ A), 1, B.one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hgen] at hle
  constructor
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hle (IntermediateField.mem_top (x := x))
  refine ⟨Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at h1
    simp at h1
    exact hb0 (congrArg Subtype.val h1)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    show b * (a / b) - a = 0
    field_simp
    ring

theorem trdeg_eq_add_card_of_algebraicIndependent [Fintype ι] (i : K →ₐ[k] K') (v : ι → K')
    (hind : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    Algebra.trdeg k K' = Algebra.trdeg k K + (Fintype.card ι : Cardinal.{u}) := by
  set S := i.fieldRange
  have h1 := trdeg_add_eq k S (A := K')
  have h2 : Algebra.trdeg k S = Algebra.trdeg k K := (AlgEquiv.ofInjectiveField i).trdeg_eq.symm
  have hT : IsTranscendenceBasis S v :=
    hind.isTranscendenceBasis_iff_isAlgebraic.mpr (isAlgebraic_of_adjoin_range_union_eq_top i v hgen)
  have h3 := hT.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_id'] at h3
  rw [← h1, h2, ← h3]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
