import Mathlib
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField

universe u

open IntermediateField

section

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra k O]

theorem exists_finset_adjoin_eq_top_fractionRing (hE : Algebra.EssFiniteType k O) :
    ∃ s : Finset (FractionRing O),
      (⊤ : IntermediateField k (FractionRing O)) = IntermediateField.adjoin k (s : Set _) := by
  have : Algebra.EssFiniteType O (FractionRing O) := .of_isLocalization _ (nonZeroDivisors O)
  have : Algebra.EssFiniteType k (FractionRing O) := .comp k O _
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k (FractionRing O)
  exact ⟨s, hs.symm⟩

theorem trdeg_fractionRing_eq_one (hE : Algebra.EssFiniteType k O)
    (hsurj : Function.Surjective (algebraMap k (IsLocalRing.ResidueField O))) :
    Algebra.trdeg k (FractionRing O) = 1 := by
  obtain ⟨A, S, hA, hloc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k O).mp hE
  set q : Ideal A := (IsLocalRing.maximalIdeal O).comap (algebraMap A O) with hqdef
  have hqp : q.IsPrime := Ideal.comap_isPrime _ _
  have hh : (q.height : WithBot ℕ∞) = 1 := by
    have h1 := IsLocalization.height_under S (IsLocalRing.maximalIdeal O)
    have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h2
    rw [← h2]
    exact_mod_cast h1
  have hnt : Nontrivial (A ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hqp.ne_top
  have hbij : Function.Bijective (algebraMap k (A ⧸ q)) := by
    refine ⟨(algebraMap k (A ⧸ q)).injective, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue O (a : O))
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply k A (A ⧸ q), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq]
    show (algebraMap A O) (algebraMap k A c - a) ∈ IsLocalRing.maximalIdeal O
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_sub, ← IsScalarTower.algebraMap_apply]
    have hc' : IsLocalRing.residue O (algebraMap k O c) = IsLocalRing.residue O (a : O) := by
      rw [← hc, IsScalarTower.algebraMap_apply k O (IsLocalRing.ResidueField O)]; rfl
    show _ - IsLocalRing.residue O (a : O) = 0
    rw [hc', sub_self]
  have hq0 : ringKrullDim (A ⧸ q) = 0 := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hbij)]
    exact ringKrullDim_eq_zero_of_field k
  obtain ⟨s, hsd, hst⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  have hf := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hh, hq0, add_zero] at hf
  have hs1 : s = 1 := by exact_mod_cast hf.symm
  subst hs1
  have halg : Algebra.IsAlgebraic A O := IsLocalization.isAlgebraic O S
  have h0 : Algebra.trdeg A O = 0 := trdeg_eq_zero_iff.mpr halg
  have hadd := trdeg_add_eq k A (A := O)
  rw [h0, add_zero, hst] at hadd
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, ← hadd]
  simp

theorem isAlgebraic_adjoin_irreducible_fractionRing (hE : Algebra.EssFiniteType k O)
    (hsurj : Function.Surjective (algebraMap k (IsLocalRing.ResidueField O)))
    (ϖ : O) (hϖ : Irreducible ϖ) :
    ∀ x : FractionRing O,
      IsAlgebraic (IntermediateField.adjoin k {algebraMap O (FractionRing O) ϖ}) x := by
  have htO : Transcendental k ϖ := fun halg => hϖ.not_isUnit (halg.isIntegral.isUnit hϖ.ne_zero)
  have ht : Transcendental k (algebraMap O (FractionRing O) ϖ) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective O (FractionRing O))).mpr htO
  have hind : AlgebraicIndependent k (fun _ : PUnit.{u+1} => algebraMap O (FractionRing O) ϖ) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hle : Algebra.trdeg k (FractionRing O) ≤ Cardinal.mk PUnit.{u+1} := by
    rw [trdeg_fractionRing_eq_one hE hsurj, Cardinal.mk_punit]
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite hle
  have hal := hb.isAlgebraic_field
  rw [Set.range_const] at hal
  intro x
  exact hal.isAlgebraic x

end

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
