import Desingularization.SemistableReduction.PthRootSeries.FiberIdeal
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasisOverSubst
variable (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

def boundedBasis (i : Fin d) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨bas i, ⟨1, hB.int i⟩⟩

lemma fiberIdeal_ne_top {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : fiberIdeal w z ≠ ⊤ := by
  intro h
  have hb : hB.boundedBasis ⟨0, hB.card_pos⟩ ∈ fiberIdeal w z := h ▸ Submodule.mem_top
  have := hB.evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal hz hb ⟨0, hB.card_pos⟩
  simp only [boundedBasis] at this
  rw [hB.basisCoeffs_basis] at this
  simp only [if_true, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one] at this
  exact one_ne_zero this

lemma sub_sum_evalTsum_smul_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    x - ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.boundedBasis i ∈ fiberIdeal w z := by
  have key : x - ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.boundedBasis i =
      ∑ i, ((⟨subst w (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i), hB.isBounded_subst (hB.isBounded_basisCoeffs _ i)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) -
        algebraMap P _ (Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i))) * hB.boundedBasis i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, boundedBasis, sub_mul,
      Finset.sum_sub_distrib, smul_eq_C_mul]
    rw [← hB.eq_sum_basisCoeffs x.2]
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hB.subst_sub_evalTsum_mem_fiberIdeal hz (hB.isBounded_basisCoeffs _ i))

lemma finite_quotient_of_fiberIdeal_le {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (J : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) (hJ : fiberIdeal w z ≤ J) :
    Module.Finite P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ J) := by
  classical
  refine ⟨⟨Finset.univ.image (fun i => Ideal.Quotient.mkₐ P J (hB.boundedBasis i)), ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk J x = Ideal.Quotient.mkₐ P J
      (∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.boundedBasis i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hJ (hB.sub_sum_evalTsum_smul_mem_fiberIdeal hz x)
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem exists_algHom_eq_evalTsum_subst_of_fiberIdeal_le [IsAlgClosed P] {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (M : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
    [M.IsMaximal] (hIM : fiberIdeal w z ≤ M) :
    ∃ χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P, (∀ x, χ x = 0 ↔ x ∈ M) ∧
      ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.isBounded_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c := by
  let _ : Field (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M) := Ideal.Quotient.field M
  have := hB.finite_quotient_of_fiberIdeal_le hz M hIM
  have : Algebra.IsIntegral P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M) := Algebra.IsIntegral.of_finite P _
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := P) (K := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M)
  let e := AlgEquiv.ofBijective (Algebra.ofId P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M)) hbij
  have hχ0 : ∀ x, (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M)) x = 0 ↔ x ∈ M := fun x => by
    change e.symm.toRingEquiv (Ideal.Quotient.mk M x) = 0 ↔ x ∈ M
    rw [RingEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M), hχ0, fun c hc => ?_⟩
  have h := (hχ0 _).2 (hIM (hB.subst_sub_evalTsum_mem_fiberIdeal hz hc))
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h
  exact h

end IsOrthonormalBasisOverSubst
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
