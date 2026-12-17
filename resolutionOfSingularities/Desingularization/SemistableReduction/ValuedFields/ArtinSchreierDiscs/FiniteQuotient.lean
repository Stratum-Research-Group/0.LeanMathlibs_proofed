import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PointEvaluationIdeal
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

def basis (i : Fin d) : bounded (Fin j) P := ⟨bas i, ⟨1, hB.int i⟩⟩

lemma vanishingIdeal_ne_top {z : Fin j → P} (hz : IsInDomain z) : vanishingIdeal w z ≠ ⊤ := by
  intro h
  have hb : hB.basis ⟨0, hB.degree_pos⟩ ∈ vanishingIdeal w z := h ▸ Submodule.mem_top
  have := hB.evalHom_of_mem hz hb ⟨0, hB.degree_pos⟩
  simp only [basis] at this
  rw [hB.coeff_basis] at this
  simp only [if_true, eval_one] at this
  exact one_ne_zero this

lemma exists_decomposition {z : Fin j → P} (hz : IsInDomain z) (x : bounded (Fin j) P) :
    x - ∑ i, evalAt z (coeff hB (x : series j P) i) • hB.basis i ∈ vanishingIdeal w z := by
  have key : x - ∑ i, evalAt z (coeff hB (x : series j P) i) • hB.basis i =
      ∑ i, ((⟨subst w (coeff hB (x : series j P) i), hB.hasBoundedCoeffs_map (hB.coeff_bounded _ i)⟩ : bounded (Fin j) P) -
        algebraMap P _ (evalAt z (coeff hB (x : series j P) i))) * hB.basis i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_smul, Subalgebra.coe_algebraMap, algebraMap_powerSeries, basis, sub_mul,
      Finset.sum_sub_distrib, smul_eq_C_mul]
    rw [← hB.coeff_spec x.2]
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hB.sub_mem_vanishingIdeal hz (hB.coeff_bounded _ i))

lemma finite_quotient {z : Fin j → P} (hz : IsInDomain z) (J : Ideal (bounded (Fin j) P)) (hJ : vanishingIdeal w z ≤ J) :
    Module.Finite P (bounded (Fin j) P ⧸ J) := by
  classical
  refine ⟨⟨Finset.univ.image (fun i => Ideal.Quotient.mkₐ P J (hB.basis i)), ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk J x = Ideal.Quotient.mkₐ P J
      (∑ i, evalAt z (coeff hB (x : series j P) i) • hB.basis i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hJ (hB.exists_decomposition hz x)
  rw [hx, _root_.map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem exists_character [IsAlgClosed P] {z : Fin j → P} (hz : IsInDomain z) (M : Ideal (bounded (Fin j) P))
    [M.IsMaximal] (hIM : vanishingIdeal w z ≤ M) :
    ∃ χ : bounded (Fin j) P →ₐ[P] P, (∀ x, χ x = 0 ↔ x ∈ M) ∧
      ∀ (c : series j P) (hc : IsBounded c), χ ⟨subst w c, hB.hasBoundedCoeffs_map hc⟩ = evalAt z c := by
  let _ : Field (bounded (Fin j) P ⧸ M) := Ideal.Quotient.field M
  have := hB.finite_quotient hz M hIM
  have : Algebra.IsIntegral P (bounded (Fin j) P ⧸ M) := Algebra.IsIntegral.of_finite P _
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := P) (K := bounded (Fin j) P ⧸ M)
  let e := AlgEquiv.ofBijective (Algebra.ofId P (bounded (Fin j) P ⧸ M)) hbij
  have hχ0 : ∀ x, (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M)) x = 0 ↔ x ∈ M := fun x => by
    change e.symm.toRingEquiv (Ideal.Quotient.mk M x) = 0 ↔ x ∈ M
    rw [RingEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M), hχ0, fun c hc => ?_⟩
  have h := (hχ0 _).2 (hIM (hB.sub_mem_vanishingIdeal hz hc))
  rw [_root_.map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h
  exact h

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
