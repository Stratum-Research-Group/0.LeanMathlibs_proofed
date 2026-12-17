import Desingularization.OrthogonalPBasis.OrthogonalPowExpansion
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PBasisResidueLift

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mem_valuationSubring_iff_norm_le_one {x : E} : x ∈ (NormedField.valuation (K := E)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := E)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have ha1 : ‖(a : E)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.mp a.2
  constructor
  · intro hnu
    by_contra hge
    have h1 : ‖(a : E)‖ = 1 := le_antisymm ha1 (not_lt.mp hge)
    have h0 : (a : E) ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    apply hnu
    refine IsUnit.of_mul_eq_one (a := a) ⟨(a : E)⁻¹, mem_valuationSubring_iff_norm_le_one.mpr (by rw [norm_inv, h1, inv_one])⟩ ?_
    exact Subtype.ext (by simp [mul_inv_cancel₀ h0])
  · intro hlt hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have e := congrArg (fun t : (NormedField.valuation (K := E)).valuationSubring => ‖(t : E)‖) hb
    push_cast at e
    rw [norm_mul, norm_one] at e
    have hb1 : ‖(b : E)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.mp b.2
    have : ‖(a : E)‖ * ‖(b : E)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb1) hlt
    linarith

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

theorem isPBasis_of_residue_eq (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → E) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (zb : σ → Desingularization.NonarchimedeanAnalysis.NormResidueField E) (hl : ∀ s, ∃ a : (NormedField.valuation (K := E)).valuationSubring,
      (a : E) = z s ∧ IsLocalRing.residue _ a = zb s) : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsPBasis p zb := by
  choose w hw1 hw2 using hl
  have key : ∀ c : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring,
      IsLocalRing.residue _ (∑ I, (∏ m, w m ^ (I m : ℕ)) * c I ^ p) =
        ∑ I, (∏ m, zb m ^ (I m : ℕ)) * IsLocalRing.residue _ (c I) ^ p := by
    intro c
    simp [map_sum, map_mul, map_prod, map_pow, hw2]
  have coe_key : ∀ c : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring,
      (((∑ I, (∏ m, w m ^ (I m : ℕ)) * c I ^ p :
        (NormedField.valuation (K := E)).valuationSubring)) : E) =
        ∑ I, (∏ m, z m ^ (I m : ℕ)) * (c I : E) ^ p := by
    intro c
    push_cast
    simp [hw1]
  intro x
  obtain ⟨a0, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨c, hc⟩ := hz.1 (a0 : E)
  have hcn : ∀ I, ‖c I‖ ≤ 1 := fun I => by
    have h := (hz.2 c I).1
    rw [← hc] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp (h.trans (mem_valuationSubring_iff_norm_le_one.mp a0.2))
  let c' : (σ → Fin p) → (NormedField.valuation (K := E)).valuationSubring :=
    fun I => ⟨c I, mem_valuationSubring_iff_norm_le_one.mpr (hcn I)⟩
  have ha0 : a0 = ∑ I, (∏ m, w m ^ (I m : ℕ)) * c' I ^ p :=
    Subtype.ext (by rw [coe_key]; exact hc)
  refine ⟨fun I => IsLocalRing.residue _ (c' I), by rw [ha0, key], ?_⟩
  intro b hb
  choose b' hb' using fun I => IsLocalRing.residue_surjective (b I)
  have hdiff : IsLocalRing.residue _ ((∑ I, (∏ m, w m ^ (I m : ℕ)) * b' I ^ p) - a0) = 0 := by
    rw [map_sub, key]
    simp only [hb']
    rw [← hb, sub_self]
  rw [residue_eq_zero_iff_norm_lt_one] at hdiff
  have e := Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.sum_basisMonomial_mul_sub_pow (p := p) (k := 1) z (fun I => (b' I : E)) (fun I => (c' I : E))
  simp only [pow_one, Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.basisMonomial] at e
  have hd : ‖∑ I, (∏ m, z m ^ (I m : ℕ)) * ((b' I : E) - (c' I : E)) ^ p‖ < 1 := by
    rw [e, ← coe_key, ← coe_key, ← ha0]
    push_cast at hdiff ⊢
    exact hdiff
  funext I
  have h2 := lt_of_le_of_lt (hz.2 (fun I => (b' I : E) - (c' I : E)) I).1 hd
  rw [pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero] at h2
  have h3 : IsLocalRing.residue _ (b' I - c' I) = 0 := by
    rw [residue_eq_zero_iff_norm_lt_one]
    push_cast
    exact h2
  rw [map_sub, sub_eq_zero, hb'] at h3
  exact h3

end

end Desingularization.SemistableReduction.AdditivePolynomials.PBasisResidueLift
