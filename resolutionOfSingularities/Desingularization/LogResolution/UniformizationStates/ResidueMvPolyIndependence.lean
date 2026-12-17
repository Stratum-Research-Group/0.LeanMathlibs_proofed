import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.UniformizationStates.SeparableRootInAdjoin
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def residueFamily (s : Fin e → Ω) : Fin e → residueField Ω := fun i => residue (s i)

def IsResidueMvPolyIndependent (K₀ : Subfield Ω) (s : Fin e → Ω) {f : ℕ} (b : Fin f → residueField Ω) : Prop :=
  ∀ P : Fin f → MvPolynomial (Fin e) (residueSubfield K₀),
    ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * b i = 0 → ∀ i, P i = 0

theorem aeval_C_inv_mul (c : K₀) (a : MvPolynomial (Fin e) K₀) :
    MvPolynomial.aeval s (MvPolynomial.C c⁻¹ * a) = ((c : Ω))⁻¹ * MvPolynomial.aeval s a := by
  rw [map_mul, MvPolynomial.aeval_C]; rfl

variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem norm_coeff_le_norm_sum_mul_aeval_of_isResidueMvPolyIndependent {f : ℕ} (y : Fin f → Ω) (hy1 : ∀ i, ‖y i‖ ≤ 1) (hb : IsResidueMvPolyIndependent K₀ s (fun i => residue (y i)))
    (a : Fin f → MvPolynomial (Fin e) K₀) (i : Fin f) (I : Fin e →₀ ℕ) :
    ‖(((a i).coeff I : K₀) : Ω)‖ ≤ ‖∑ j, y j * MvPolynomial.aeval s (a j)‖ := by
  classical
  set T := (Finset.univ : Finset (Fin f)).sigma (fun j => (a j).support)
  by_cases hT : T.Nonempty
  swap
  · have : ((a i).coeff I : K₀) = 0 := by
      by_contra h0
      exact hT ⟨⟨i, I⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 h0⟩⟩
    rw [this]; simp
  obtain ⟨⟨i0, I0⟩, hmem, hmax⟩ := T.exists_max_image (fun p => ‖(((a p.1).coeff p.2 : K₀) : Ω)‖) hT
  have hc0 : (a i0).coeff I0 ≠ 0 := MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
  set c := (a i0).coeff I0
  have hcΩ : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcn : 0 < ‖(c : Ω)‖ := norm_pos_iff.2 hcΩ
  have hle : ∀ j J, ‖(((a j).coeff J : K₀) : Ω)‖ ≤ ‖(c : Ω)‖ := by
    intro j J
    by_cases hJ : (a j).coeff J = 0
    · rw [hJ]; simp
    · exact hmax ⟨j, J⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hJ⟩)
  set a' : Fin f → MvPolynomial (Fin e) K₀ := fun j => MvPolynomial.C c⁻¹ * a j
  have hcoef : ∀ j J, (((a' j).coeff J : K₀) : Ω) = (c : Ω)⁻¹ * (((a j).coeff J : K₀) : Ω) := by
    intro j J; simp [a', MvPolynomial.coeff_C_mul]
  have ha'1 : ∀ j, NormCoeffLeOne K₀ (a' j) := by
    intro j J; rw [hcoef, norm_mul, norm_inv, inv_mul_le_iff₀ hcn, mul_one]; exact hle j J
  have hred0 : coeffReduction K₀ (a' i0) ≠ 0 := by
    intro h0
    have := congrArg (fun P => MvPolynomial.coeff I0 P) h0
    simp only [coeff_coeffReduction, MvPolynomial.coeff_zero_apply] at this
    have h1 : (((a' i0).coeff I0 : K₀) : Ω) = 1 := by rw [hcoef]; exact inv_mul_cancel₀ hcΩ
    have := congrArg Subtype.val this
    rw [coe_subfieldResidue K₀ (by rw [h1]; simp), h1, residue_one] at this
    exact one_ne_zero this
  set S := ∑ j, y j * MvPolynomial.aeval s (a' j)
  have hterm : ∀ j, ‖y j * MvPolynomial.aeval s (a' j)‖ ≤ 1 := fun j => by
    rw [norm_mul]; exact mul_le_one₀ (hy1 j) (norm_nonneg _) (norm_aeval_le_one K₀ hs1 (ha'1 j))
  have hS1 : ‖S‖ ≤ 1 := norm_sum_le_one _ _ fun j _ => hterm j
  have hresS : residue S = ∑ j, MvPolynomial.aeval (residueFamily s) (coeffReduction K₀ (a' j)) * residue (y j) := by
    rw [residue_sum _ _ fun j _ => hterm j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_mul (hy1 j) (norm_aeval_le_one K₀ hs1 (ha'1 j)), residue_aeval K₀ hs1 (ha'1 j), mul_comm]; rfl
  have hSn : ‖S‖ = 1 := by
    refine norm_eq_one_of_residue_ne_zero hS1 fun h0 => hred0 ?_
    rw [hresS] at h0
    exact hb _ h0 i0
  have hsum : ∑ j, y j * MvPolynomial.aeval s (a j) = (c : Ω) * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a', aeval_C_inv_mul]; field_simp
  rw [hsum, norm_mul, hSn, mul_one]; exact hle i I

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}
variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem linearIndependent_of_isResidueMvPolyIndependent {f : ℕ} (y : Fin f → Ω) (hy1 : ∀ i, ‖y i‖ ≤ 1) (hb : IsResidueMvPolyIndependent K₀ s (fun i => residue (y i))) :
    LinearIndependent (closureAdjoinRange K₀ s) y := by
  classical
  set Kc := closureAdjoinRange K₀ s
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push_neg at hne
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨i0, -, hmax⟩ := (Finset.univ : Finset (Fin f)).exists_max_image
    (fun i => ‖((g i : Kc) : Ω)‖) ⟨i1, Finset.mem_univ _⟩
  have hi1' : ((g i1 : Kc) : Ω) ≠ 0 := fun h => hi1 (Subtype.ext h)
  have hg0 : ((g i0 : Kc) : Ω) ≠ 0 := by
    intro h
    have := hmax i1 (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact hi1' (norm_le_zero_iff.1 this)
  set c : Fin f → Ω := fun i => ((g i : Kc) : Ω) / ((g i0 : Kc) : Ω)
  have hcK : ∀ i, c i ∈ Kc := fun i => Kc.div_mem (g i).2 (g i0).2
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    simp only [c]; rw [norm_div, div_le_one (norm_pos_iff.2 hg0)]; exact hmax i (Finset.mem_univ _)
  have hci0 : c i0 = 1 := div_self hg0
  have hsum : ∑ i, c i * y i = 0 := by
    have : ∑ i, c i * y i = ((g i0 : Kc) : Ω)⁻¹ * ∑ i, g i • y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]; rw [subfield_smul_eq_mul (K₀ := Kc)]; ring
    rw [this, hg, mul_zero]
  choose a h ha hh hhn hrel using fun i => exists_residue_mul_eq_of_mem_closureAdjoinRange hG hs1 (hcK i) (hc1 i)
  have hterm : ∀ i, ‖c i * y i‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hc1 i) (norm_nonneg _) (hy1 i)
  have hres0 : ∑ i, residue (c i) * residue (y i) = 0 := by
    have := congrArg residue hsum
    rw [residue_sum _ _ fun i _ => hterm i, residue_zero] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (residue_mul (hc1 i) (hy1 i)).symm
  set H := ∏ j, residue (MvPolynomial.aeval s (h j))
  set P : Fin f → MvPolynomial (Fin e) (residueSubfield K₀) :=
    fun i => coeffReduction K₀ (a i) * ∏ j ∈ Finset.univ.erase i, coeffReduction K₀ (h j)
  have haevP : ∀ i, MvPolynomial.aeval (residueFamily s) (P i) =
      residue (MvPolynomial.aeval s (a i)) * ∏ j ∈ Finset.univ.erase i, residue (MvPolynomial.aeval s (h j)) := by
    intro i
    simp only [P, map_mul, map_prod]
    rw [residue_aeval K₀ hs1 (ha i)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (residue_aeval K₀ hs1 (hh j)).symm
  have hkey : ∀ i, residue (c i) * H =
      residue (MvPolynomial.aeval s (a i)) * ∏ j ∈ Finset.univ.erase i, residue (MvPolynomial.aeval s (h j)) := by
    intro i
    rw [← hrel i, mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => residue (MvPolynomial.aeval s (h j)))
      (Finset.mem_univ i)]
  have hzero : ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * residue (y i) = 0 := by
    have : ∑ i, MvPolynomial.aeval (residueFamily s) (P i) * residue (y i) = H * ∑ i, residue (c i) * residue (y i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [haevP, ← hkey]; ring
    rw [this, hres0, mul_zero]
  have hP0 := hb P hzero i0
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => residue_ne_zero (hhn j)
  have : MvPolynomial.aeval (residueFamily s) (P i0) = H := by
    rw [haevP, ← hkey, hci0, residue_one, one_mul]
  rw [hP0, map_zero] at this
  exact hH this.symm

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
