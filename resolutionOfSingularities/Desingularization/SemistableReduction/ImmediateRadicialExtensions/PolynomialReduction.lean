import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthonormalOverSubfield
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (K₀ : Subfield Ω) {e : ℕ}

attribute [local instance] Classical.propDecidable

def HasCoeffsNormLeOne (a : MvPolynomial (Fin e) K₀) : Prop := ∀ I, ‖((a.coeff I : K₀) : Ω)‖ ≤ 1

noncomputable def subfieldResidue (c : K₀) : residueSubfield K₀ :=
  if h : ‖(c : Ω)‖ ≤ 1 then ⟨residue (c : Ω), residue_mem_residueSubfield c.2 h⟩ else 0

theorem coe_subfieldResidue {c : K₀} (h : ‖(c : Ω)‖ ≤ 1) : ((subfieldResidue K₀ c : residueSubfield K₀) : residueField Ω) = residue (c : Ω) := by
  simp [subfieldResidue, h]

theorem subfieldResidue_zero : subfieldResidue K₀ 0 = 0 := by
  apply Subtype.ext; rw [coe_subfieldResidue K₀ (by simp)]; simp [residue_zero]

noncomputable def reduction (a : MvPolynomial (Fin e) K₀) : MvPolynomial (Fin e) (residueSubfield K₀) :=
  ∑ I ∈ a.support, monomial I (subfieldResidue K₀ (a.coeff I))

theorem coeff_reduction (a : MvPolynomial (Fin e) K₀) (I : Fin e →₀ ℕ) :
    (reduction K₀ a).coeff I = subfieldResidue K₀ (a.coeff I) := by
  classical
  rw [reduction, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, subfieldResidue_zero]

theorem totalDegree_le_of_coeff_eq_zero_imp {R S : Type*} [CommSemiring R] [CommSemiring S]
    (a : MvPolynomial (Fin e) R) (b : MvPolynomial (Fin e) S)
    (h : ∀ I, a.coeff I = 0 → b.coeff I = 0) : b.totalDegree ≤ a.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro I hI
  rw [mem_support_iff] at hI ⊢
  exact fun h0 => hI (h I h0)

theorem totalDegree_reduction_le (a : MvPolynomial (Fin e) K₀) : (reduction K₀ a).totalDegree ≤ a.totalDegree :=
  totalDegree_le_of_coeff_eq_zero_imp a _ (fun I h => by rw [coeff_reduction, h, subfieldResidue_zero])

theorem norm_prod_pow_le_one {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (I : Fin e →₀ ℕ) :
    ‖I.prod fun i k => s i ^ k‖ ≤ 1 := by
  unfold Finsupp.prod
  exact norm_prod_le_one _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)

theorem aeval_eq_sum_coeff_mul_prod (s : Fin e → Ω) (a : MvPolynomial (Fin e) K₀) :
    aeval s a = ∑ I ∈ a.support, ((a.coeff I : K₀) : Ω) * I.prod fun i k => s i ^ k := by
  conv_lhs => rw [a.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aeval_monomial]; rfl

theorem norm_aeval_le_one_of_hasCoeffsNormLeOne {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) {a : MvPolynomial (Fin e) K₀}
    (ha : HasCoeffsNormLeOne K₀ a) : ‖aeval s a‖ ≤ 1 := by
  rw [aeval_eq_sum_coeff_mul_prod]
  refine norm_sum_le_one _ _ fun I _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (ha I) (norm_nonneg _) (norm_prod_pow_le_one hs I)

theorem residue_aeval {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) {a : MvPolynomial (Fin e) K₀}
    (ha : HasCoeffsNormLeOne K₀ a) : residue (aeval s a) = aeval (fun i => residue (s i)) (reduction K₀ a) := by
  classical
  have hred : reduction K₀ a = ∑ I ∈ a.support, monomial I (subfieldResidue K₀ (a.coeff I)) := rfl
  rw [aeval_eq_sum_coeff_mul_prod, residue_sum _ _ fun I _ => by
      rw [norm_mul]; exact mul_le_one₀ (ha I) (norm_nonneg _) (norm_prod_pow_le_one hs I),
    hred, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aeval_monomial, residue_mul (ha I) (norm_prod_pow_le_one hs I)]
  congr 1
  · exact (coe_subfieldResidue K₀ (ha I)).symm
  · unfold Finsupp.prod
    rw [residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)]
    exact Finset.prod_congr rfl fun i _ => residue_pow (hs i) _

noncomputable def liftResidue (z : residueSubfield K₀) : K₀ :=
  if h : z = 0 then 0 else ⟨(z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose,
    (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose_spec.1⟩

theorem liftResidue_spec (z : residueSubfield K₀) : ‖((liftResidue K₀ z : K₀) : Ω)‖ ≤ 1 ∧
    subfieldResidue K₀ (liftResidue K₀ z) = z ∧ (z ≠ 0 → ‖((liftResidue K₀ z : K₀) : Ω)‖ = 1) := by
  by_cases h : z = 0
  · subst h; simp [liftResidue, subfieldResidue_zero]
  · have hs := (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose_spec
    have e1 : ((liftResidue K₀ z : K₀) : Ω) = (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose := by
      simp [liftResidue, h]
    refine ⟨by rw [e1]; exact hs.2.1, Subtype.ext ?_, fun _ => ?_⟩
    · rw [coe_subfieldResidue K₀ (by rw [e1]; exact hs.2.1), e1, hs.2.2]
    · rw [e1]; refine norm_eq_one_of_residue_ne_zero hs.2.1 ?_
      rw [hs.2.2]; intro h0; exact h (Subtype.ext h0)

theorem liftResidue_zero : liftResidue K₀ 0 = 0 := by simp [liftResidue]

noncomputable def liftPolynomial (P : MvPolynomial (Fin e) (residueSubfield K₀)) : MvPolynomial (Fin e) K₀ :=
  ∑ I ∈ P.support, monomial I (liftResidue K₀ (P.coeff I))

theorem coeff_liftPolynomial (P : MvPolynomial (Fin e) (residueSubfield K₀)) (I : Fin e →₀ ℕ) :
    (liftPolynomial K₀ P).coeff I = liftResidue K₀ (P.coeff I) := by
  classical
  rw [liftPolynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftResidue_zero]

theorem liftPolynomial_spec (P : MvPolynomial (Fin e) (residueSubfield K₀)) :
    HasCoeffsNormLeOne K₀ (liftPolynomial K₀ P) ∧ reduction K₀ (liftPolynomial K₀ P) = P ∧
      ∀ I, P.coeff I ≠ 0 → ‖(((liftPolynomial K₀ P).coeff I : K₀) : Ω)‖ = 1 := by
  refine ⟨fun I => ?_, ?_, fun I hI => ?_⟩
  · rw [coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).1
  · exact MvPolynomial.ext _ _ fun I => by rw [coeff_reduction, coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).2.1
  · rw [coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).2.2 hI

theorem eq_zero_of_aeval_residue_eq_zero {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (hG : ∀ (a : MvPolynomial (Fin e) K₀) I, ‖((a.coeff I : K₀) : Ω)‖ ≤ ‖aeval s a‖)
    (P : MvPolynomial (Fin e) (residueSubfield K₀)) (hP : aeval (fun i => residue (s i)) P = 0) : P = 0 := by
  obtain ⟨h1, h2, h3⟩ := liftPolynomial_spec K₀ P
  have hr := residue_aeval K₀ hs h1
  rw [h2, hP] at hr
  have hlt : ‖aeval s (liftPolynomial K₀ P)‖ < 1 := (residue_eq_zero_iff (norm_aeval_le_one_of_hasCoeffsNormLeOne K₀ hs h1)).1 hr
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [MvPolynomial.coeff_zero_apply]
  by_contra hI
  have := h3 I hI
  have := hG (liftPolynomial K₀ P) I
  linarith

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
