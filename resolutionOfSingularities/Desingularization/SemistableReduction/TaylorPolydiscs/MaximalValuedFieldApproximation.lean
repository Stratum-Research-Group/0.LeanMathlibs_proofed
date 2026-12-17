import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.SubstitutionApproximation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion

section
variable {P E : Type u} [Field P] [Field E] [Algebra P E] {m : ℕ}

lemma isAlgebraic_algebraAdjoin_of_isAlgebraic_fieldAdjoin {S : Set E} (h : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P S) x) :
    Algebra.IsAlgebraic (Algebra.adjoin P S) E := by
  let adjoinAlg := Algebra.adjoin P S
  let K0 := IntermediateField.adjoin P S
  let _ : Algebra adjoinAlg K0 :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin P S)).toRingHom.toAlgebra
  have _ : IsScalarTower adjoinAlg K0 E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic adjoinAlg K0 := ⟨fun x => by
    obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
    rcases eq_or_ne s 0 with h0 | h0
    · have : x = 0 := Subtype.ext (by rw [hx, h0, div_zero]; rfl)
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨s, hs⟩ : adjoinAlg) * Polynomial.X - Polynomial.C (⟨r, hr⟩ : adjoinAlg), ?_, ?_⟩
      · intro hp
        have := congrArg (fun q => Polynomial.coeff q 1) hp
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          if_pos, Polynomial.coeff_zero] at this
        simp at this
        exact h0 (congrArg Subtype.val this)
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
          sub_eq_zero]
        apply Subtype.ext
        show s * (x : E) = r
        rw [hx, mul_div_cancel₀ _ h0]⟩
  have _ : Algebra.IsAlgebraic K0 E := ⟨h⟩
  exact Algebra.IsAlgebraic.trans adjoinAlg K0 E

lemma isAlgebraic_adjoin_of_algebraicIndependent {w z : Fin m → E}
    (hw : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range w)) x)
    (hz : AlgebraicIndependent P z) (x : E) :
    IsAlgebraic (IntermediateField.adjoin P (Set.range z)) x := by
  have _ := isAlgebraic_algebraAdjoin_of_isAlgebraic_fieldAdjoin hw
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk P (Set.range w)
  have h2 := (Cardinal.lift_le.{0}.2 h1).trans (Cardinal.mk_range_le_lift (f := w))
  have hb := hz.isTranscendenceBasis_of_lift_trdeg_le_of_finite h2
  have _ := hb.isAlgebraic_field
  exact Algebra.IsAlgebraic.isAlgebraic x

end

section
variable {P E : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedAlgebra P E] {m : ℕ}

lemma norm_eq_of_norm_sub_lt {b b' : E} (h : ‖b - b'‖ < ‖b‖) : ‖b'‖ = ‖b‖ := by
  have e1 : ‖b'‖ ≤ max ‖b‖ ‖b - b'‖ := by
    have := IsUltrametricDist.norm_add_le_max b (b' - b)
    rwa [add_sub_cancel, norm_sub_rev] at this
  have e2 : ‖b‖ ≤ max ‖b'‖ ‖b - b'‖ := by
    have := IsUltrametricDist.norm_add_le_max b' (b - b')
    rwa [add_sub_cancel] at this
  rcases le_max_iff.1 e2 with h2 | h2
  · exact le_antisymm (e1.trans (max_le le_rfl h.le)) h2
  · linarith

lemma exists_mem_adjoin_norm_sub_lt_of_forall_eq_div (R : Subalgebra P E) (z : Fin m → E)
    (hR : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ‖x‖)
    (hq : ∀ x : E, ∃ a ∈ R, ∃ b ∈ R, x = a / b) (x : E) (hx : x ≠ 0) :
    ∃ c ∈ IntermediateField.adjoin P (Set.range z), ‖x - c‖ < ‖x‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hq x
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨A, hA⟩ := hR a ha ha0
  obtain ⟨Bp, hB⟩ := hR b hb hb0
  set a' := MvPolynomial.aeval z A
  set b' := MvPolynomial.aeval z Bp
  have hb'n : ‖b'‖ = ‖b‖ := norm_eq_of_norm_sub_lt hB
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hb'0 : b' ≠ 0 := by
    intro h; rw [h, norm_zero] at hb'n; linarith
  have mem : ∀ G : MvPolynomial (Fin m) P,
      MvPolynomial.aeval z G ∈ IntermediateField.adjoin P (Set.range z) := fun G =>
    IntermediateField.algebra_adjoin_le_adjoin P _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩)
  refine ⟨a' / b', div_mem (mem A) (mem Bp), ?_⟩
  have e : a / b - a' / b' = (a * (b' - b) + (a - a') * b) / (b * b') := by
    field_simp; ring
  rw [e, norm_div, norm_mul, hb'n, norm_div]
  have hN : ‖a * (b' - b) + (a - a') * b‖ < ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_sub_rev]; exact mul_lt_mul_of_pos_left hB (norm_pos_iff.2 ha0)
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right hA hbpos
  rw [div_lt_div_iff₀ (mul_pos hbpos hbpos) hbpos]
  nlinarith

lemma exists_polynomial_approx_of_isMaximalValuedField {p : ℕ} (hS : AlgebraicImmediateMemClosureOfMaximal.{u} p) (hP3 : MemClosurePolynomialsOfLeadingForms.{u}) [CharP P p] (hM : IsMaximalValuedField P)
    (R : Subalgebra P E) (z : Fin m → E) (hzR : ∀ a, z a ∈ R) (hz1 : ∀ a, ‖z a‖ ≤ 1)
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval z G‖)
    (hR : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ‖x‖)
    (hq : ∀ x : E, ∃ a ∈ R, ∃ b ∈ R, x = a / b)
    (halg : ∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range z)) x) :
    ∀ x ∈ R, ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z G‖ < ε :=
  fun x hx => hP3 P E m z R (fun a => ⟨hz1 a, hzR a⟩) hM.onto hg hR x hx
    (hS P E m z hM hz1 hg halg (exists_mem_adjoin_norm_sub_lt_of_forall_eq_div R z hR hq) x)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion
