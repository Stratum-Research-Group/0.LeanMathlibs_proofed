import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparableGenerator
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
open Polynomial

section
variable {P : Type u} [Field P]

theorem isSeparable_of_linearIndependent_frobenius (B : Subfield P) {m : ℕ} (y : Fin m → P) (E : IntermediateField B P)
    (hEa : E ≤ algebraicClosure B P) (hya : AlgebraicIndependent (algebraicClosure B P) y)
    (G : Subfield P) (hBaG : ∀ x ∈ algebraicClosure B P, x ∈ G)
    (hEG : ∀ x ∈ IntermediateField.adjoin E (Set.range y), x ∈ G)
    (t : P) (D : ℕ)
    (hD : ∀ c : Fin D → P, (∀ r, c r ∈ G) → ∑ r, c r * t ^ (r : ℕ) = 0 → ∀ r, c r = 0)
    {q : ℕ} (x : Fin q → P)
    (hx : ∀ i, ∃ e : Fin D → P, (∀ r, e r ∈ IntermediateField.adjoin E (Set.range y)) ∧
      x i = ∑ r, e r * t ^ (r : ℕ))
    (hind : ∀ c : Fin q → P, (∀ i, c i ∈ E) → ∑ i, c i * x i = 0 → ∀ i, c i = 0) :
    ∀ a : Fin q → P, (∀ i, a i ∈ algebraicClosure B P) → ∑ i, a i * x i = 0 → ∀ i, a i = 0 := by
  classical
  choose e he hxe using hx
  obtain ⟨U, W, hW, hUW⟩ := exists_common_denominator (E := E) y (fun ir : Fin q × Fin D => e ir.1 ir.2)
    (fun ir => he ir.1 ir.2)
  have key : ∀ c : Fin q → P, ∑ i, c i * x i = ∑ r, (∑ i, c i * e i r) * t ^ (r : ℕ) := by
    intro c
    simp_rw [hxe, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have evE : ∀ (d : Fin q → P) (hd : ∀ i, d i ∈ E) (r : Fin D),
      MvPolynomial.aeval y (∑ i, MvPolynomial.C (⟨d i, hd i⟩ : E) * U (i, r)) =
        (∑ i, d i * e i r) * MvPolynomial.aeval y W := by
    intro d hd r
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hUW (i, r)]; rfl
  intro a ha hsum
  have s1 : ∀ r, ∑ i, a i * e i r = 0 := by
    refine hD _ (fun r => G.sum_mem fun i _ => G.mul_mem (hBaG _ (ha i)) (hEG _ (he i r))) ?_
    rw [← key]; exact hsum
  let Ba := algebraicClosure B P
  let φ : E →+* Ba := (IntermediateField.inclusion hEa).toRingHom
  have s3 : ∀ r α, ∑ i, a i * (((U (i, r)).coeff α : E) : P) = 0 := by
    intro r α
    let Q : MvPolynomial (Fin m) Ba :=
      ∑ i, MvPolynomial.C (⟨a i, ha i⟩ : Ba) * (U (i, r)).map φ
    have hQ : MvPolynomial.aeval y Q = 0 := by
      have : MvPolynomial.aeval y Q = (∑ i, a i * e i r) * MvPolynomial.aeval y W := by
        simp only [Q, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmap : MvPolynomial.aeval y ((U (i, r)).map φ) = MvPolynomial.aeval y (U (i, r)) := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]; rfl
        rw [hmap, ← hUW (i, r)]
        show a i * (e i r * _) = _
        ring
      rw [this, s1 r, zero_mul]
    have hQ0 : Q = 0 := (algebraicIndependent_iff.1 hya) Q hQ
    have hc : ((MvPolynomial.coeff α Q : Ba) : P) = 0 := by rw [hQ0]; simp
    rw [← hc]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    push_cast
    rfl
  let Sα : Finset (Fin m →₀ ℕ) := Finset.univ.biUnion fun ir : Fin q × Fin D => (U ir).support
  obtain ⟨n, a', d, -, hdE, hd, hac⟩ := exists_kernel_bound E.toSubfield Ba.toSubfield hEa
    (fun (rα : Fin D × Sα) i => (((U (i, rα.1)).coeff rα.2.1 : E) : P))
    (fun _ _ => SetLike.coe_mem _) a ha
    (fun rα => by rw [← s3 rα.1 rα.2.1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hd0 : ∀ l i, d l i = 0 := by
    intro l
    have hr : ∀ r, ∑ i, d l i * e i r = 0 := by
      intro r
      have hpoly : (∑ i, MvPolynomial.C (⟨d l i, hdE l i⟩ : E) * U (i, r)) = 0 := by
        ext α
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply]
        by_cases hα : α ∈ Sα
        · have := hd l (r, ⟨α, hα⟩)
          simp only at this
          push_cast
          rw [← this]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · push_cast
          refine Finset.sum_eq_zero fun i _ => ?_
          have : (U (i, r)).coeff α = 0 := by
            by_contra hne
            exact hα (Finset.mem_biUnion.2 ⟨(i, r), Finset.mem_univ _,
              MvPolynomial.mem_support_iff.2 hne⟩)
          rw [this]; simp
      have := evE (d l) (hdE l) r
      rw [hpoly, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hW
    exact hind (d l) (hdE l) (by rw [key]; exact Finset.sum_eq_zero fun r _ => by rw [hr r, zero_mul])
  intro i
  rw [hac i]
  exact Finset.sum_eq_zero fun l _ => by rw [hd0 l i, mul_zero]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
