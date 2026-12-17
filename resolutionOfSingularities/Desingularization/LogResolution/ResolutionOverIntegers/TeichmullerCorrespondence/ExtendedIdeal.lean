import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LaurentChartEvalCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']
variable {Ach : Subalgebra Λ K} {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K'}

theorem map_quotient_unitVarsProd_ne_zero (p : Ideal Ach) [p.IsPrime] :
    MvPolynomial.map (Ideal.Quotient.mk p) (unitVarsProd Ach e₁ e₂) ≠ 0 := by
  rw [unitVarsProd, map_prod]
  simp only [map_X]
  exact Finset.prod_ne_zero_iff.2 (fun i _ => X_ne_zero _)

theorem map_quotient_eq_zero_iff_of_mul_pow_eq (hz : AlgebraicIndependent K z) (p : Ideal Ach) [p.IsPrime] {c : laurentChart Ach z} {n m : ℕ}
    {F G : MvPolynomial (Fin (e₁ + e₂)) Ach}
    (hF : c * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ n = evalCoordsInChart Ach z F) (hG : c * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ m = evalCoordsInChart Ach z G) :
    MvPolynomial.map (Ideal.Quotient.mk p) F = 0 ↔ MvPolynomial.map (Ideal.Quotient.mk p) G = 0 := by
  have h : F * unitVarsProd Ach e₁ e₂ ^ m = G * unitVarsProd Ach e₁ e₂ ^ n :=
    evalCoordsInChart_injective hz (by rw [map_mul, map_mul, map_pow, map_pow, ← hF, ← hG]; ring)
  have h' := congrArg (MvPolynomial.map (Ideal.Quotient.mk p)) h
  rw [map_mul, map_mul, map_pow, map_pow] at h'
  constructor
  · intro h0
    rw [h0, zero_mul] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_right (pow_ne_zero _ (map_quotient_unitVarsProd_ne_zero p))
  · intro h0
    rw [h0, zero_mul] at h'
    exact (mul_eq_zero.1 h').resolve_right (pow_ne_zero _ (map_quotient_unitVarsProd_ne_zero p))

variable (Ach z) in
def extendedIdealCarrier (p : Ideal Ach) : Set (laurentChart Ach z) :=
  {c | ∃ (n : ℕ) (F : MvPolynomial (Fin (e₁ + e₂)) Ach), c * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ n = evalCoordsInChart Ach z F ∧
    MvPolynomial.map (Ideal.Quotient.mk p) F = 0}

noncomputable def extendedIdeal (hz : AlgebraicIndependent K z) (p : Ideal Ach) : Ideal (laurentChart Ach z) where
  carrier := extendedIdealCarrier Ach z p
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨n, F, hF, hF0⟩ ⟨m, G, hG, hG0⟩
    refine ⟨n + m, F * unitVarsProd Ach e₁ e₂ ^ m + G * unitVarsProd Ach e₁ e₂ ^ n, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hF, ← hG]; ring
    · rw [map_add, map_mul, map_mul, hF0, hG0, zero_mul, zero_mul, add_zero]
  smul_mem' := by
    rintro c a ⟨n, F, hF, hF0⟩
    obtain ⟨m, G, hG⟩ := exists_mul_unitVarsProd_pow_eq_evalCoordsInChart hz c
    refine ⟨m + n, G * F, ?_, ?_⟩
    · rw [smul_eq_mul, map_mul, ← hF, ← hG]; ring
    · rw [map_mul, hF0, mul_zero]

theorem mem_extendedIdeal_iff (hz : AlgebraicIndependent K z) (p : Ideal Ach) (c : laurentChart Ach z) :
    c ∈ extendedIdeal hz p ↔ c ∈ extendedIdealCarrier Ach z p := Iff.rfl

theorem extendedIdeal_isPrime (hz : AlgebraicIndependent K z) (p : Ideal Ach) [p.IsPrime] : (extendedIdeal hz p).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_extendedIdeal_iff]
    rintro ⟨n, F, hF, hF0⟩
    have h1 : (1 : laurentChart Ach z) * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ n = evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂ ^ n) := by
      rw [one_mul, map_pow]
    have := (map_quotient_eq_zero_iff_of_mul_pow_eq hz p hF h1).1 hF0
    rw [map_pow] at this
    exact pow_ne_zero _ (map_quotient_unitVarsProd_ne_zero p) this
  · intro c d hcd
    rw [mem_extendedIdeal_iff] at hcd
    obtain ⟨k, H, hH, hH0⟩ := hcd
    obtain ⟨n, F, hF⟩ := exists_mul_unitVarsProd_pow_eq_evalCoordsInChart hz c
    obtain ⟨m, G, hG⟩ := exists_mul_unitVarsProd_pow_eq_evalCoordsInChart hz d
    have hcd' : c * d * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ (n + m) = evalCoordsInChart Ach z (F * G) := by
      rw [map_mul, ← hF, ← hG]; ring
    have h0 := (map_quotient_eq_zero_iff_of_mul_pow_eq hz p hH hcd').1 hH0
    rw [map_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl ((mem_extendedIdeal_iff hz p c).2 ⟨n, F, hF, h⟩)
    · exact Or.inr ((mem_extendedIdeal_iff hz p d).2 ⟨m, G, hG, h⟩)

theorem algebraMapLaurentChart_mem_extendedIdeal_iff (hz : AlgebraicIndependent K z) (p : Ideal Ach) [p.IsPrime] (a : Ach) :
    algebraMapLaurentChart Ach z a ∈ extendedIdeal hz p ↔ a ∈ p := by
  rw [mem_extendedIdeal_iff]
  have h1 : algebraMapLaurentChart Ach z a * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ 0 = evalCoordsInChart Ach z (C a) := by
    rw [pow_zero, mul_one, evalCoordsInChart, coe_eval₂Hom, eval₂_C]
  constructor
  · rintro ⟨n, F, hF, hF0⟩
    have := (map_quotient_eq_zero_iff_of_mul_pow_eq hz p hF h1).1 hF0
    rwa [map_C, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at this
  · intro ha
    exact ⟨0, C a, h1, by rw [map_C, Ideal.Quotient.eq_zero_iff_mem.2 ha, C_0]⟩

theorem extendedIdeal_le (hz : AlgebraicIndependent K z) (p : Ideal Ach) {P : Ideal (laurentChart Ach z)} (hP : P.IsPrime)
    (h : ∀ a ∈ p, algebraMapLaurentChart Ach z a ∈ P) : extendedIdeal hz p ≤ P := by
  intro c hc
  rw [mem_extendedIdeal_iff] at hc
  obtain ⟨n, F, hF, hF0⟩ := hc
  have hcoef : ∀ m, F.coeff m ∈ p := fun m => by
    have := congrArg (coeff m) hF0
    rwa [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
  have hFP : evalCoordsInChart Ach z F ∈ P := by
    rw [evalCoordsInChart, coe_eval₂Hom, eval₂_eq]
    exact Ideal.sum_mem _ (fun m _ => Ideal.mul_mem_right _ _ (h _ (hcoef m)))
  rw [← hF] at hFP
  rcases hP.mem_or_mem hFP with h1 | h1
  · exact h1
  · exact absurd (Ideal.eq_top_of_isUnit_mem _ (hP.mem_of_pow_mem _ h1) (isUnit_evalCoordsInChart_unitVarsProd hz)) hP.ne_top

theorem localizationAt_le_of_le {A : Subalgebra Λ K'} {P Q : Ideal A} (h : Q ≤ P) : localizationAt A P ≤ localizationAt A Q := by
  rw [localizationAt, Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun hq => hb (h hq), rfl⟩)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
