import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SmallCoefficients
noncomputable section
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {n : ℕ}

def normLtOneIdeal (w : Valuation Ω ℝ≥0) (O' : Subring Ω) (h1 : ∀ a ∈ O', w a ≤ 1) : Ideal O' where
  carrier := {a | w (a : Ω) < 1}
  add_mem' := fun {a b} ha hb => (w.map_add _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    change w ((c * a : O') : Ω) < 1
    rw [Subring.coe_mul, map_mul]; exact (mul_le_of_le_one_left' (h1 c c.2)).trans_lt ha

variable {O' : Subring Ω} {h1 : ∀ a ∈ O', w a ≤ 1}

theorem mem_normLtOneIdeal {a : O'} : a ∈ normLtOneIdeal w O' h1 ↔ w (a : Ω) < 1 := Iff.rfl

theorem normLtOneIdeal_isMaximal (h2 : ∀ a ∈ O', w a = 1 → a⁻¹ ∈ O') : (normLtOneIdeal w O' h1).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => by rw [mem_normLtOneIdeal] at h; simp at h, fun J x _ hx hxJ => ?_⟩
  have hx1 : w (x : Ω) = 1 := le_antisymm (h1 x x.2) (not_lt.1 hx)
  have hx0 : (x : Ω) ≠ 0 := by rintro h0; rw [h0] at hx1; simp at hx1
  have e : (1 : O') = ⟨(x : Ω)⁻¹, h2 x x.2 hx1⟩ * x := Subtype.ext (by simp [hx0])
  rw [e]; exact J.mul_mem_left _ hxJ

def reduction (I : Ideal O') : (MvPolynomial (Fin n) O')[X] →+* (MvPolynomial (Fin n) (O' ⧸ I))[X] :=
  Polynomial.mapRingHom (MvPolynomial.map (Ideal.Quotient.mk I))

theorem reduction_surjective (I : Ideal O') : Function.Surjective (reduction (n := n) I) :=
  Polynomial.map_surjective _ (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)

theorem reduction_C (I : Ideal O') (ρ : MvPolynomial (Fin n) O') :
    reduction I (Polynomial.C ρ) = Polynomial.C (MvPolynomial.map (Ideal.Quotient.mk I) ρ) := by
  simp [reduction]

theorem reduction_eq_zero_iff {F : (MvPolynomial (Fin n) O')[X]} : reduction (normLtOneIdeal w O' h1) F = 0 ↔ CoeffsSmall w (mapSubring O' F) := by
  constructor
  · intro h i β
    rw [coeff_coeff_mapSubring]
    have := congrArg (fun P => (P.coeff i).coeff β) h
    simp only [reduction, Polynomial.coe_mapRingHom, Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_zero,
      MvPolynomial.coeff_zero_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · intro h
    refine Polynomial.ext fun i => MvPolynomial.ext _ _ fun β => ?_
    simp only [reduction, Polynomial.coe_mapRingHom, Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_zero,
      MvPolynomial.coeff_zero_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    have := h i β
    rwa [coeff_coeff_mapSubring] at this

theorem exists_valuation_coeff_eq_one {η : MvPolynomial (Fin n) O'} (h : MvPolynomial.map (Ideal.Quotient.mk (normLtOneIdeal w O' h1)) η ≠ 0) :
    ∃ β, w ((η.coeff β : O') : Ω) = 1 := by
  by_contra hcon
  push Not at hcon
  refine h (MvPolynomial.ext _ _ fun β => ?_)
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (lt_of_le_of_ne (h1 _ (Subtype.mem _)) (hcon β))

theorem residue_eq_zero_iff (a : w.valuationSubring) : IsLocalRing.residue w.valuationSubring a = 0 ↔ w (a : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra hlt
    apply h
    have ha1 : w (a : Ω) = 1 := le_antisymm ((Valuation.mem_valuationSubring_iff _ _).1 a.2) (not_lt.1 hlt)
    have h0 : (a : Ω) ≠ 0 := by rintro h0; rw [h0] at ha1; simp at ha1
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : Ω)⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, ha1, inv_one])⟩,
      Subtype.ext (by simp [h0])⟩
  · intro h hu
    rw [UnitBallMonomials.valuation_eq_one_of_isUnit w a hu] at h
    exact lt_irrefl _ h

theorem exists_ringHom_reduction_eq_zero_iff (h1 : ∀ a ∈ O', w a ≤ 1) {y : Fin n → Ω} {θ : Ω} (hy : ∀ j, w (y j) ≤ 1) (hθ : w θ ≤ 1) :
    ∃ φ : (MvPolynomial (Fin n) (O' ⧸ normLtOneIdeal w O' h1))[X] →+* IsLocalRing.ResidueField w.valuationSubring,
      ∀ F, φ (reduction _ F) = 0 ↔ w (evalSubring O' y θ F) < 1 := by
  have hle : ∀ F, evalSubring O' y θ F ∈ w.valuationSubring := fun F =>
    (Valuation.mem_valuationSubring_iff _ _).2 (by rw [evalSubring_eq_evalField_mapSubring]; exact (coeffsBounded_mapSubring h1 F).valuation_evalField_le hy hθ)
  set evI : (MvPolynomial (Fin n) O')[X] →+* w.valuationSubring := (evalSubring O' y θ).codRestrict w.valuationSubring hle
  set ψ := (IsLocalRing.residue w.valuationSubring).comp evI
  have hψ : ∀ F, ψ F = 0 ↔ w (evalSubring O' y θ F) < 1 := fun F => residue_eq_zero_iff (evI F)
  have hker : RingHom.ker (reduction (n := n) (normLtOneIdeal w O' h1)) ≤ RingHom.ker ψ := fun F hF => by
    rw [RingHom.mem_ker] at hF ⊢
    rw [hψ, evalSubring_eq_evalField_mapSubring]
    exact ((coeffsBounded_maxCoeffNorm _).valuation_evalField_le hy hθ).trans_lt (reduction_eq_zero_iff.1 hF).maxCoeffNorm_lt_one
  refine ⟨(reduction _).liftOfSurjective (reduction_surjective _) ⟨ψ, hker⟩, fun F => ?_⟩
  rw [RingHom.liftOfSurjective_comp_apply]
  exact hψ F

theorem mul_modByMonic_eq_mul_modByMonic_modByMonic {A : Type*} [CommRing A] {G : A[X]} (hG : G.Monic) (P F : A[X]) : (P * F) %ₘ G = (P * (F %ₘ G)) %ₘ G :=
  Polynomial.modByMonic_eq_of_dvd_sub hG ⟨P * (F /ₘ G), by
    have e := Polynomial.modByMonic_add_div F G
    linear_combination (-P) * e⟩

theorem map_modByMonic_eq_of_map_eq_zero {A B : Type*} [CommRing A] [CommRing B] (E : A[X] →+* B) {G : A[X]} (hE : E G = 0) (F : A[X]) :
    E (F %ₘ G) = E F := by
  have e := congrArg E (Polynomial.modByMonic_add_div F G)
  rw [map_add, map_mul, hE, zero_mul, add_zero] at e
  exact e

theorem exists_succ_succ_eq_of_antitone (lam : ℕ → ℝ≥0) {δ m : ℝ≥0} (hδ : δ < 1) (hm : 0 < m) (h1 : ∀ l, lam (l + 1) ≤ lam l)
    (h2 : ∀ l, lam (l + 1) ≤ max (lam (l + 2)) (δ * lam l)) (h3 : ∀ l, m ≤ lam l) : ∃ l, lam (l + 2) = lam (l + 1) := by
  by_contra h
  push Not at h
  have hlt : ∀ l, lam (l + 2) < lam (l + 1) := fun l => lt_of_le_of_ne (h1 (l + 1)) (h l)
  have h4 : ∀ l, lam (l + 1) ≤ δ * lam l := fun l => by
    rcases le_max_iff.1 (h2 l) with h | h
    · exact absurd h (not_le.2 (hlt l))
    · exact h
  have h5 : ∀ l, lam l ≤ δ ^ l * lam 0 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => calc lam (l + 1) ≤ δ * lam l := h4 l
        _ ≤ δ * (δ ^ l * lam 0) := mul_le_mul' le_rfl ih
        _ = δ ^ (l + 1) * lam 0 := by ring
  have h0 : 0 < lam 0 := hm.trans_le (h3 0)
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hm h0) hδ
  rw [lt_div_iff₀ h0] at hl
  exact absurd ((h3 l).trans (h5 l)) (not_le.2 hl)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
