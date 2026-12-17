import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
import Mathlib.RingTheory.MvPolynomial.Ideal
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

namespace MoveLiftsAlongBalls

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' nB : ℕ}

def valuationMaximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

theorem isUnit_of_v_eq_one (V : PerfectCompleteValuation p O) {x : O} (hx : V.v x = 1) : IsUnit x := by
  exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [hx, map_one]))

theorem isUnit_eval₂Hom_of_constantCoeff_eq_one (V : PerfectCompleteValuation p O) {B : Type*} [CommRing B] (ϖ₀ : O)
    (ρ : B →+* O ⧸ Ideal.span {ϖ₀}) (β : Fin nB → O) (hβ : ∀ b, V.v (β b) < 1)
    (f : MvPolynomial (Fin nB) B) (hf : constantCoeff f = 1) :
    IsUnit (eval₂Hom ρ (fun b => Ideal.Quotient.mk _ (β b)) f) := by
  set ev := eval₂Hom ρ (fun b => Ideal.Quotient.mk (Ideal.span {ϖ₀}) (β b)) with hev
  have hmem : f - C 1 ∈ Ideal.span (Set.range (X : Fin nB → MvPolynomial (Fin nB) B)) := by
    rw [show Set.range (X : Fin nB → MvPolynomial (Fin nB) B) = X '' Set.univ from Set.image_univ.symm,
      MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_C] at hm
    by_cases h0 : m = 0
    · subst h0; exfalso; apply hm; rw [if_pos rfl, show coeff 0 f = 1 from (constantCoeff_eq f).symm.trans hf, sub_self]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
      exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  have hmap : ev (f - C 1) ∈ (valuationMaximalIdeal V).map (Ideal.Quotient.mk (Ideal.span {ϖ₀})) := by
    have : Ideal.map ev (Ideal.span (Set.range (X : Fin nB → MvPolynomial (Fin nB) B))) ≤
        (valuationMaximalIdeal V).map (Ideal.Quotient.mk (Ideal.span {ϖ₀})) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      simp only [hev, coe_eval₂Hom, eval₂_X]
      exact Ideal.mem_map_of_mem _ (hβ b)
    exact this (Ideal.mem_map_of_mem _ hmem)
  obtain ⟨o, ho, hoe⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmap
  have hf' : ev f = Ideal.Quotient.mk _ (1 + o) := by
    rw [map_add, hoe, map_sub, map_one]
    simp [hev]
  rw [hf']
  apply IsUnit.map
  apply isUnit_of_v_eq_one V
  have h1 : V.v o < V.v 1 := by rw [map_one]; exact ho
  rw [add_comm, Valuation.map_add_eq_of_lt_right _ h1, map_one]

end MoveLiftsAlongBalls

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
