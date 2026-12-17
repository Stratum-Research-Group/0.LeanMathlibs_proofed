import Desingularization.CompleteValuedFields.TruncBoxSeries

open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def SpansOverPthPowers (p : ℕ) {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] (u : τ → E) : Prop :=
  ∀ x : E, ∃ a : (τ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] {σ : Type} {R : Type u} [NormedField R]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : MvPowerSeries σ R} (h : constantCoeff g = 0) : HasOrderAtLeast 1 g := by
  intro J hJ
  have hJ0 : J = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    exact hJ
  subst hJ0
  simpa using h

theorem ringHom_ext_of_spansOverPthPowers [IsUltrametricDist R] [CharP R p] {u : τ → E} (hu : SpansOverPthPowers p u) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) (hu' : ∀ m, F₁ (u m) = F₂ (u m)) :
    F₁ = F₂ := by
  classical
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (algebraMap R (MvPowerSeries σ R)).injective p
  have hmon : ∀ I : τ → Fin p, F₁ (∏ m, u m ^ (I m : ℕ)) = F₂ (∏ m, u m ^ (I m : ℕ)) := by
    intro I
    simp only [map_prod, map_pow, hu']
  have key : ∀ N x, HasOrderAtLeast (p ^ N) (F₁ x - F₂ x) := by
    intro N
    induction N with
    | zero =>
      intro x
      rw [pow_zero]
      exact hasOrderAtLeast_one_of_constantCoeff_eq_zero (by rw [map_sub, h0, sub_self])
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hu x
      have hx : F₁ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - F₂ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
          = ∑ I, F₂ (∏ m, u m ^ (I m : ℕ)) * (F₁ (a I) - F₂ (a I)) ^ p := by
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hmon, map_pow, map_pow, sub_pow_char, mul_sub]
      rw [hx]
      intro J hJ
      rw [map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      have h2 := HasOrderAtLeast.mul_left (HasOrderAtLeast.pow (ih (a I)) p) (F₂ (∏ m, u m ^ (I m : ℕ)))
      rw [← pow_succ] at h2
      exact h2 J hJ
  refine RingHom.ext fun x => MvPowerSeries.ext fun J => ?_
  have h3 := key J.degree x J (Nat.lt_pow_self hp.out.one_lt)
  rwa [map_sub, sub_eq_zero] at h3

lemma spansOverPthPowers_empty_of_perfect (h : ∀ x : E, ∃ y, y ^ p = x) : SpansOverPthPowers p (Fin.elim0 : Fin 0 → E) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨fun _ => y, ?_⟩
  simp [hy]

theorem ringHom_ext_of_perfect [IsUltrametricDist R] [CharP R p] (h : ∀ x : E, ∃ y, y ^ p = x) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) : F₁ = F₂ :=
  ringHom_ext_of_spansOverPthPowers (p := p) (spansOverPthPowers_empty_of_perfect h) F₁ F₂ h0 fun m => m.elim0

theorem derivation_eq_zero_of_spansOverPthPowers {R' : Type*} [CommRing R'] {u : τ → E} (hu : SpansOverPthPowers p u) (f : E →+* R') (e : E → R')
    (hadd : ∀ x y, e (x + y) = e x + e y) (hmul : ∀ x y, e (x * y) = f x * e y + f y * e x)
    (hu0 : ∀ m, e (u m) = 0) (hp0 : ∀ y, e (y ^ p) = 0) (x : E) : e x = 0 := by
  have h1 : e 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one, one_mul] at h
    simpa using h
  let eA : E →+ R' := AddMonoidHom.mk' e hadd
  have hpow : ∀ m (k : ℕ), e (u m ^ k) = 0 := by
    intro m k
    induction k with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ k ih =>
      rw [pow_succ, hmul, ih, hu0]
      ring
  have hmon : ∀ I : τ → Fin p, e (∏ m, u m ^ (I m : ℕ)) = 0 := by
    intro I
    refine Finset.prod_induction _ (fun y => e y = 0) (fun a b ha hb => ?_) h1
      (fun m _ => hpow m _)
    rw [hmul, ha, hb]
    ring
  obtain ⟨a, rfl⟩ := hu x
  change eA _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  change e _ = 0
  rw [hmul, hmon, hp0]
  ring
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives
