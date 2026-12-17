import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Truncation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

def decomposition (p : ℕ) {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] (u : τ → E) : Prop :=
  ∀ x : E, ∃ a : (τ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] {σ : Type} {R : Type u} [NormedField R]

lemma support_eq_singleton_of_const {g : MvPowerSeries σ R} (h : constantCoeff g = 0) : support 1 g := by
  intro J hJ
  have hJ0 : J = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    exact hJ
  subst hJ0
  simpa using h

theorem hom_ext_of_decomposition [IsUltrametricDist R] [CharP R p] {u : τ → E} (hu : decomposition p u) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) (hu' : ∀ m, F₁ (u m) = F₂ (u m)) :
    F₁ = F₂ := by
  classical
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (algebraMap R (MvPowerSeries σ R)).injective p
  have hmon : ∀ I : τ → Fin p, F₁ (∏ m, u m ^ (I m : ℕ)) = F₂ (∏ m, u m ^ (I m : ℕ)) := by
    intro I
    simp only [map_prod, map_pow, hu']
  have key : ∀ N x, support (p ^ N) (F₁ x - F₂ x) := by
    intro N
    induction N with
    | zero =>
      intro x
      rw [pow_zero]
      exact support_eq_singleton_of_const (by rw [map_sub, h0, sub_self])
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
      have h2 := support.mul_left (support.pow (ih (a I)) p) (F₂ (∏ m, u m ^ (I m : ℕ)))
      rw [← pow_succ] at h2
      exact h2 J hJ
  refine RingHom.ext fun x => MvPowerSeries.ext fun J => ?_
  have h3 := key J.degree x J (Nat.lt_pow_self hp.out.one_lt)
  rwa [map_sub, sub_eq_zero] at h3

lemma decomposition_of_perfect (h : ∀ x : E, ∃ y, y ^ p = x) : decomposition p (Fin.elim0 : Fin 0 → E) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨fun _ => y, ?_⟩
  simp [hy]

theorem hom_ext_of_perfect [IsUltrametricDist R] [CharP R p] (h : ∀ x : E, ∃ y, y ^ p = x) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) : F₁ = F₂ :=
  hom_ext_of_decomposition (p := p) (decomposition_of_perfect h) F₁ F₂ h0 fun m => m.elim0

theorem derivation_ext_of_decomposition {R' : Type*} [CommRing R'] {u : τ → E} (hu : decomposition p u) (f : E →+* R') (e : E → R')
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

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
