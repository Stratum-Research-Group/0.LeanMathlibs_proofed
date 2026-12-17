import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialSpanLift
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries

section
variable {R : Type u} [CommRing R] {n : ℕ} {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma BoxEquiv.frobenius {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : BoxEquiv p N f g) :
    BoxEquiv p (N + 1) (f ^ p) (g ^ p) := by
  classical
  have : ExpChar R p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hinj : Function.Injective (algebraMap R (MvPowerSeries (Fin n) R)) := fun a b hab => by
    have := congrArg constantCoeff hab
    simpa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self] using this
  haveI : CharP (MvPowerSeries (Fin n) R) p := charP_of_injective_algebraMap hinj p
  intro K hK
  rw [← sub_eq_zero, ← _root_.map_sub, ← sub_pow_char]
  have hd : (f - g) ^ p = MvPowerSeries.map (iterateFrobenius R p 1)
      (MvPowerSeries.expand (p ^ 1) (pow_ne_zero 1 hp0) (f - g)) := by
    rw [MvPowerSeries.map_iterateFrobenius_expand p hp0 (f - g) 1, pow_one]
  rw [hd, MvPowerSeries.coeff_map]
  by_cases hdiv : ∀ i, p ^ 1 ∣ K i
  · let K' : Fin n →₀ ℕ := Finsupp.mapRange (fun m => m / p) (by simp) K
    have hK' : (p ^ 1) • K' = K := by
      ext i; simp [K', Nat.mul_div_cancel' (by simpa using hdiv i)]
    rw [← hK', coeff_expand_smul, _root_.map_sub, h K' (fun i => ?_), sub_self, map_zero]
    have e : K i = p * K' i := by
      have := congrArg (fun F : Fin n →₀ ℕ => F i) hK'
      simpa using this.symm
    have h1 := hK i
    rw [e, pow_succ, mul_comm (p ^ N)] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  · push Not at hdiv
    obtain ⟨i, hi⟩ := hdiv
    rw [coeff_expand_of_not_dvd _ _ (f - g) hi, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [CommRing P] [Algebra k P]
  {n m : ℕ} {p : ℕ} [Fact p.Prime] [CharP P p]

theorem hom_unique (Ψ₁ Ψ₂ : K →ₐ[k] MvPowerSeries (Fin n) P) (τ : Fin m → K)
    (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, monomial τ I * a I ^ p)
    (hc : ∀ g, constantCoeff (Ψ₁ g) = constantCoeff (Ψ₂ g)) (hτ : ∀ i, Ψ₁ (τ i) = Ψ₂ (τ i)) :
    Ψ₁ = Ψ₂ := by
  have hall : ∀ N g, BoxEquiv p N (Ψ₁ g) (Ψ₂ g) := by
    intro N
    induction N with
    | zero =>
      intro g I hI
      have : I = 0 := Finsupp.ext fun i => by have := hI i; simp at this; simp [this]
      subst this
      simpa [coeff_zero_eq_constantCoeff_apply] using hc g
    | succ N ih =>
      intro g
      obtain ⟨a, rfl⟩ := hspan g
      simp only [map_sum, map_mul, map_pow]
      refine BoxEquiv.sum _ fun I _ => BoxEquiv.mul ?_ (ih (a I)).frobenius
      have : Ψ₁ (monomial τ I) = Ψ₂ (monomial τ I) := by simp [monomial, map_prod, map_pow, hτ]
      rw [this]; exact BoxEquiv.refl _ _ _
  ext g I
  exact hall (I.degree + 1) g I (boxBound_degree p (Fact.out : p.Prime).two_le I)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
