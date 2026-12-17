import Desingularization.SemistableReduction.TaylorPolydiscs.DerivationsAlongTranscendenceBasis
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] {p : ℕ}

noncomputable def finsuppOfFin (I : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma finsuppOfFin_apply (I : σ → Fin p) (m : σ) : finsuppOfFin I m = I m := by simp [finsuppOfFin]

lemma prod_X_pow_eq_monomial (e : σ →₀ ℕ) : (∏ m, (X m : MvPowerSeries σ R) ^ e m) = monomial e 1 := by
  rw [monomial_one_eq, Finsupp.prod_fintype]
  intro
  simp

noncomputable def pthRootSeries (r : R → R) (I : σ → Fin p) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun J => r (coeff (finsuppOfFin I + p • J) f)

lemma coeff_pthRootSeries (r : R → R) (I : σ → Fin p) (f : MvPowerSeries σ R) (J : σ →₀ ℕ) :
    coeff J (pthRootSeries r I f) = r (coeff (finsuppOfFin I + p • J) f) := rfl

lemma eq_sum_monomial_mul_pthRootSeries_pow [Fact p.Prime] [CharP R p] (r : R → R) (hr : ∀ x, r x ^ p = x) (f : MvPowerSeries σ R) :
    f = ∑ I : σ → Fin p, monomial (finsuppOfFin I) (1 : R) * pthRootSeries r I f ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : ExpChar R p := ExpChar.prime Fact.out
  ext K
  rw [map_sum]
  simp_rw [← map_frobenius_expand p hp, coeff_monomial_mul, coeff_map]
  let I0 : σ → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  rw [Finset.sum_eq_single I0]
  · have hle : finsuppOfFin I0 ≤ K := fun m => by rw [finsuppOfFin_apply]; exact Nat.mod_le _ _
    let J0 : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    have hK : K - finsuppOfFin I0 = p • J0 := by
      ext m
      have hJ : J0 m = K m / p := by simp [J0]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, finsuppOfFin_apply, Finsupp.smul_apply, smul_eq_mul,
        hJ, I0]
      have := Nat.div_add_mod (K m) p
      generalize p * (K m / p) = c at *
      omega
    have hK' : finsuppOfFin I0 + p • J0 = K := by rw [← hK]; exact add_tsub_cancel_of_le hle
    rw [if_pos hle, hK, coeff_expand_smul, one_mul, coeff_pthRootSeries, hK', frobenius_def, hr]
  · intro I _ hI
    split_ifs with hle
    · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I0 m := by
        by_contra h
        push Not at h
        exact hI (funext h)
      have hnd : ¬ p ∣ (K - finsuppOfFin I) m := by
        intro hd
        have hIm : (I m : ℕ) ≤ K m := by have := hle m; rwa [finsuppOfFin_apply] at this
        rw [Finsupp.coe_tsub, Pi.sub_apply, finsuppOfFin_apply] at hd
        have hmod := (Nat.modEq_iff_dvd' hIm).mpr hd
        apply hm
        apply Fin.ext
        show (I m : ℕ) = K m % p
        rw [← hmod, Nat.mod_eq_of_lt (I m).isLt]
      rw [coeff_expand_of_not_dvd p hp _ hnd, map_zero, mul_zero]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {A E : Type*} [CommRing A] [CommRing E] (ψ : A →+* E) (D : A →+ E)

lemma map_one_eq_zero_of_leibniz (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x) : D 1 = 0 := by
  have h := hD 1 1
  rw [one_mul (1 : A), map_one ψ, one_mul] at h
  linear_combination -h

lemma map_pow_succ_of_leibniz (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x) (x : A) (n : ℕ) :
    D (x ^ (n + 1)) = ((n + 1 : ℕ) : E) * ψ x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow]
    push_cast
    ring

lemma map_pow_char_eq_zero_of_leibniz {p : ℕ} [CharP E p] (hp : p ≠ 0) (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x)
    (x : A) : D (x ^ p) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [map_pow_succ_of_leibniz ψ D hD, CharP.cast_eq_zero, zero_mul, zero_mul]

lemma map_prod_pow_eq_zero_of_leibniz {ι : Type*} (s : Finset ι) (hD : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x)
    (u : ι → A) (hu : ∀ m, D (u m) = 0) (e : ι → ℕ) : D (∏ m ∈ s, u m ^ e m) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa using map_one_eq_zero_of_leibniz ψ D hD
  | cons a s ha ih =>
    rw [Finset.prod_cons, hD, ih, mul_zero, zero_add]
    cases h : e a with
    | zero => simp [map_one_eq_zero_of_leibniz ψ D hD]
    | succ n => rw [map_pow_succ_of_leibniz ψ D hD, hu, mul_zero, mul_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
