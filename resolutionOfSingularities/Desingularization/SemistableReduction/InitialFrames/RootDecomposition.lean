import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberInverseSubstitution
import Desingularization.SemistableReduction.TaylorPolydiscs.CoeffsNormLeOne
import Desingularization.SemistableReduction.PthRootSeries.CoefficientBoundsUnderSubstitution
import Desingularization.SemistableReduction.TaylorPolydiscs.FrobeniusPowerDependence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RootDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma cast_choose_eq_choose_mod_pow (N a b : ℕ) (hb : b < p ^ N) :
    ((a.choose b : ℕ) : P) = ((a % p ^ N).choose b : ℕ) := by
  set q := p ^ N with hq
  have h1 : ((Polynomial.X + 1 : Polynomial P)) ^ a =
      (Polynomial.X + 1) ^ (a % q) * (Polynomial.X ^ q + 1) ^ (a / q) := by
    conv_lhs => rw [← Nat.mod_add_div a q, pow_add, pow_mul]
    rw [hq, add_pow_char_pow, one_pow]
  obtain ⟨R, hR⟩ := sub_dvd_pow_sub_pow (Polynomial.X ^ q + 1 : Polynomial P) 1 (a / q)
  rw [add_sub_cancel_right, one_pow] at hR
  have h2 : (Polynomial.X ^ q + 1 : Polynomial P) ^ (a / q) = 1 + Polynomial.X ^ q * R := by
    rw [← hR]; ring
  have e := congrArg (fun F => Polynomial.coeff F b) h1
  rw [h2, mul_add, mul_one, Polynomial.coeff_add, mul_left_comm, Polynomial.coeff_X_pow_mul',
    if_neg (not_le.2 hb), add_zero, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_add_one_pow] at e
  exact e

end


section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def exponentOfFin {q : ℕ} (I : σ → Fin q) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

@[simp] lemma exponentOfFin_apply {q : ℕ} (I : σ → Fin q) (m : σ) : exponentOfFin I m = I m := rfl

noncomputable def rootDecompositionComponent {P : Type u} [CommRing P] (rt : P → P) (q : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin q) :
    MvPowerSeries σ P := fun J => rt (coeff (exponentOfFin I + q • J) f)

lemma coeff_rootDecompositionComponent {P : Type u} [CommRing P] (rt : P → P) (q : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin q)
    (J : σ →₀ ℕ) : coeff J (rootDecompositionComponent rt q f I) = rt (coeff (exponentOfFin I + q • J) f) := rfl

variable {P : Type u} [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma not_dvd_sub_of_ne_mod {q a i : ℕ} (hi : i < q) (hle : i ≤ a) (hne : i ≠ a % q) : ¬ q ∣ a - i := by
  intro h
  apply hne
  have := (Nat.modEq_iff_dvd' hle).2 h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
  exact this

lemma coeff_rootDecompositionComponent_pow (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P)
    (I : σ → Fin (p ^ N)) (J : σ →₀ ℕ) :
    coeff (p ^ N • J) (rootDecompositionComponent rt (p ^ N) f I ^ p ^ N) = coeff (exponentOfFin I + p ^ N • J) f := by
  rw [Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming.coeff_smul_pow_char_pow p, coeff_rootDecompositionComponent, hrt]

lemma coeff_rootDecompositionComponent_pow_eq_zero (rt : P → P) (N : ℕ) (f : MvPowerSeries σ P) (I : σ → Fin (p ^ N))
    {L : σ →₀ ℕ} {m : σ} (h : ¬ p ^ N ∣ L m) : coeff L (rootDecompositionComponent rt (p ^ N) f I ^ p ^ N) = 0 := by
  have : ExpChar P p := ExpChar.prime hp.out
  exact Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity.coeff_pow_expChar_pow_eq_zero p _ N h

theorem eq_sum_monomial_mul_rootDecompositionComponent_pow (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P) :
    f = ∑ I : σ → Fin (p ^ N), monomial (exponentOfFin I) 1 * rootDecompositionComponent rt (p ^ N) f I ^ p ^ N := by
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  ext L
  rw [map_sum]
  let I₀ : σ → Fin (p ^ N) := fun m => ⟨L m % p ^ N, Nat.mod_lt _ hq⟩
  let Ld : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => L m / p ^ N
  have hle : exponentOfFin I₀ ≤ L := fun m => by simp [I₀, Nat.mod_le]
  have hL : exponentOfFin I₀ + p ^ N • Ld = L := by
    ext m; simp [I₀, Ld, Nat.mod_add_div]
  have hL' : L - exponentOfFin I₀ = p ^ N • Ld := by
    rw [← hL, add_tsub_cancel_left]
  rw [Finset.sum_eq_single I₀]
  · rw [coeff_monomial_mul, if_pos hle, one_mul, hL', coeff_rootDecompositionComponent_pow rt N hrt, hL]
  · intro I _ hI
    rw [coeff_monomial_mul]
    split_ifs with hle'
    · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
        by_contra h; push_neg at h; exact hI (funext h)
      refine mul_eq_zero_of_right _ (coeff_rootDecompositionComponent_pow_eq_zero rt N f I (m := m) ?_)
      rw [Finsupp.tsub_apply, exponentOfFin_apply]
      refine not_dvd_sub_of_ne_mod (I m).2 (by simpa using hle' m) fun h => hm (Fin.ext ?_)
      simpa [I₀] using h
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p]

lemma coeff_hasseDeriv (K L : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    coeff L (hasseDeriv K f) = (∏ s, ((L s + K s).choose (K s) : P)) * coeff (L + K) f := rfl

theorem hasseDeriv_eq_sum_rootDecomposition (rt : P → P) (N : ℕ) (hrt : ∀ x, rt x ^ p ^ N = x) (f : MvPowerSeries σ P)
    (K : σ →₀ ℕ) (hK : ∀ m, K m < p ^ N) :
    hasseDeriv K f = ∑ I : σ → Fin (p ^ N), C (∏ m, (((I m : ℕ).choose (K m) : ℕ) : P)) *
      (monomial (exponentOfFin I - K) 1 * rootDecompositionComponent rt (p ^ N) f I ^ p ^ N) := by
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  ext L
  rw [coeff_hasseDeriv, map_sum]
  let I₀ : σ → Fin (p ^ N) := fun m => ⟨(L m + K m) % p ^ N, Nat.mod_lt _ hq⟩
  have hprod : (∏ s, ((L s + K s).choose (K s) : P)) =
      ∏ m, (((I₀ m : ℕ).choose (K m) : ℕ) : P) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    exact cast_choose_eq_choose_mod_pow N _ _ (hK m)
  rw [Finset.sum_eq_single I₀]
  · rw [coeff_C_mul, hprod]
    by_cases hKI : K ≤ exponentOfFin I₀
    · congr 1
      let Ld : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (L m + K m) / p ^ N
      have hL : exponentOfFin I₀ + p ^ N • Ld = L + K := by
        ext m; simp [I₀, Ld, Nat.mod_add_div]
      have hle : exponentOfFin I₀ - K ≤ L := fun m => by
        have := hKI m
        simp only [Finsupp.tsub_apply, exponentOfFin_apply] at this ⊢
        have h2 : (L m + K m) % p ^ N ≤ L m + K m := Nat.mod_le _ _
        simp only [I₀] at this ⊢
        omega
      have hL' : L - (exponentOfFin I₀ - K) = p ^ N • Ld := by
        ext m
        have e1 := congrArg (fun F : σ →₀ ℕ => F m) hL
        have := hKI m
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          exponentOfFin_apply] at e1 this ⊢
        omega
      rw [coeff_monomial_mul, if_pos hle, one_mul, hL', coeff_rootDecompositionComponent_pow rt N hrt, hL]
    · obtain ⟨m, hm⟩ : ∃ m, ¬ K m ≤ exponentOfFin I₀ m := by
        by_contra h; push_neg at h; exact hKI h
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt (by simpa using not_le.1 hm)]; simp),
        zero_mul, zero_mul]
  · intro I _ hI
    rw [coeff_C_mul]
    by_cases hKI : K ≤ exponentOfFin I
    · rw [coeff_monomial_mul]
      split_ifs with hle
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
          by_contra h; push_neg at h; exact hI (funext h)
        rw [one_mul, coeff_rootDecompositionComponent_pow_eq_zero rt N f I (m := m), mul_zero]
        have h1 := hKI m
        have h2 := hle m
        simp only [Finsupp.tsub_apply, exponentOfFin_apply] at h1 h2 ⊢
        have e : L m - (↑(I m) - K m) = L m + K m - I m := by omega
        rw [e]
        refine not_dvd_sub_of_ne_mod (I m).2 (by omega) fun h => hm (Fin.ext ?_)
        simpa [I₀] using h
      · rw [mul_zero]
    · obtain ⟨m, hm⟩ : ∃ m, ¬ K m ≤ exponentOfFin I m := by
        by_contra h; push_neg at h; exact hKI h
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt (by simpa using not_le.1 hm)]; simp),
        zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma C_add_X_pow (a : R) (m : σ) (e : ℕ) : (C a + X m : MvPowerSeries σ R) ^ e =
    ∑ k ∈ Finset.range (e + 1), monomial (Finsupp.single m k) (((e.choose k : ℕ) : R) * a ^ (e - k)) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext J
  rw [X_pow_eq, ← map_pow, ← map_natCast (C (σ := σ) (R := R)), mul_assoc, ← map_mul, coeff_mul_C,
    coeff_monomial, coeff_monomial]
  split_ifs <;> ring

lemma coeff_prod_C_add_X_pow (a : σ → R) (e : σ → ℕ) (K : σ →₀ ℕ) :
    coeff K (∏ m, (C (a m) + X m) ^ e m : MvPowerSeries σ R) =
      ∏ m, (((e m).choose (K m) : ℕ) : R) * a m ^ (e m - K m) := by
  simp_rw [C_add_X_pow]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_monomial]
  rw [map_sum]
  simp_rw [coeff_monomial]
  have hsum : ∀ x : σ → ℕ, (K = ∑ m, Finsupp.single m (x m)) ↔ ∀ m, x m = K m := by
    intro x
    constructor
    · intro h m
      have := congrArg (fun F : σ →₀ ℕ => F m) h
      simp [Finsupp.single_apply] at this
      exact this.symm
    · intro h
      ext m
      simp [h]
  by_cases hK : ∀ m, K m ≤ e m
  · rw [Finset.sum_eq_single (fun m => K m)]
    · rw [if_pos ((hsum _).2 fun m => rfl)]
    · intro x _ hx
      rw [if_neg]
      intro h
      exact hx (funext ((hsum x).1 h))
    · intro h
      exfalso; apply h
      rw [Fintype.mem_piFinset]
      intro m; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hK m)
  · push_neg at hK
    obtain ⟨m, hm⟩ := hK
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [Nat.choose_eq_zero_of_lt hm]; simp)]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [if_neg]
    intro h
    have := (hsum x).1 h m
    rw [Fintype.mem_piFinset] at hx
    have := Finset.mem_range.1 (hx m)
    omega

end

end Desingularization.SemistableReduction.AffinoidFrames.RootDecomposition
