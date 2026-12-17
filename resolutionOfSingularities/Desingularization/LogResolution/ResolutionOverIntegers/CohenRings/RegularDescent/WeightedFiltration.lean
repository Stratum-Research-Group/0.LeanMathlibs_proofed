import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace WeightedFiltrationFrobeniusLift

open MvPowerSeries

variable {S : Type*} [CommRing S] {m : ℕ}

noncomputable abbrev idealOfVars (m : ℕ) (S : Type*) [CommRing S] : Ideal (MvPowerSeries (Fin m) S) := Ideal.span (Set.range X)

noncomputable abbrev idealOfConstAndVars (m : ℕ) {S : Type*} [CommRing S] (q : S) : Ideal (MvPowerSeries (Fin m) S) :=
  Ideal.span (insert (C q) (Set.range X))

def weightedFiltrationIdeal (m : ℕ) (q : S) (n : ℕ) : Ideal (MvPowerSeries (Fin m) S) where
  carrier := {f | ∀ e, q ^ (n - e.degree) ∣ coeff e f}
  add_mem' := fun {a b} ha hb e => by rw [map_add]; exact dvd_add (ha e) (hb e)
  zero_mem' := fun e => by simp
  smul_mem' := fun c f hf e => by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_left ((pow_dvd_pow q ?_).trans (hf x.2)) _
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hd : e.degree = x.1.degree + x.2.degree := by rw [← hx', map_add]
    omega

theorem mem_weightedFiltrationIdeal {q : S} {n : ℕ} {f : MvPowerSeries (Fin m) S} :
    f ∈ weightedFiltrationIdeal m q n ↔ ∀ e, q ^ (n - e.degree) ∣ coeff e f := Iff.rfl

theorem weightedFiltrationIdeal_mul_le (q : S) (a b : ℕ) : weightedFiltrationIdeal m q a * weightedFiltrationIdeal m q b ≤ weightedFiltrationIdeal m q (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg
  refine mem_weightedFiltrationIdeal.2 fun e => ?_
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hd : e.degree = x.1.degree + x.2.degree := by rw [← hx', map_add]
  have h1 : a + b - e.degree ≤ (a - x.1.degree) + (b - x.2.degree) := by omega
  refine (pow_dvd_pow q h1).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (mem_weightedFiltrationIdeal.1 hf x.1) (mem_weightedFiltrationIdeal.1 hg x.2)

theorem pow_le_weightedFiltrationIdeal (q : S) (I : Ideal (MvPowerSeries (Fin m) S)) (hI : I ≤ weightedFiltrationIdeal m q 1) (n : ℕ) : I ^ n ≤ weightedFiltrationIdeal m q n := by
  induction n with
  | zero => exact fun f _ => mem_weightedFiltrationIdeal.2 fun e => by simp
  | succ n ih => rw [pow_succ]; exact (Ideal.mul_mono ih hI).trans (weightedFiltrationIdeal_mul_le q n 1)

theorem X_mem_weightedFiltrationIdeal_one (q : S) (i : Fin m) : (X i : MvPowerSeries (Fin m) S) ∈ weightedFiltrationIdeal m q 1 := by
  refine mem_weightedFiltrationIdeal.2 fun e => ?_
  classical
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem C_mem_weightedFiltrationIdeal_one (q : S) : (C q : MvPowerSeries (Fin m) S) ∈ weightedFiltrationIdeal m q 1 := by
  refine mem_weightedFiltrationIdeal.2 fun e => ?_
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem idealOfConstAndVars_le_weightedFiltrationIdeal (q : S) : idealOfConstAndVars m q ≤ weightedFiltrationIdeal m q 1 :=
  Ideal.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact C_mem_weightedFiltrationIdeal_one q
    · exact X_mem_weightedFiltrationIdeal_one q i)

theorem coeff_eq_zero_of_mem_idealOfVars_pow {f : MvPowerSeries (Fin m) S} {n : ℕ} (hf : f ∈ idealOfVars m S ^ n)
    (e : Fin m →₀ ℕ) (he : e.degree < n) : coeff e f = 0 := by
  have h1 : idealOfVars m S ≤ weightedFiltrationIdeal m (0 : S) 1 := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact X_mem_weightedFiltrationIdeal_one 0 i)
  have := mem_weightedFiltrationIdeal.1 (pow_le_weightedFiltrationIdeal 0 _ h1 n hf) e
  rwa [zero_pow (by omega), zero_dvd_iff] at this

theorem mem_idealOfVars_pow_of_coeff_eq_zero {f : MvPowerSeries (Fin m) S} {n : ℕ} (hf : ∀ e : Fin m →₀ ℕ, e.degree < n → coeff e f = 0) :
    f ∈ idealOfVars m S ^ n := by
  have hle : Ideal.map (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := S))
      (MvPolynomial.idealOfVars (Fin m) S) ≤ idealOfVars m S := by
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show ((MvPolynomial.X i : MvPolynomial (Fin m) S) : MvPowerSeries (Fin m) S) ∈ idealOfVars m S
    rw [MvPolynomial.coe_X]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hmap : ∀ (l : ℕ) (g : MvPolynomial (Fin m) S), g ∈ MvPolynomial.idealOfVars (Fin m) S ^ l →
      (g : MvPowerSeries (Fin m) S) ∈ idealOfVars m S ^ l := fun l g hg =>
    Ideal.pow_right_mono hle l (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hg)
  let P : ℕ → MvPowerSeries (Fin m) S := fun K => ((truncTotal K f : MvPolynomial (Fin m) S) : MvPowerSeries (Fin m) S)
  have hC : ∀ {a b : ℕ}, a ≤ b →
      P a ≡ P b [SMOD (idealOfVars m S ^ a • ⊤ : Submodule (MvPowerSeries (Fin m) S) (MvPowerSeries (Fin m) S))] := by
    intro a b hab
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have := hmap a _ (truncTotal_sub_truncTotal_mem_pow_idealOfVars (le_refl a) hab f)
    rw [show P a - P b = ((truncTotal a f - truncTotal b f : MvPolynomial (Fin m) S) : MvPowerSeries (Fin m) S) from
      (map_sub MvPolynomial.coeToMvPowerSeries.ringHom _ _).symm]
    exact this
  have hcomp : IsAdicComplete (idealOfVars m S) (MvPowerSeries (Fin m) S) := inferInstance
  obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec hC
  have hLf : L = f := by
    ext e
    have h1 := hL (e.degree + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 := coeff_eq_zero_of_mem_idealOfVars_pow h1 e (by omega)
    rw [map_sub, sub_eq_zero] at h2
    rw [← h2]
    simp only [P, MvPolynomial.coeff_coe]
    exact coeff_truncTotal f (by omega)
  have hP : P n = 0 := by
    have : truncTotal n f = 0 := by
      ext x
      rw [coeff_truncTotal_eq_ite]
      split_ifs with h
      · rw [hf x h]; rfl
      · rfl
    simp only [P, this, MvPolynomial.coe_zero]
  have h3 := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hP, zero_sub, neg_mem_iff, hLf] at h3
  exact h3

theorem weightedFiltrationIdeal_le_pow (q : S) (n : ℕ) : weightedFiltrationIdeal m q n ≤ idealOfConstAndVars m q ^ n := by
  intro f hf
  have hsub : idealOfVars m S ≤ idealOfConstAndVars m q := Ideal.span_mono (Set.subset_insert _ _)
  have hT : f - (truncTotal n f : MvPowerSeries (Fin m) S) ∈ idealOfVars m S ^ n := by
    apply mem_idealOfVars_pow_of_coeff_eq_zero
    intro e he
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal f he, sub_self]
  have hP : (truncTotal n f : MvPowerSeries (Fin m) S) ∈ idealOfConstAndVars m q ^ n := by
    rw [(truncTotal n f).as_sum]
    change MvPolynomial.coeToMvPowerSeries.ringHom (∑ x ∈ _, _) ∈ _
    rw [map_sum]
    refine Ideal.sum_mem _ fun x hx => ?_
    change ((MvPolynomial.monomial x ((truncTotal n f).coeff x) : MvPolynomial (Fin m) S) :
      MvPowerSeries (Fin m) S) ∈ _
    rw [MvPolynomial.coe_monomial]
    have hxd : x.degree < n := by
      by_contra h
      exact (MvPolynomial.mem_support_iff.1 hx) (coeff_truncTotal_eq_zero f (not_lt.1 h))
    obtain ⟨c, hc⟩ := mem_weightedFiltrationIdeal.1 hf x
    rw [coeff_truncTotal f hxd, hc]
    have hmono : (monomial x (q ^ (n - x.degree) * c) : MvPowerSeries (Fin m) S) =
        C q ^ (n - x.degree) * monomial x c := by
      classical
      ext e
      rw [← map_pow, coeff_C_mul, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have key : C q ^ (n - x.degree) * (monomial x c : MvPowerSeries (Fin m) S) ∈
        idealOfConstAndVars m q ^ ((n - x.degree) + x.degree) := by
      rw [pow_add]
      refine Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) _)
        (Ideal.pow_right_mono hsub _ (mem_idealOfVars_pow_of_coeff_eq_zero fun e he => ?_))
      classical
      rw [coeff_monomial, if_neg]
      rintro rfl
      exact lt_irrefl _ he
    rw [hmono]
    rwa [Nat.sub_add_cancel hxd.le] at key
  have := Ideal.add_mem _ (Ideal.pow_right_mono hsub n hT) hP
  simpa using this

theorem isAdicComplete_idealOfConstAndVars (q : S) (hS : IsAdicComplete (Ideal.span {q}) S) :
    IsAdicComplete (idealOfConstAndVars m q) (MvPowerSeries (Fin m) S) := by
  have hJ : ∀ n, idealOfConstAndVars m q ^ n ≤ weightedFiltrationIdeal m q n := fun n => pow_le_weightedFiltrationIdeal q _ (idealOfConstAndVars_le_weightedFiltrationIdeal q) n
  have hsm : ∀ (n : ℕ) (f g : MvPowerSeries (Fin m) S),
      f ≡ g [SMOD (idealOfConstAndVars m q ^ n • ⊤ : Submodule (MvPowerSeries (Fin m) S) (MvPowerSeries (Fin m) S))] ↔
        f - g ∈ idealOfConstAndVars m q ^ n := by
    intro n f g
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have H : IsHausdorff (idealOfConstAndVars m q) (MvPowerSeries (Fin m) S) := ⟨fun f hf => by
    ext e
    have h0 : coeff e f = 0 := hS.toIsHausdorff.haus _ fun k => by
      rw [PBasisPair.smodEq_span_pow_iff_dvd_sub, sub_zero]
      have h1 : f ∈ idealOfConstAndVars m q ^ (k + e.degree) := by simpa using (hsm _ f 0).1 (hf _)
      simpa using mem_weightedFiltrationIdeal.1 (hJ _ h1) e
    simpa using h0⟩
  have P : IsPrecomplete (idealOfConstAndVars m q) (MvPowerSeries (Fin m) S) := ⟨fun f hf => by
    have hc : ∀ e : Fin m →₀ ℕ, ∃ L : S, ∀ n,
        coeff e (f (n + e.degree)) ≡ L [SMOD (Ideal.span {q} ^ n • ⊤ : Submodule S S)] := by
      intro e
      refine hS.toIsPrecomplete.prec (f := fun n => coeff e (f (n + e.degree))) ?_
      intro a b hab
      rw [PBasisPair.smodEq_span_pow_iff_dvd_sub]
      have h1 := (hsm _ _ _).1 (hf (show a + e.degree ≤ b + e.degree by omega))
      simpa [map_sub] using mem_weightedFiltrationIdeal.1 (hJ _ h1) e
    choose L hL using hc
    let L' : MvPowerSeries (Fin m) S := L
    have hL' : ∀ e, coeff e L' = L e := fun e => rfl
    refine ⟨L', fun n => ?_⟩
    rw [hsm]
    apply weightedFiltrationIdeal_le_pow q n
    refine mem_weightedFiltrationIdeal.2 fun e => ?_
    by_cases he : e.degree ≤ n
    · have := (PBasisPair.smodEq_span_pow_iff_dvd_sub _ _ _ _).1 (hL e (n - e.degree))
      rw [Nat.sub_add_cancel he] at this
      rw [map_sub, hL']
      exact this
    · rw [show n - e.degree = 0 by omega, pow_zero]
      exact one_dvd _⟩
  exact {}

end WeightedFiltrationFrobeniusLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
