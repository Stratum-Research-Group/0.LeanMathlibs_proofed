import Desingularization.LogResolution.FFiniteResolution.PBasis.ReducedPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness MvPolynomial

universe u

section
variable {C : Type u} [CommRing C]

theorem quotient_mk_span_pow_eq_iff_dvd_sub {ζ : C} {k : ℕ} {x y : C} :
    Ideal.Quotient.mk (Ideal.span {ζ ^ k}) x = Ideal.Quotient.mk _ y ↔ ζ ^ k ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem pow_dvd_of_quotient_mk_eq_zero {ζ : C} {k : ℕ} {x : C} (h : Ideal.Quotient.mk (Ideal.span {ζ ^ k}) x = 0) : ζ ^ k ∣ x := by
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h

theorem eq_of_pow_mul_eq_pow_mul {ζ : C} (hζ : ζ ∈ nonZeroDivisors C) (n : ℕ) {x y : C} (h : ζ ^ n * x = ζ ^ n * y) :
    x = y := by
  have hn : ζ ^ n ∈ nonZeroDivisors C := pow_mem hζ n
  have := (mem_nonZeroDivisors_iff_right.1 hn) (x - y) (by rw [sub_mul, mul_comm x, mul_comm y, h, sub_self])
  exact sub_eq_zero.1 this

theorem pow_sub_dvd_of_mul_eq_pow {ζ : C} (hζ : ζ ∈ nonZeroDivisors C) {d u D : C} {e K : ℕ} (hd : d * u = ζ ^ e)
    (h : ζ ^ K ∣ d * D) (heK : e ≤ K) : ζ ^ (K - e) ∣ D := by
  obtain ⟨y, hy⟩ := h
  refine ⟨u * y, eq_of_pow_mul_eq_pow_mul hζ e ?_⟩
  have hK : ζ ^ K = ζ ^ e * ζ ^ (K - e) := by rw [← pow_add, Nat.add_sub_cancel' heK]
  calc ζ ^ e * D = u * (d * D) := by rw [← hd]; ring
    _ = ζ ^ e * (ζ ^ (K - e) * (u * y)) := by rw [hy, hK]; ring

theorem sModEq_span_pow_iff_dvd_sub {ζ : C} {n : ℕ} {x y : C} :
    x ≡ y [SMOD ((Ideal.span {ζ}) ^ n • ⊤ : Submodule C C)] ↔ ζ ^ n ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable (p : ℕ) [Fact p.Prime] [CharP C p]

noncomputable def frobeniusQuotientPow (ζ : C) (k : ℕ) : C ⧸ Ideal.span {ζ ^ k} →+* C ⧸ Ideal.span {ζ ^ (p * k)} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (frobenius C p)) (by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, frobenius_def, mul_pow,
      ← pow_mul, mul_comm k p]
    exact dvd_mul_right _ _)

theorem frobeniusQuotientPow_mk (ζ : C) (k : ℕ) (c : C) :
    frobeniusQuotientPow p ζ k (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (c ^ p) := rfl

end

section
variable {A C : Type u} [CommRing A] [CommRing C] {ι : Type}

def ReducesToRingHomModPow (τ : ι → A) (j : A) (ζ : C) (τs : ι → C) (m k : ℕ) (f : A → C) : Prop :=
  ∃ g : A →+* C ⧸ Ideal.span {ζ ^ k}, (∀ a, Ideal.Quotient.mk _ (f a) = g a) ∧
    (∀ i, Ideal.Quotient.mk _ (τs i) = g (τ i)) ∧ ∃ js : C, Ideal.Quotient.mk _ js = g j ∧ js ∣ ζ ^ m

variable {τ : ι → A} {j : A} {ζ : C} {τs : ι → C} {m k : ℕ} {f : A → C}

theorem ReducesToRingHomModPow.dvd_map_add_sub (h : ReducesToRingHomModPow τ j ζ τs m k f) (a b : A) : ζ ^ k ∣ f (a + b) - (f a + f b) := by
  obtain ⟨g, hg, -, -⟩ := h
  rw [← quotient_mk_span_pow_eq_iff_dvd_sub, map_add, hg, hg, hg, map_add]

theorem ReducesToRingHomModPow.dvd_map_mul_sub (h : ReducesToRingHomModPow τ j ζ τs m k f) (a b : A) : ζ ^ k ∣ f (a * b) - f a * f b := by
  obtain ⟨g, hg, -, -⟩ := h
  rw [← quotient_mk_span_pow_eq_iff_dvd_sub, map_mul, hg, hg, hg, map_mul]

theorem ReducesToRingHomModPow.dvd_map_one_sub (h : ReducesToRingHomModPow τ j ζ τs m k f) : ζ ^ k ∣ f 1 - 1 := by
  obtain ⟨g, hg, -, -⟩ := h
  rw [← quotient_mk_span_pow_eq_iff_dvd_sub, map_one, hg, map_one]

theorem ReducesToRingHomModPow.dvd_map_zero (h : ReducesToRingHomModPow τ j ζ τs m k f) : ζ ^ k ∣ f 0 := by
  obtain ⟨g, hg, -, -⟩ := h
  have := (quotient_mk_span_pow_eq_iff_dvd_sub (ζ := ζ) (k := k) (x := f 0) (y := 0)).1 (by rw [hg, map_zero, map_zero])
  simpa using this

theorem ReducesToRingHomModPow.dvd_map_basis_sub (h : ReducesToRingHomModPow τ j ζ τs m k f) (i : ι) : ζ ^ k ∣ f (τ i) - τs i := by
  obtain ⟨g, hg, hτ, -⟩ := h
  rw [← quotient_mk_span_pow_eq_iff_dvd_sub, hg, hτ]

end

section
variable (p : ℕ) [hpF : Fact p.Prime] {A C : Type u} [CommRing A] [CommRing C] [CharP A p] [CharP C p]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_reducesToRingHomModPow_succ (τ : ι → A) (j : A) (hind : IsPIndependent p τ)
    (hj : ∀ a : A, ∃ b : (ι → Fin p) → A, j ^ p * a = ∑ I, pMonomial p τ I * b I ^ p)
    (ζ : C) (hcomp : IsAdicComplete (Ideal.span {ζ}) C) (hζ : ζ ∈ nonZeroDivisors C) (τs : ι → C) (m k : ℕ)
    (hm : 1 ≤ m) (hk : 3 * p * m ≤ k) (f : A → C) (hf : ReducesToRingHomModPow τ j ζ τs m k f) :
    ∃ f₁ : A → C, ReducesToRingHomModPow τ j ζ τs m (k + 1) f₁ ∧ ∀ a, ζ ^ (k - p * m) ∣ f₁ a - f a := by
  obtain ⟨g, hfg, hτg, js, hjs, u, hu⟩ := hf
  have hp : 2 ≤ p := hpF.out.two_le
  have hp0 : 0 < p := by omega
  have hpm : p * m ≤ k := by nlinarith
  have hpmk : p * m ≤ p * k := Nat.mul_le_mul_left p (by nlinarith)
  have hpmk2 : p * m + p * m ≤ p * k := by nlinarith
  have a1 : k + 1 ≤ p * k - p * m := by
    have : p * m + (k + 1) ≤ p * k := by nlinarith
    omega
  have a2 : k + 1 ≤ p * k - (p * m + p * m) := by
    have : p * m + p * m + (k + 1) ≤ p * k := by nlinarith
    omega
  have a3 : m + 1 ≤ k - p * m := by
    have : p * m + (m + 1) ≤ k := by nlinarith
    omega
  have hjsu : js ^ p * u ^ p = ζ ^ (p * m) := by rw [← mul_pow, ← hu, ← pow_mul, mul_comm]
  have hjsu2 : (js ^ p * js ^ p) * (u ^ p * u ^ p) = ζ ^ (p * m + p * m) := by
    rw [pow_add, ← hjsu]; ring
  let Ψ : MvPolynomial ι A →+* A := eval₂Hom (frobenius A p) τ
  let E : MvPolynomial ι A →+* C ⧸ Ideal.span {ζ ^ (p * k)} :=
    eval₂Hom ((frobeniusQuotientPow p ζ k).comp g) (fun i => Ideal.Quotient.mk _ (τs i))
  have hEC : E (MvPolynomial.C j) = Ideal.Quotient.mk _ (js ^ p) := by
    simp only [E, eval₂Hom_C, RingHom.comp_apply, ← hjs, frobeniusQuotientPow_mk]
  have hEX : ∀ i, E (X i) = Ideal.Quotient.mk _ (τs i) := by
    intro i; simp only [E, eval₂Hom_X']
  have hΨC : Ψ (MvPolynomial.C j) = j ^ p := by simp [Ψ, frobenius_def]
  have hΨX : ∀ i, Ψ (X i) = τ i := by intro i; simp [Ψ]
  have hker : ∀ P, Ψ P = 0 → E P = 0 := by
    intro P hP
    refine apply_eq_zero_of_injective_on_reducedPoly p hp0 τ Ψ E ?_ ?_ ?_ P hP
    · intro i; simp [Ψ, frobenius_def]
    · intro i
      simp only [E, map_sub, map_pow, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply, ← hτg, frobeniusQuotientPow_mk]
      simp
    · intro a ha; apply hind a; rw [← ha, eval₂Hom_reducedPoly]; simp [pMonomial, frobenius_def]
  have hle : Ideal.span {ζ ^ (p * k)} ≤ Ideal.span {ζ ^ k} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ζ (by nlinarith))
  have hfac : (Ideal.Quotient.factor hle).comp E = g.comp Ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g a)
      simp only [RingHom.comp_apply, E, Ψ, eval₂Hom_C, frobenius_def, map_pow, ← hc, frobeniusQuotientPow_mk,
        Ideal.Quotient.factor_mk]
    · intro i; simp [E, Ψ, hτg]
  choose b hb using hj
  let P : A → MvPolynomial ι A := fun a => reducedPoly p (b a)
  have hΨP : ∀ a, Ψ (P a) = j ^ p * a := by
    intro a; simp only [P, Ψ]; rw [eval₂Hom_reducedPoly, hb a]; simp [pMonomial, frobenius_def]
  choose e he using fun a => Ideal.Quotient.mk_surjective (E (P a))
  have hey : ∀ a, ζ ^ k ∣ e a - js ^ p * f a := by
    intro a
    rw [← quotient_mk_span_pow_eq_iff_dvd_sub]
    have h1 := congrArg (fun r => r (P a)) hfac
    simp only [RingHom.comp_apply, ← he, Ideal.Quotient.factor_mk, hΨP] at h1
    rw [h1, map_mul, map_mul, map_pow, map_pow, hfg, hjs]
  choose y hy using hey
  let f₁ : A → C := fun a => f a + u ^ p * ζ ^ (k - p * m) * y a
  have hf₁ : ∀ a, js ^ p * f₁ a = e a := by
    intro a
    have h2 : js ^ p * (u ^ p * ζ ^ (k - p * m) * y a) = ζ ^ k * y a := by
      rw [show js ^ p * (u ^ p * ζ ^ (k - p * m) * y a) = (js ^ p * u ^ p) * ζ ^ (k - p * m) * y a by ring,
        hjsu, ← pow_add, Nat.add_sub_cancel' hpm]
    simp only [f₁]; rw [mul_add, h2]; linear_combination -(hy a)
  have fin1 : ∀ {D : C}, ζ ^ (p * k) ∣ js ^ p * D → ζ ^ (k + 1) ∣ D :=
    fun h => (pow_dvd_pow ζ a1).trans (pow_sub_dvd_of_mul_eq_pow hζ hjsu h hpmk)
  have hadd : ∀ a b, ζ ^ (k + 1) ∣ f₁ (a + b) - (f₁ a + f₁ b) := by
    intro a b; apply fin1
    rw [show js ^ p * (f₁ (a + b) - (f₁ a + f₁ b)) = js ^ p * f₁ (a + b) - (js ^ p * f₁ a + js ^ p * f₁ b) by ring,
      hf₁, hf₁, hf₁]
    apply pow_dvd_of_quotient_mk_eq_zero
    rw [map_sub, map_add, he, he, he, ← map_add, ← map_sub]
    apply hker; rw [map_sub, map_add, hΨP, hΨP, hΨP]; ring
  have hmul : ∀ a b, ζ ^ (k + 1) ∣ f₁ (a * b) - f₁ a * f₁ b := by
    intro a b
    have h0 : ζ ^ (p * k) ∣ (js ^ p * js ^ p) * (f₁ (a * b) - f₁ a * f₁ b) := by
      rw [show (js ^ p * js ^ p) * (f₁ (a * b) - f₁ a * f₁ b) =
          js ^ p * (js ^ p * f₁ (a * b)) - (js ^ p * f₁ a) * (js ^ p * f₁ b) by ring, hf₁, hf₁, hf₁]
      apply pow_dvd_of_quotient_mk_eq_zero
      rw [map_sub, map_mul, map_mul, he, he, he, ← hEC, ← map_mul, ← map_mul, ← map_sub]
      apply hker; rw [map_sub, map_mul, map_mul, hΨP, hΨP, hΨP, hΨC]; ring
    exact (pow_dvd_pow ζ a2).trans (pow_sub_dvd_of_mul_eq_pow hζ hjsu2 h0 hpmk2)
  have hone : ζ ^ (k + 1) ∣ f₁ 1 - 1 := by
    apply fin1
    rw [mul_sub, hf₁, mul_one]
    apply pow_dvd_of_quotient_mk_eq_zero
    rw [map_sub, he, ← hEC, ← map_sub]
    apply hker; rw [map_sub, hΨP, hΨC]; ring
  have hzero : ζ ^ (k + 1) ∣ f₁ 0 := by
    have := @fin1 (f₁ 0)
    apply this
    rw [hf₁]
    apply pow_dvd_of_quotient_mk_eq_zero
    rw [he]
    apply hker; rw [hΨP]; ring
  have htau : ∀ i, ζ ^ (k + 1) ∣ τs i - f₁ (τ i) := by
    intro i
    rw [← dvd_neg, neg_sub]
    apply fin1
    rw [mul_sub, hf₁]
    apply pow_dvd_of_quotient_mk_eq_zero
    rw [map_sub, he, map_mul, ← hEC, ← hEX, ← map_mul, ← map_sub]
    apply hker; rw [map_sub, map_mul, hΨP, hΨC, hΨX]; ring
  let g₁ : A →+* C ⧸ Ideal.span {ζ ^ (k + 1)} :=
    { toFun := fun a => Ideal.Quotient.mk _ (f₁ a)
      map_one' := by rw [← map_one (Ideal.Quotient.mk (Ideal.span {ζ ^ (k + 1)})), quotient_mk_span_pow_eq_iff_dvd_sub]; exact hone
      map_mul' := fun a b => by rw [← map_mul, quotient_mk_span_pow_eq_iff_dvd_sub]; exact hmul a b
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (Ideal.span {ζ ^ (k + 1)})), quotient_mk_span_pow_eq_iff_dvd_sub, sub_zero]; exact hzero
      map_add' := fun a b => by rw [← map_add, quotient_mk_span_pow_eq_iff_dvd_sub]; exact hadd a b }
  have hclose : ∀ a, ζ ^ (k - p * m) ∣ f₁ a - f a := fun a => ⟨u ^ p * y a, by simp only [f₁]; ring⟩
  refine ⟨f₁, ⟨g₁, fun a => rfl, fun i => quotient_mk_span_pow_eq_iff_dvd_sub.2 (htau i), f₁ j, rfl, ?_⟩, hclose⟩
  have hfj : ζ ^ k ∣ f j - js := by rw [← quotient_mk_span_pow_eq_iff_dvd_sub, hfg, hjs]
  have hd : ζ ^ (m + 1) ∣ f₁ j - js := by
    have : f₁ j - js = (f₁ j - f j) + (f j - js) := by ring
    rw [this]
    exact dvd_add ((pow_dvd_pow ζ a3).trans (hclose j)) ((pow_dvd_pow ζ (by omega)).trans hfj)
  obtain ⟨z, hz⟩ := hd
  have hunit : IsUnit (ζ * (u * z) + 1) := by
    have hmem := IsAdicComplete.le_jacobson_bot (I := Ideal.span {ζ}) (Ideal.mem_span_singleton_self ζ)
    exact Ideal.mem_jacobson_bot.1 hmem (u * z)
  obtain ⟨w, hw⟩ := hunit
  have hf1j : f₁ j = js * ↑w := by
    rw [hw, mul_add, mul_one]; linear_combination hz + z * ζ * hu
  exact dvd_trans ⟨↑w⁻¹, by rw [hf1j, Units.mul_inv_cancel_right]⟩ ⟨u, hu⟩

end

section
variable (p : ℕ) [hpF : Fact p.Prime]

theorem existsLiftModPowOfPIndepConductor : ExistsLiftModPowOfPIndepConductor.{u} p := by
  intro A C _ _ _ _ _ ι _ _ τ j hind hj0 hj ζ hcomp hζ M m hm hM φ₀ τs js hτs hjs hjsd
  have hp : 2 ≤ p := hpF.out.two_le
  have hpmM : p * m ≤ M := by nlinarith
  let f₀ : A → C := fun a => Function.surjInv Ideal.Quotient.mk_surjective (φ₀ a)
  have hf₀g : ∀ a, Ideal.Quotient.mk _ (f₀ a) = φ₀ a := fun a => Function.surjInv_eq _ _
  have good0 : ReducesToRingHomModPow τ j ζ τs m M f₀ := ⟨φ₀, hf₀g, hτs, js, hjs, hjsd⟩
  have step : ∀ (n : ℕ) (f : A → C), ReducesToRingHomModPow τ j ζ τs m (M + n) f →
      ∃ f₁ : A → C, ReducesToRingHomModPow τ j ζ τs m (M + n + 1) f₁ ∧ ∀ a, ζ ^ (M + n - p * m) ∣ f₁ a - f a :=
    fun n f hf => exists_reducesToRingHomModPow_succ p τ j hind hj ζ hcomp hζ τs m (M + n) hm (by omega) f hf
  choose! F hF1 hF2 using step
  let s : ℕ → A → C := fun n => Nat.rec f₀ (fun n f => F n f) n
  have hsS : ∀ n, s (n + 1) = F n (s n) := fun n => rfl
  have hgood : ∀ n, ReducesToRingHomModPow τ j ζ τs m (M + n) (s n) := by
    intro n
    induction n with
    | zero => exact good0
    | succ n ih => rw [hsS]; exact hF1 n _ ih
  have hclose : ∀ n a, ζ ^ (M + n - p * m) ∣ s (n + 1) a - s n a := fun n a => by
    rw [hsS]; exact hF2 n _ (hgood n) a
  have tele : ∀ i n, i ≤ n → ∀ a, ζ ^ (M + i - p * m) ∣ s n a - s i a := by
    intro i n hin a
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n hin ih =>
      have : s (n + 1) a - s i a = (s (n + 1) a - s n a) + (s n a - s i a) := by ring
      rw [this]
      exact dvd_add ((pow_dvd_pow ζ (by omega)).trans (hclose n a)) ih
  have D : ∀ x : C, (∀ n : ℕ, ζ ^ n ∣ x) → x = 0 := by
    intro x hx
    apply hcomp.toIsHausdorff.haus' x
    intro n; rw [sModEq_span_pow_iff_dvd_sub, sub_zero]; exact hx n
  have hlim : ∀ a, ∃ L : C, ∀ n : ℕ, ζ ^ n ∣ s n a - L := by
    intro a
    obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec' (fun n => s n a) (fun {i n} hin => by
      rw [sModEq_span_pow_iff_dvd_sub, ← neg_sub, dvd_neg]
      exact (pow_dvd_pow ζ (by omega)).trans (tele i n hin a))
    exact ⟨L, fun n => sModEq_span_pow_iff_dvd_sub.1 (hL n)⟩
  choose L hL using hlim
  have lo : ∀ n : ℕ, ∀ {x : C}, ζ ^ (M + n) ∣ x → ζ ^ n ∣ x := fun n x h => (pow_dvd_pow ζ (by omega)).trans h
  let φ : A →+* C :=
    { toFun := L
      map_one' := sub_eq_zero.1 (D _ fun n => by
        have : L 1 - 1 = (s n 1 - 1) - (s n 1 - L 1) := by ring
        rw [this]; exact dvd_sub (lo n (hgood n).dvd_map_one_sub) (hL 1 n))
      map_mul' := fun a b => sub_eq_zero.1 (D _ fun n => by
        have : L (a * b) - L a * L b = (s n (a * b) - s n a * s n b) - (s n (a * b) - L (a * b)) +
            s n a * (s n b - L b) + L b * (s n a - L a) := by ring
        rw [this]
        exact dvd_add (dvd_add (dvd_sub (lo n ((hgood n).dvd_map_mul_sub a b)) (hL _ n)) (dvd_mul_of_dvd_right (hL b n) _))
          (dvd_mul_of_dvd_right (hL a n) _))
      map_zero' := sub_eq_zero.1 (D _ fun n => by
        have : L 0 - 0 = s n 0 - (s n 0 - L 0) := by ring
        rw [this]; exact dvd_sub (lo n (hgood n).dvd_map_zero) (hL 0 n))
      map_add' := fun a b => sub_eq_zero.1 (D _ fun n => by
        have : L (a + b) - (L a + L b) = (s n (a + b) - (s n a + s n b)) - (s n (a + b) - L (a + b)) +
            (s n a - L a) + (s n b - L b) := by ring
        rw [this]
        exact dvd_add (dvd_add (dvd_sub (lo n ((hgood n).dvd_map_add_sub a b)) (hL _ n)) (hL a n)) (hL b n)) }
  refine ⟨φ, fun i => sub_eq_zero.1 (D _ fun n => ?_), fun a c hc => ?_⟩
  · show ζ ^ n ∣ L (τ i) - τs i
    have : L (τ i) - τs i = (s n (τ i) - τs i) - (s n (τ i) - L (τ i)) := by ring
    rw [this]; exact dvd_sub (lo n ((hgood n).dvd_map_basis_sub i)) (hL _ n)
  · rw [Ideal.mem_span_singleton]
    show ζ ^ (M - p * m) ∣ L a - c
    have h0 : ζ ^ M ∣ s 0 a - c := by rw [← quotient_mk_span_pow_eq_iff_dvd_sub, hc]; exact hf₀g a
    have : L a - c = (s (M - p * m) a - s 0 a) - (s (M - p * m) a - L a) + (s 0 a - c) := by ring
    rw [this]
    refine dvd_add (dvd_sub ?_ (hL a _)) ((pow_dvd_pow ζ (Nat.sub_le _ _)).trans h0)
    simpa using tele 0 (M - p * m) (Nat.zero_le _) a

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
