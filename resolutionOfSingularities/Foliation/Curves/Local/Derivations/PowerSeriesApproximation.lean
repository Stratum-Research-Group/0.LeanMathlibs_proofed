import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPowerSeries

universe u

namespace Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

section PS
variable {σ R : Type*} [CommRing R]

def degreeGeIdeal (N : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ m : σ →₀ ℕ, m.degree < N → coeff m f = 0}
  add_mem' := by
    intro a b ha hb m hm
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [map_add, ha m hm, hb m hm, add_zero]
  zero_mem' := by intro m _; simp
  smul_mem' := by
    classical
    intro g f hf m hm
    simp only [Set.mem_ofPred_eq] at hf
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have : p.2.degree ≤ m.degree := by rw [← hp, map_add]; omega
    rw [hf p.2 (by omega), MulZeroClass.mul_zero]

theorem mem_degreeGeIdeal {N : ℕ} {f : MvPowerSeries σ R} :
    f ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ R)) ↔ ∀ m : σ →₀ ℕ, m.degree < N → coeff m f = 0 := Iff.rfl

theorem coeff_eq_zero_of_mem_span_X_pow (n : ℕ) {φ : MvPowerSeries σ R}
    (hφ : φ ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ n) (m : σ →₀ ℕ)
    (hm : m.degree < n) : coeff m φ = 0 := by
  classical
  induction n generalizing φ m with
  | zero => exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ] at hφ
    refine Submodule.mul_induction_on (C := fun φ => ∀ m : σ →₀ ℕ, m.degree < n + 1 →
      coeff m φ = 0) hφ ?_ ?_ m hm
    · intro a ha b hb m hm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hp, map_add]
      by_cases h2 : p.2 = 0
      · have hb0 : constantCoeff b = 0 := by
          have hle : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤
              RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
            rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
          exact hle hb
        rw [h2, coeff_zero_eq_constantCoeff_apply, hb0, MulZeroClass.mul_zero]
      · have : 1 ≤ p.2.degree := by
          rw [Nat.one_le_iff_ne_zero]; intro h0
          exact h2 ((Finsupp.degree_eq_zero_iff _).mp h0)
        rw [ih ha p.1 (by omega), MulZeroClass.zero_mul]
    · intro a b ha hb m hm
      rw [map_add, ha m hm, hb m hm, add_zero]

theorem span_X_pow_le_degreeGeIdeal (n : ℕ) :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ n ≤ degreeGeIdeal n :=
  fun _ hφ m hm => coeff_eq_zero_of_mem_span_X_pow n hφ m hm

theorem exists_sub_mvPolynomial_mem_degreeGeIdeal [Fintype σ] (N : ℕ) (g : MvPowerSeries σ R) :
    ∃ Q : MvPolynomial σ R, g - (Q : MvPowerSeries σ R) ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ R)) := by
  classical
  refine ⟨trunc' R (Finsupp.equivFunOnFinite.symm fun _ => N) g, fun m hm => ?_⟩
  have hle : m ≤ Finsupp.equivFunOnFinite.symm fun _ => N := fun i => by
    have e : (Finsupp.equivFunOnFinite.symm fun _ : σ => N) i = N := by simp
    rw [e]
    exact ((Finsupp.le_degree i m).trans hm.le)
  rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc', if_pos hle, sub_self]

end PS

theorem mem_of_forall_mem_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M I : Ideal R)
    (hM : M ≠ ⊤) {h : R} (hh : ∀ n, h ∈ I ⊔ M ^ n) : h ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) M hM
  have hmem : Ideal.Quotient.mk I h ∈ (⨅ i, M ^ i • ⊤ : Submodule R (R ⧸ I)) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hh n)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    have : Ideal.Quotient.mk I b = b • Ideal.Quotient.mk I 1 := by
      rw [Algebra.smul_def, map_one, _root_.mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

section Core
variable {κ : Type*} [Field κ] {σ : Type*} [Fintype σ] {A : Type*} [CommRing A]
variable (ev : MvPolynomial σ κ →+* A)

noncomputable def varIdeal : Ideal A := Ideal.span (Set.range fun i => ev (MvPolynomial.X i))

theorem ev_X_mem_varIdeal (i : σ) : ev (MvPolynomial.X i) ∈ varIdeal ev := Ideal.subset_span ⟨i, rfl⟩

theorem ev_sub_constantCoeff_mem_varIdeal (Q : MvPolynomial σ κ) :
    ev Q - ev (MvPolynomial.C (MvPolynomial.constantCoeff Q)) ∈ varIdeal ev := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : ev (p + q) - ev (MvPolynomial.C (MvPolynomial.constantCoeff (p + q))) =
        (ev p - ev (MvPolynomial.C (MvPolynomial.constantCoeff p))) +
        (ev q - ev (MvPolynomial.C (MvPolynomial.constantCoeff q))) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.constantCoeff_X, MulZeroClass.mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (ev_X_mem_varIdeal ev i)

theorem ev_monomial_mem_varIdeal_pow (m : σ →₀ ℕ) (c : κ) :
    ev (MvPolynomial.monomial m c) ∈ varIdeal ev ^ m.degree := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i e f _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, map_add,
      Finsupp.degree_single, pow_add]
    exact Ideal.mul_mem_mul ih (Ideal.pow_mem_pow (ev_X_mem_varIdeal ev i) e)

variable {ev}

theorem exists_linear_approx_mod_varIdeal_sq (hres : ∀ a : A, ∃ c : κ, a - ev (MvPolynomial.C c) ∈ varIdeal ev) {b : A}
    (hb : b ∈ varIdeal ev) :
    ∃ Q : MvPolynomial σ κ, b - ev Q ∈ varIdeal ev ^ 2 ∧ ev Q ∈ varIdeal ev := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
  choose Q hQ using fun e => hres (f e)
  refine ⟨∑ e, MvPolynomial.C (Q e) * MvPolynomial.X e, ?_, ?_⟩
  · rw [map_sum, ← Finset.sum_sub_distrib, pow_two]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [map_mul, ← sub_mul]
    exact Ideal.mul_mem_mul (hQ e) (ev_X_mem_varIdeal ev e)
  · rw [map_sum]
    exact Ideal.sum_mem _ fun e _ => by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (ev_X_mem_varIdeal ev e)

theorem exists_approx_mod_varIdeal_pow_succ (hres : ∀ a : A, ∃ c : κ, a - ev (MvPolynomial.C c) ∈ varIdeal ev) (n : ℕ) :
    ∀ w ∈ varIdeal ev ^ n, ∃ Q : MvPolynomial σ κ, w - ev Q ∈ varIdeal ev ^ (n + 1) := by
  induction n with
  | zero =>
    intro w _
    obtain ⟨c, hc⟩ := hres w
    exact ⟨MvPolynomial.C c, by simpa using hc⟩
  | succ n ih =>
    intro w hw
    rw [pow_succ] at hw
    refine Submodule.mul_induction_on (C := fun w => ∃ Q : MvPolynomial σ κ,
      w - ev Q ∈ varIdeal ev ^ (n + 1 + 1)) hw ?_ ?_
    · intro a ha b hb
      obtain ⟨Qa, hQa⟩ := ih a ha
      obtain ⟨Qb, hQb, hB⟩ := exists_linear_approx_mod_varIdeal_sq hres hb
      refine ⟨Qa * Qb, ?_⟩
      rw [map_mul]
      have hA : ev Qa ∈ varIdeal ev ^ n := by
        have : ev Qa = a - (a - ev Qa) := by ring
        rw [this]; exact Ideal.sub_mem _ ha (Ideal.pow_le_pow_right (Nat.le_succ n) hQa)
      have e : a * b - ev Qa * ev Qb = (a - ev Qa) * (b - ev Qb) +
          (a - ev Qa) * ev Qb + ev Qa * (b - ev Qb) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · have := Ideal.mul_mem_mul hQa hQb
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · have := Ideal.mul_mem_mul hQa hB
        rwa [← pow_succ] at this
      · have := Ideal.mul_mem_mul hA hQb
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
    · intro x y hx hy
      obtain ⟨Qx, hQx⟩ := hx
      obtain ⟨Qy, hQy⟩ := hy
      refine ⟨Qx + Qy, ?_⟩
      rw [map_add]
      have : x + y - (ev Qx + ev Qy) = (x - ev Qx) + (y - ev Qy) := by ring
      rw [this]; exact Ideal.add_mem _ hQx hQy

theorem exists_approx_mod_varIdeal_pow (hres : ∀ a : A, ∃ c : κ, a - ev (MvPolynomial.C c) ∈ varIdeal ev) (n : ℕ) (a : A) :
    ∃ Q : MvPolynomial σ κ, a - ev Q ∈ varIdeal ev ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨Q', hQ'⟩ := exists_approx_mod_varIdeal_pow_succ hres n _ hQ
    refine ⟨Q + Q', ?_⟩
    rw [map_add, ← sub_sub]; exact hQ'

variable {ψ : A →+* MvPowerSeries σ κ}

theorem map_varIdeal_pow_le_degreeGeIdeal (hcomp : ∀ Q, ψ (ev Q) = (Q : MvPowerSeries σ κ)) (n : ℕ) :
    Ideal.map ψ (varIdeal ev ^ n) ≤ degreeGeIdeal n := by
  rw [Ideal.map_pow]
  refine le_trans (Ideal.pow_right_mono ?_ n) (span_X_pow_le_degreeGeIdeal n)
  rw [varIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [hcomp, MvPolynomial.coe_X]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem mem_varIdeal_pow_of_map_mem_degreeGeIdeal (hres : ∀ a : A, ∃ c : κ, a - ev (MvPolynomial.C c) ∈ varIdeal ev)
    (hcomp : ∀ Q, ψ (ev Q) = (Q : MvPowerSeries σ κ)) (N : ℕ) (a : A)
    (ha : ψ a ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ κ))) : a ∈ varIdeal ev ^ N := by
  classical
  obtain ⟨Q, hQ⟩ := exists_approx_mod_varIdeal_pow hres N a
  have h1 : ψ (a - ev Q) ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ κ)) :=
    map_varIdeal_pow_le_degreeGeIdeal hcomp N (Ideal.mem_map_of_mem _ hQ)
  have h2 : (Q : MvPowerSeries σ κ) ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ κ)) := by
    have : (Q : MvPowerSeries σ κ) = ψ a - ψ (a - ev Q) := by rw [map_sub, hcomp]; ring
    rw [this]; exact Ideal.sub_mem _ ha h1
  have h3 : ev Q ∈ varIdeal ev ^ N := by
    conv => arg 2; rw [Q.as_sum]
    rw [map_sum]
    refine Ideal.sum_mem _ fun m _ => ?_
    by_cases hm : m.degree < N
    · have : MvPolynomial.coeff m Q = 0 := by rw [← MvPolynomial.coeff_coe]; exact h2 m hm
      rw [this, map_zero, map_zero]; exact zero_mem _
    · exact Ideal.pow_le_pow_right (not_lt.1 hm) (ev_monomial_mem_varIdeal_pow ev m _)
  have : a = (a - ev Q) + ev Q := by ring
  rw [this]; exact Ideal.add_mem _ hQ h3

theorem mem_of_map_mem_map_ideal [IsNoetherianRing A] [IsLocalRing A]
    (hres : ∀ a : A, ∃ c : κ, a - ev (MvPolynomial.C c) ∈ varIdeal ev)
    (hcomp : ∀ Q, ψ (ev Q) = (Q : MvPowerSeries σ κ)) (hJ : varIdeal ev ≠ ⊤) (I : Ideal A) (a : A)
    (ha : ψ a ∈ Ideal.map ψ I) : a ∈ I := by
  have key : ∀ f ∈ Ideal.map ψ I, ∀ N : ℕ, ∃ b ∈ I,
      f - ψ b ∈ (degreeGeIdeal N : Ideal (MvPowerSeries σ κ)) := by
    intro f hf N
    refine Submodule.span_induction (p := fun f _ => ∃ b ∈ I, f - ψ b ∈
      (degreeGeIdeal N : Ideal (MvPowerSeries σ κ))) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨b, hb, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y _ _ ⟨b, hb, hxb⟩ ⟨c, hc, hyc⟩
      refine ⟨b + c, Ideal.add_mem _ hb hc, ?_⟩
      have : x + y - ψ (b + c) = (x - ψ b) + (y - ψ c) := by rw [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hxb hyc
    · rintro g x _ ⟨b, hb, hxb⟩
      obtain ⟨Q, hQ⟩ := exists_sub_mvPolynomial_mem_degreeGeIdeal N g
      refine ⟨ev Q * b, Ideal.mul_mem_left _ _ hb, ?_⟩
      have : g • x - ψ (ev Q * b) = g * (x - ψ b) + (g - (Q : MvPowerSeries σ κ)) * ψ b := by
        rw [smul_eq_mul, map_mul, hcomp]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxb) (Ideal.mul_mem_right _ _ hQ)
  refine mem_of_forall_mem_sup_pow (varIdeal ev) I hJ fun N => ?_
  obtain ⟨b, hb, hab⟩ := key _ ha N
  have : a - b ∈ varIdeal ev ^ N := mem_varIdeal_pow_of_map_mem_degreeGeIdeal hres hcomp N (a - b) (by rw [map_sub]; exact hab)
  have e : a = b + (a - b) := by ring
  rw [e]; exact Submodule.add_mem_sup hb this

end Core

theorem isNoetherianRing_of_locally_pure {H P : Type u} [CommRing H] [CommRing P] [IsNoetherianRing P] (ψ : H →+* P)
    (hloc : ∀ s : Finset H, ∃ (A : Type u) (_ : CommRing A) (ι : A →+* H),
      (↑s : Set H) ⊆ Set.range ι ∧
      ∀ (I : Ideal A) (a : A), ψ (ι a) ∈ Ideal.map (ψ.comp ι) I → a ∈ I) :
    IsNoetherianRing H := by
  classical
  have hpure : ∀ (I : Ideal H) (x : H), ψ x ∈ Ideal.map ψ I → x ∈ I := by
    intro I x hx
    obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
    have hT' : ∀ t ∈ T, ∃ i ∈ I, ψ i = t := fun t ht => by
      obtain ⟨i, hi, e⟩ := hT ht; exact ⟨i, hi, e⟩
    choose g hgI hg using hT'
    let s : Finset H := insert x (T.attach.image fun t => g t.1 t.2)
    obtain ⟨A, _, ι, hsA, hA⟩ := hloc s
    obtain ⟨x', hx'⟩ := hsA (Finset.mem_insert_self _ _)
    have hgA : ∀ t (ht : t ∈ T), g t ht ∈ Set.range ι := fun t ht =>
      hsA (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
    choose g' hg' using hgA
    let IA : Ideal A := Ideal.span {a | ∃ t ht, a = g' t ht}
    have hmem : x' ∈ IA := by
      apply hA
      rw [hx']
      refine Submodule.span_le.2 ?_ hxT
      intro t ht
      have : t = (ψ.comp ι) (g' t ht) := by simp [hg', hg]
      rw [SetLike.mem_coe, this]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, ht, rfl⟩)
    have hle : Ideal.map ι IA ≤ I := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ⟨t, ht, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hg']; exact hgI t ht
    rw [← hx']
    exact hle (Ideal.mem_map_of_mem ι hmem)
  rw [isNoetherianRing_iff, isNoetherian_iff']
  have hsm : StrictMono (fun I : Ideal H => Ideal.map ψ I) := by
    refine Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h) ?_
    intro I J e
    have e' : Ideal.map ψ I = Ideal.map ψ J := e
    ext x
    exact ⟨fun hx => hpure J x (by rw [← e']; exact Ideal.mem_map_of_mem ψ hx),
      fun hx => hpure I x (by rw [e']; exact Ideal.mem_map_of_mem ψ hx)⟩
  have : WellFoundedGT (Ideal P) := isNoetherian_iff'.1 (isNoetherianRing_iff.1 inferInstance)
  exact hsm.wellFoundedGT

end Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal
