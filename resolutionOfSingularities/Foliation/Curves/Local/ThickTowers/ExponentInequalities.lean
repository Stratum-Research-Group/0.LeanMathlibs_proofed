import Foliation.Curves.Local.ThickTowers.DensityAndGapBounds

namespace Foliation.Curves.Local.ThickTowers

open Finset

theorem centreExponent_sub_base_pos (bp eta0 rho0p N'p : ℝ) (hN' : Max.max (bp - eta0) rho0p < N'p) :
    0 < N'p - rho0p := by
  have := lt_of_le_of_lt (le_max_right _ _) hN'
  linarith

theorem exponent_sub_base_pos (rho0 rho : ℝ) (h0 : rho0 ≤ rho) (hne : rho - rho0 ≠ 0) : 0 < rho - rho0 :=
  lt_of_le_of_ne (by linarith) (Ne.symm hne)

theorem half_pos_of_lt_div_ten (mu eta0 : ℝ) (heta0 : 0 ≤ eta0) (heta : eta0 < mu / 10) : (0 : ℝ) < mu / 2 := by
  linarith

theorem lt_half_of_lt_of_le_half (gw mupp mu : ℝ) (hgw : gw < mupp) (hmupp : mupp ≤ mu / 2) : gw < mu / 2 :=
  lt_of_lt_of_le hgw hmupp

theorem remainderExponent_sub_pos (b rho Np phi' mu eta0 gw : ℝ) (hNp : b + phi' + mu - 2 * eta0 < Np)
    (hrho : rho < b) (heta0 : 0 ≤ eta0) (heta : eta0 < mu / 10) (hgw : gw < mu / 2) :
    0 < Np - rho - (phi' + gw) := by
  have := (lt_sub_of_eta_lt_mu_div_ten b rho Np phi' mu eta0 hNp hrho heta0 heta).2
  linarith

theorem crossRemainderExponent_sub_pos (bp bs rhop rho0p rho0s N'p Ns sigma phi' mu eta0 gw : ℝ)
    (hN' : Max.max (bp - eta0) rho0p < N'p) (hNs : bs + phi' + mu - 2 * eta0 < Ns)
    (hsig : sigma ≤ eta0) (hrho : rhop < bp) (hrho0s : rho0s < bs) (heta0 : 0 ≤ eta0)
    (heta : eta0 < mu / 10) (hgw : gw < mu / 2) :
    0 < -rhop + N'p - rho0s - sigma + Ns - (phi' + gw) := by
  have := (lt_exponent_sum_of_eta_lt_mu_div_ten bp bs rhop rho0p rho0s N'p Ns sigma phi' mu eta0 hN' hNs hsig hrho hrho0s
    heta0 heta).2.2
  linarith

theorem constantPartVal_sub_pos (nuG phi' : ℝ) (h : phi' < nuG) : 0 < nuG - (phi' + 0) := by linarith

theorem constantPartVal_sub_pos_of_le (nuG phi' mupp gw : ℝ) (h : mupp ≤ nuG - phi') (hgw : gw < mupp) :
    0 < nuG - (phi' + gw) := by linarith

theorem lt_addValuation_sub_add_sub {R : Type*} [Ring R] (v : AddValuation R (WithTop ℝ)) (Du C ku E : R) (c : ℝ)
    (h1 : ((c : ℝ) : WithTop ℝ) < v Du) (h2 : ((c : ℝ) : WithTop ℝ) < v C)
    (h3 : ((c : ℝ) : WithTop ℝ) < v ku) (h4 : ((c : ℝ) : WithTop ℝ) < v E) :
    ((c : ℝ) : WithTop ℝ) < v (Du - C + ku - E) := by
  have a1 : ((c : ℝ) : WithTop ℝ) < v (Du - C) :=
    lt_of_lt_of_le (lt_min h1 h2) (AddValuation.map_sub v _ _)
  have a2 : ((c : ℝ) : WithTop ℝ) < v (Du - C + ku) :=
    lt_of_lt_of_le (lt_min a1 h3) (AddValuation.map_add v _ _)
  exact lt_of_lt_of_le (lt_min a2 h4) (AddValuation.map_sub v _ _)

theorem exponent_step_of_gap_decreasing (bt bt1 rhot rhot1 phi' : ℝ) (hb : bt1 = bt + phi')
    (hdec : bt1 - rhot1 < bt - rhot) :
    rhot1 - rhot = phi' + (bt - rhot) - (bt1 - rhot1) ∧ phi' < rhot1 - rhot := by
  constructor <;> linarith

theorem exponent_step_sub_pos (bt bt1 rhot rhot1 phi' mupp gw : ℝ) (hb : bt1 = bt + phi')
    (hmupp : mupp ≤ (bt - rhot) - (bt1 - rhot1)) (hgw : gw < mupp) :
    0 < rhot1 - rhot - (phi' + gw) ∧ phi' + mupp ≤ rhot1 - rhot := by
  constructor <;> linarith

theorem neg_sub_tieExponent_pos (phi' bw rhow : ℝ) (hphi : phi' = -bw) (hrho : rhow < bw) : 0 < -phi' - rhow := by
  linarith

noncomputable def halfMinOver (mu : ℝ) (S : Finset ℝ) : ℝ := S.fold Min.min (mu / 2) id

theorem halfMinOver_spec (mu : ℝ) (S : Finset ℝ) (hmu : 0 < mu) (hS : ∀ x ∈ S, 0 < x) :
    0 < halfMinOver mu S ∧ halfMinOver mu S ≤ mu / 2 ∧ ∀ x ∈ S, halfMinOver mu S ≤ x := by
  have h := (Finset.le_fold_min (s := S) (f := id) (b := mu / 2) (c := halfMinOver mu S)).1 le_rfl
  refine ⟨(Finset.lt_fold_min _).2 ⟨by linarith, fun x hx => hS x hx⟩, h.1, fun x hx => h.2 x hx⟩

theorem errorExponents_ge_add_halfMinOver (bp bs rhop rho0p rho0s N'p Np Ns phi' mu mupp eta0 : ℝ)
    (hNp : bp + phi' + mu - 2 * eta0 < Np) (hN' : Max.max (bp - eta0) rho0p < N'p)
    (hNs : bs + phi' + mu - 2 * eta0 < Ns) (hrho : rhop < bp) (hrho0s : rho0s < bs)
    (heta0 : 0 ≤ eta0) (heta : eta0 < mu / 10) (hmupp : mupp ≤ mu / 2) :
    phi' + mupp ≤ Np - rhop ∧
      ∀ sigma, 0 ≤ sigma → sigma ≤ eta0 → phi' + mupp ≤ -rhop + (N'p - rho0s - sigma) + Ns := by
  refine ⟨?_, fun sigma _ hsig => ?_⟩
  · have := (lt_sub_of_eta_lt_mu_div_ten bp rhop Np phi' mu eta0 hNp hrho heta0 heta).2
    linarith
  · have := (lt_exponent_sum_of_eta_lt_mu_div_ten bp bs rhop rho0p rho0s N'p Ns sigma phi' mu eta0 hN' hNs hsig hrho
      hrho0s heta0 heta).2.2
    linarith

theorem errorExponent_add_tieExponent_pos (Npp rho phi' gap mupp : ℝ) (hN : phi' + mupp ≤ Npp) (hrho : -rho = phi' + gap)
    (hgap : gap < mupp) : mupp - gap ≤ Npp + rho ∧ 0 < Npp + rho := by
  constructor <;> linarith

theorem val_sub_tieExponent_eq_add_gap (nug phi phi' rho gap e0 gamma : ℝ) (hg : nug + phi' = phi)
    (hrho : -rho = phi' + gap) (hgamma : gamma = nug - rho) (hgap0 : 0 < gap) (hgap : gap < e0) :
    gamma = phi + gap ∧ phi < gamma ∧ gamma < phi + e0 := by
  refine ⟨by linarith, by linarith, by linarith⟩

theorem sub_mem_and_add_mem_of_mem (Γ : Submodule ℚ ℝ) (nug rho phi' : ℝ) (h1 : nug ∈ Γ) (h2 : rho ∈ Γ)
    (h3 : phi' ∈ Γ) : nug - rho ∈ Γ ∧ nug + phi' ∈ Γ :=
  ⟨Γ.sub_mem h1 h2, Γ.add_mem h1 h3⟩

theorem lowPartExponent_sub_shift_bounds (phi tau N sigma eta0 gamma gw : ℝ) (hN : phi + 3 * tau / 4 < N)
    (hsig : sigma ≤ eta0) (heta0 : 0 ≤ eta0) (heta : eta0 < tau / 40) (hgamma : gamma = phi + gw)
    (hgw : gw < tau / 4) :
    phi + 3 * tau / 4 - tau / 40 < N - sigma ∧ phi + 3 * tau / 4 - tau / 40 > phi + tau / 2 ∧
      phi + tau / 2 > gamma ∧ 0 < N - sigma - gamma := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem quarter_pos_of_lt_div_forty (tau eta0 : ℝ) (heta0 : 0 ≤ eta0) (heta : eta0 < tau / 40) : (0 : ℝ) < tau / 4 := by
  linarith

theorem exists_exponent_gap_lt (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (b rho0 c : ℝ) (hb : rho0 < b) (hc : 0 < c) :
    ∃ rho ∈ Γ, rho0 ≤ rho ∧ 0 < b - rho ∧ b - rho < c := by
  have hm : 0 < Min.min c (b - rho0) := lt_min hc (by linarith)
  obtain ⟨r, hr, h1, h2⟩ := exists_mem_between_of_ne_bot Γ hΓ (a := b - Min.min c (b - rho0)) (b := b)
    (by linarith)
  have := min_le_left c (b - rho0)
  have := min_le_right c (b - rho0)
  exact ⟨r, hr, by linarith, by linarith, by linarith⟩

theorem exists_exponent_gap_lt_min (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (b rho0 mupp e0 tau c : ℝ) (hb : rho0 < b)
    (hmupp : 0 < mupp) (he0 : 0 < e0) (htau : 0 < tau) (hc : 0 < c) :
    ∃ rho ∈ Γ, rho0 ≤ rho ∧ 0 < b - rho ∧ b - rho < Min.min (Min.min mupp e0) (tau / 4) ∧ b - rho < c := by
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_exponent_gap_lt Γ hΓ b rho0 (Min.min (Min.min (Min.min mupp e0) (tau / 4)) c) hb
    (lt_min (lt_min (lt_min hmupp he0) (by linarith)) hc)
  exact ⟨r, hr, h1, h2, lt_of_lt_of_le h3 (min_le_left _ _), lt_of_lt_of_le h3 (min_le_right _ _)⟩

theorem exists_equalGap_exponents (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (q : ℕ) (beta phi' : ℝ) (hphi : phi' ∈ Γ)
    (rho0 : ℕ → ℝ) (hgap0 : ∀ t < q, rho0 t < beta + t * phi') (e : ℝ) (he : 0 < e) :
    ∃ rhoj ∈ Γ, (∀ t < q, beta - rhoj ≤ (beta + t * phi') - rho0 t) ∧ 0 < beta - rhoj ∧
      beta - rhoj < e ∧
      ∀ t < q, rhoj + t * phi' ∈ Γ ∧ rho0 t ≤ rhoj + t * phi' ∧
        (beta + t * phi') - (rhoj + t * phi') = beta - rhoj := by
  set m := (Finset.range q).fold Min.min e (fun t => beta + t * phi' - rho0 t) with hm
  have hmpos : 0 < m := (Finset.lt_fold_min _).2 ⟨he, fun t ht => by
    have := hgap0 t (Finset.mem_range.1 ht); linarith⟩
  have hmle := (Finset.le_fold_min (s := Finset.range q) (f := fun t => beta + t * phi' - rho0 t)
    (b := e) (c := m)).1 le_rfl
  obtain ⟨r, hr, h1, h2⟩ := exists_mem_between_of_ne_bot Γ hΓ (a := beta - m) (b := beta) (by linarith)
  have hmul : ∀ t : ℕ, (t : ℝ) * phi' ∈ Γ := fun t => by
    have h := Γ.smul_mem (t : ℚ) hphi
    rwa [Rat.smul_def, Rat.cast_natCast] at h
  refine ⟨r, hr, fun t ht => ?_, by linarith, by linarith [hmle.1], fun t ht => ⟨Γ.add_mem hr (hmul t),
    ?_, by ring⟩⟩
  · have := hmle.2 t (Finset.mem_range.2 ht); linarith
  · have := hmle.2 t (Finset.mem_range.2 ht); linarith

theorem exists_decreasingGap_exponents_nat (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (b rho0 : ℕ → ℝ) (h : ∀ t, rho0 t < b t)
    (e : ℝ) (he : 0 < e) :
    ∃ rho : ℕ → ℝ, ∀ t, rho t ∈ Γ ∧ rho0 t ≤ rho t ∧ 0 < b t - rho t ∧ b t - rho t < e ∧
      b (t + 1) - rho (t + 1) < b t - rho t := by
  have pick : ∀ (t : ℕ) (c : ℝ), ∃ r : ℝ, 0 < c →
      (r ∈ Γ ∧ b t - Min.min c (b t - rho0 t) < r ∧ r < b t) := by
    intro t c
    by_cases hc : 0 < c
    · have hm : 0 < Min.min c (b t - rho0 t) := lt_min hc (by linarith [h t])
      obtain ⟨r, hr, h1, h2⟩ := exists_mem_between_of_ne_bot Γ hΓ (a := b t - Min.min c (b t - rho0 t))
        (b := b t) (by linarith)
      exact ⟨r, fun _ => ⟨hr, h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hc⟩
  choose f hf using pick
  let bound : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) e (fun t c => b t - f t c) n
  have hb0 : bound 0 = e := rfl
  have hbs : ∀ t, bound (t + 1) = b t - f t (bound t) := fun t => rfl
  have hpos : ∀ t, 0 < bound t := by
    intro t
    induction t with
    | zero => rw [hb0]; exact he
    | succ t ih => rw [hbs]; linarith [(hf t (bound t) ih).2.2]
  have hstep : ∀ t, bound (t + 1) < Min.min (bound t) (b t - rho0 t) := by
    intro t
    rw [hbs]; linarith [(hf t (bound t) (hpos t)).2.1]
  have hle : ∀ t, bound t ≤ e := by
    intro t
    induction t with
    | zero => rw [hb0]
    | succ t ih => linarith [hstep t, min_le_left (bound t) (b t - rho0 t)]
  refine ⟨fun t => f t (bound t), fun t => ?_⟩
  have g1 : b t - f t (bound t) = bound (t + 1) := (hbs t).symm
  have g2 : b (t + 1) - f (t + 1) (bound (t + 1)) = bound (t + 1 + 1) := (hbs (t + 1)).symm
  have s1 := hstep t
  have s2 := hstep (t + 1)
  have m1 := min_le_left (bound t) (b t - rho0 t)
  have m2 := min_le_right (bound t) (b t - rho0 t)
  have m3 := min_le_left (bound (t + 1)) (b (t + 1) - rho0 (t + 1))
  refine ⟨(hf t (bound t) (hpos t)).1, ?_, ?_, ?_, ?_⟩
  · show rho0 t ≤ f t (bound t)
    linarith
  · show 0 < b t - f t (bound t)
    linarith [hpos (t + 1), g1]
  · show b t - f t (bound t) < e
    rw [g1]; linarith [hle t]
  · show b (t + 1) - f (t + 1) (bound (t + 1)) < b t - f t (bound t)
    rw [g1, g2]; linarith

theorem exists_decreasingGap_exponents (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (q : ℕ) (b rho0 : ℕ → ℝ)
    (h : ∀ t < q, rho0 t < b t) (e : ℝ) (he : 0 < e) :
    ∃ rho : ℕ → ℝ, (∀ t < q, rho t ∈ Γ ∧ rho0 t ≤ rho t ∧ 0 < b t - rho t ∧ b t - rho t < e ∧
      b t - rho t ≤ b t - rho0 t) ∧ ∀ t, t + 1 < q → b (t + 1) - rho (t + 1) < b t - rho t := by
  obtain ⟨rho, hrho⟩ := exists_decreasingGap_exponents_nat Γ hΓ b (fun t => if t < q then rho0 t else b t - 1)
    (fun t => by split_ifs with ht; exact h t ht; linarith) e he
  refine ⟨rho, fun t ht => ?_, fun t _ => (hrho t).2.2.2.2⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hrho t
  simp only [ht, if_true] at h2
  exact ⟨h1, h2, h3, h4, by linarith⟩

theorem exists_mem_Ioc_of_lt_sub (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (phiD s : ℝ) (hs : s < phiD) :
    0 < phiD - s ∧ ∀ eta : ℝ, eta < phiD - s → ∃ N ∈ Γ, s + eta < N ∧ N ≤ phiD :=
  ⟨by linarith, fun eta heta => exists_mem_Ioc_of_ne_bot Γ hΓ (by linarith)⟩

theorem sub_sub_pos_mem (Γ : Submodule ℚ ℝ) (N s sigma eta : ℝ) (hN : s + eta < N) (hsig : sigma ≤ eta)
    (hNΓ : N ∈ Γ) (hsΓ : s ∈ Γ) (hsigΓ : sigma ∈ Γ) : 0 < N - sigma - s ∧ N - sigma - s ∈ Γ :=
  ⟨by linarith, Γ.sub_mem (Γ.sub_mem hNΓ hsigΓ) hsΓ⟩

theorem sum_sub_mem (Γ : Submodule ℚ ℝ) {ι : Type*} (t : Finset ι) (rho rho0 : ι → ℝ)
    (h : ∀ p ∈ t, rho p ∈ Γ ∧ rho0 p ∈ Γ) : ∑ p ∈ t, (rho p - rho0 p) ∈ Γ :=
  Γ.sum_mem fun p hp => Γ.sub_mem (h p hp).1 (h p hp).2

example : (⊤ : Submodule ℚ ℝ) ≠ ⊥ := top_ne_bot

example : ∃ bp bs rhop rho0p rho0s N'p Ns sigma phi' mu eta0 gw : ℝ,
    Max.max (bp - eta0) rho0p < N'p ∧ bs + phi' + mu - 2 * eta0 < Ns ∧ sigma ≤ eta0 ∧ rhop < bp ∧
    rho0s < bs ∧ 0 ≤ eta0 ∧ eta0 < mu / 10 ∧ gw < mu / 2 ∧ 0 < gw :=
  ⟨1, 1, 99/100, 98/100, 98/100, 1, 3/2, 1/40, -1/2, 1, 1/20, 1/4, by norm_num⟩

end Foliation.Curves.Local.ThickTowers
