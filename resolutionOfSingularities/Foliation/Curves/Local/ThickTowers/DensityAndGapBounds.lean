import Mathlib

namespace Foliation.Curves.Local.ThickTowers

open Finset

theorem exists_mem_between_of_ne_bot (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Γ, a < x ∧ x < b := by
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΓ
  have hpos : ∃ g ∈ Γ, 0 < g := by
    rcases lt_or_gt_of_ne hg0 with h | h
    · exact ⟨-g, Γ.neg_mem hg, by linarith⟩
    · exact ⟨g, hg, h⟩
  obtain ⟨g, hg, hgpos⟩ := hpos
  have hdiv : a / g < b / g := by gcongr
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
  refine ⟨(q : ℝ) * g, ?_, ?_, ?_⟩
  · have h := Γ.smul_mem q hg
    rwa [Rat.smul_def] at h
  · rwa [div_lt_iff₀ hgpos] at hq1
  · rwa [lt_div_iff₀ hgpos] at hq2

theorem exists_mem_Ioc_of_ne_bot (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Γ, a < x ∧ x ≤ b := by
  obtain ⟨x, hx, h1, h2⟩ := exists_mem_between_of_ne_bot Γ hΓ hab
  exact ⟨x, hx, h1, h2.le⟩

theorem mem_of_natCast_mul_mem (Γ : Submodule ℚ ℝ) {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : (n : ℝ) * x ∈ Γ) : x ∈ Γ := by
  have h := Γ.smul_mem ((n : ℚ)⁻¹) hx
  rw [Rat.smul_def] at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : ((((n : ℚ)⁻¹ : ℚ)) : ℝ) * ((n : ℝ) * x) = x := by
    push_cast
    field_simp
  rwa [this] at h

noncomputable def minMu {J : ℕ} (muj : Fin J → ℝ) (mu0 tau : ℝ) : ℝ :=
  Finset.univ.fold Min.min (Min.min (mu0 / 2) (tau / 4)) muj

noncomputable def minEps {J : ℕ} (epsj : Fin J → ℝ) (mu0 : ℝ) : ℝ :=
  Finset.univ.fold Min.min (mu0 / 2) epsj

theorem minMu_minEps_bounds {J : ℕ} (muj epsj : Fin J → ℝ) (tau mu0 : ℝ) (htau : 0 < tau)
    (hmu0 : mu0 = tau / 2)
    (hmuj : ∀ j, 0 < muj j) (hepsj : ∀ j, 0 < epsj j) :
    0 < minMu muj mu0 tau ∧ 0 < minEps epsj mu0 ∧ minMu muj mu0 tau ≤ tau / 4 ∧
      minMu muj mu0 tau ≤ mu0 / 2 ∧ minEps epsj mu0 ≤ mu0 / 2 ∧
      (∀ l, minMu muj mu0 tau ≤ Min.min (muj l) (mu0 / 2)) ∧
      (∀ l, minEps epsj mu0 ≤ Min.min (epsj l) (mu0 / 2)) := by
  have hm := (Finset.le_fold_min (s := Finset.univ) (f := muj) (b := Min.min (mu0 / 2) (tau / 4))
      (c := minMu muj mu0 tau)).1 le_rfl
  have he := (Finset.le_fold_min (s := Finset.univ) (f := epsj) (b := mu0 / 2)
      (c := minEps epsj mu0)).1 le_rfl
  have hpos_mu : 0 < minMu muj mu0 tau :=
    (Finset.lt_fold_min _).2 ⟨lt_min (by rw [hmu0]; linarith) (by linarith), fun j _ => hmuj j⟩
  have hpos_eps : 0 < minEps epsj mu0 :=
    (Finset.lt_fold_min _).2 ⟨by rw [hmu0]; linarith, fun j _ => hepsj j⟩
  refine ⟨hpos_mu, hpos_eps, le_trans hm.1 (min_le_right _ _), le_trans hm.1 (min_le_left _ _),
    he.1, fun l => _root_.le_min (hm.2 l (Finset.mem_univ l)) (le_trans hm.1 (min_le_left _ _)),
    fun l => _root_.le_min (he.2 l (Finset.mem_univ l)) he.1⟩

theorem eta_bounds_of_lt_min_eps_mu_div_ten (tau mu eps eta0 : ℝ) (hmu_tau : mu ≤ tau / 4) (heta0 : 0 ≤ eta0)
    (heta : eta0 < Min.min eps (mu / 10)) :
    eta0 < tau / 40 ∧ eta0 < tau / 4 ∧ eta0 < eps ∧ 4 * eta0 < mu / 2 ∧ 0 < mu ∧
      ∀ b rho0 : ℝ, b - eta0 ≤ rho0 → b - eps < rho0 := by
  have h1 := lt_of_lt_of_le heta (min_le_left _ _)
  have h2 := lt_of_lt_of_le heta (min_le_right _ _)
  refine ⟨by linarith, by linarith, h1, by linarith, by linarith, fun b rho0 h => by linarith⟩

theorem min_eps_mu_div_ten_pos (eps mu : ℝ) (heps : 0 < eps) (hmu : 0 < mu) : 0 < Min.min eps (mu / 10) :=
  lt_min heps (by linarith)

theorem valuationBound_mono_const {α : Type*} (P : α → Prop) (v0 w : α → WithTop ℝ) (b phi' eps eps' mu mu' : ℝ)
    (hH : ∀ ω, P ω → ((b - eps' : ℝ) : WithTop ℝ) < v0 ω →
      (((b + phi' + mu') : ℝ) : WithTop ℝ) ≤ w ω)
    (heps : eps ≤ eps') (hmu : mu ≤ mu') :
    ∀ ω, P ω → ((b - eps : ℝ) : WithTop ℝ) < v0 ω →
      (((b + phi' + mu) : ℝ) : WithTop ℝ) ≤ w ω := by
  intro ω hP hv
  have h1 : ((b - eps' : ℝ) : WithTop ℝ) ≤ ((b - eps : ℝ) : WithTop ℝ) := by
    exact_mod_cast (by linarith : b - eps' ≤ b - eps)
  have h2 : (((b + phi' + mu) : ℝ) : WithTop ℝ) ≤ (((b + phi' + mu') : ℝ) : WithTop ℝ) := by
    exact_mod_cast (by linarith : b + phi' + mu ≤ b + phi' + mu')
  exact le_trans h2 (hH ω hP (lt_of_le_of_lt h1 hv))

theorem gap_le_sum_gaps {ι : Type*} (s : Finset ι) (b rho0 : ι → ℝ)
    (hgap : ∀ p ∈ s, 0 < b p - rho0 p) (eta0 : ℝ) (heta : eta0 = ∑ p ∈ s, (b p - rho0 p)) :
    ∀ p ∈ s, b p - eta0 ≤ rho0 p ∧ 0 < eta0 := by
  intro p hp
  have h := Finset.single_le_sum (f := fun p => b p - rho0 p) (fun q hq => (hgap q hq).le) hp
  refine ⟨by rw [heta]; linarith, by rw [heta]; linarith [hgap p hp]⟩

theorem exists_mem_Ioc_of_eta_pos (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (b phi' mu eta0 : ℝ) (heta0 : 0 < eta0) :
    ∃ Np ∈ Γ, b + phi' + mu - 2 * eta0 < Np ∧ Np ≤ b + phi' + mu - eta0 :=
  exists_mem_Ioc_of_ne_bot Γ hΓ (by linarith)

theorem exists_mem_Ioc_phi_add_tau (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (phi tau : ℝ) (htau : 0 < tau) :
    ∃ N ∈ Γ, phi + 3 * tau / 4 < N ∧ N ≤ phi + tau :=
  exists_mem_Ioc_of_ne_bot Γ hΓ (by linarith)

theorem lt_addValuation_sub_mul {R : Type*} [Ring R] (v : AddValuation R (WithTop ℝ)) (y0 xr u : R)
    (b eta0 rho0 rho : ℝ) (hy0 : ((rho0 : ℝ) : WithTop ℝ) < v y0)
    (hxr : v xr = ((rho : ℝ) : WithTop ℝ))
    (hu : 0 < v u) (hrho : rho0 ≤ rho) (hb : b - eta0 ≤ rho0) :
    (((b - eta0 : ℝ)) : WithTop ℝ) < v (y0 - xr * u) ∧
      ((rho0 : ℝ) : WithTop ℝ) < v (y0 - xr * u) := by
  have h2 : ((rho0 : ℝ) : WithTop ℝ) < v (xr * u) := by
    rw [AddValuation.map_mul, hxr]
    rcases eq_or_ne (v u) ⊤ with hvu | hvu
    · rw [hvu, WithTop.add_top]; exact WithTop.coe_lt_top _
    · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hvu
      rw [← hc] at hu ⊢
      have hc0 : 0 < c := by exact_mod_cast hu
      rw [← WithTop.coe_add]
      exact_mod_cast (by linarith : rho0 < rho + c)
  have h3 : ((rho0 : ℝ) : WithTop ℝ) < v (y0 - xr * u) :=
    lt_of_lt_of_le (lt_min hy0 h2) (AddValuation.map_sub v y0 (xr * u))
  refine ⟨lt_of_le_of_lt ?_ h3, h3⟩
  exact_mod_cast hb

theorem exists_mem_Ioc_max_sub_eta (Γ : Submodule ℚ ℝ) (hΓ : Γ ≠ ⊥) (b eta0 rho0 nuap : ℝ)
    (h1 : b - eta0 < nuap) (h2 : rho0 < nuap) :
    ∃ N'p ∈ Γ, Max.max (b - eta0) rho0 < N'p ∧ N'p ≤ nuap :=
  exists_mem_Ioc_of_ne_bot Γ hΓ (max_lt h1 h2)

theorem sum_sub_nonneg_le_sum_gaps {ι : Type*} (s t : Finset ι) (hts : t ⊆ s) (b rho0 rho : ι → ℝ)
    (h0 : ∀ p ∈ s, rho0 p ≤ rho p) (h1 : ∀ p ∈ s, rho p < b p) (eta0 : ℝ)
    (heta : eta0 = ∑ p ∈ s, (b p - rho0 p)) :
    0 ≤ ∑ p ∈ t, (rho p - rho0 p) ∧ ∑ p ∈ t, (rho p - rho0 p) ≤ eta0 := by
  constructor
  · exact Finset.sum_nonneg fun p hp => by linarith [h0 p (hts hp)]
  · calc ∑ p ∈ t, (rho p - rho0 p) ≤ ∑ p ∈ t, (b p - rho0 p) :=
          Finset.sum_le_sum fun p hp => by linarith [h1 p (hts hp)]
      _ ≤ ∑ p ∈ s, (b p - rho0 p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hts fun p hp _ => by
            linarith [h0 p hp, h1 p hp]
      _ = eta0 := heta.symm

theorem lt_sub_of_eta_lt_mu_div_ten (b rho Np phi' mu eta0 : ℝ)
    (hNp : b + phi' + mu - 2 * eta0 < Np) (hrho : rho < b) (heta0 : 0 ≤ eta0)
    (heta : eta0 < mu / 10) :
    phi' + mu - 2 * eta0 < Np - rho ∧ phi' + mu / 2 < Np - rho := by
  constructor <;> linarith

theorem lt_exponent_sum_of_eta_lt_mu_div_ten (bp bs rhop rho0p rho0s N'p Ns sigma phi' mu eta0 : ℝ)
    (hN' : Max.max (bp - eta0) rho0p < N'p) (hNs : bs + phi' + mu - 2 * eta0 < Ns)
    (hsig : sigma ≤ eta0) (hrho : rhop < bp) (hrho0s : rho0s < bs) (heta0 : 0 ≤ eta0)
    (heta : eta0 < mu / 10) :
    (bp - rhop) + (bs - rho0s) + phi' + mu - 4 * eta0 < -rhop + (N'p - rho0s - sigma) + Ns ∧
      phi' + mu - 4 * eta0 < (bp - rhop) + (bs - rho0s) + phi' + mu - 4 * eta0 ∧
      phi' + mu / 2 < -rhop + (N'p - rho0s - sigma) + Ns := by
  have h1 : bp - eta0 < N'p := lt_of_le_of_lt (le_max_left _ _) hN'
  refine ⟨by linarith, by linarith, by linarith⟩

end Foliation.Curves.Local.ThickTowers
