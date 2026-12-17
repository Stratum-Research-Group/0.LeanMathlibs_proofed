import Mathlib
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

open Finset Finsupp

noncomputable def mapAtZero (κ : Type u) [Field κ] : PowerSeries κ →ₐ[κ] MvPowerSeries (Fin 2) κ :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X (0 : Fin 2))

noncomputable def mapAtOne (κ : Type u) [Field κ] : PowerSeries κ →ₐ[κ] MvPowerSeries (Fin 2) κ :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2))

noncomputable def mapAtPrime (κ : Type u) [Field κ] : PowerSeries κ →ₐ[κ] MvPowerSeries (Fin 2) κ :=
  PowerSeries.substAlgHom
    ((PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2)))

lemma coeff_map_at_zero {κ : Type u} [Field κ] (f : PowerSeries κ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mapAtZero κ f) = if e 1 = 0 then PowerSeries.coeff (e 0) f else 0 := by
  rw [mapAtZero, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]
  have key : e = Finsupp.single 0 (e 0) ↔ e 1 = 0 := by
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      ext i
      fin_cases i <;> simp [h]
  by_cases h : e 1 = 0
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

lemma coeff_map_at_one {κ : Type u} [Field κ] (f : PowerSeries κ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mapAtOne κ f) = if e 0 = 0 then PowerSeries.coeff (e 1) f else 0 := by
  rw [mapAtOne, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]
  have key : e = Finsupp.single 1 (e 1) ↔ e 0 = 0 := by
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      ext i
      fin_cases i <;> simp [h]
  by_cases h : e 0 = 0
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

lemma coeff_map_at_char {κ : Type u} [Field κ] (f : PowerSeries κ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mapAtPrime κ f) = ((e 0 + e 1).choose (e 0) : κ) * PowerSeries.coeff (e 0 + e 1) f := by
  rw [mapAtPrime, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_X_zero_add_X_one]

lemma coeff_map_at_zero_mul_map_at_one {κ : Type u} [Field κ] (f g : PowerSeries κ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mapAtZero κ f * mapAtOne κ g) =
      PowerSeries.coeff (e 0) f * PowerSeries.coeff (e 1) g := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (single 0 (e 0), single 1 (e 1)) ?_ ?_]
  · simp [coeff_map_at_zero, coeff_map_at_one]
  · intro b hb hb'
    by_contra hne
    rcases ne_zero_and_ne_zero_of_mul hne with ⟨h0, h1⟩
    rw [coeff_map_at_zero] at h0
    rw [coeff_map_at_one] at h1
    have h0' : b.1 1 = 0 := by
      by_contra hc
      exact h0 (if_neg hc)
    have h1' : b.2 0 = 0 := by
      by_contra hc
      exact h1 (if_neg hc)
    apply hb'
    have hs := mem_antidiagonal.mp hb
    have e0 : e 0 = b.1 0 := by rw [← hs]; simp [h1']
    have e1 : e 1 = b.2 1 := by rw [← hs]; simp [h0']
    ext i <;> fin_cases i <;> simp [e0, e1, h0', h1']
  · intro he
    have he' : single 0 (e 0) + single 1 (e 1) = e := by
      ext i
      fin_cases i <;> simp
    exact absurd (mem_antidiagonal.mpr he') he

lemma map_iterate {κ : Type u} [Field κ] {M : ℕ} (ψ : Matrix (Fin M) (Fin M) (PowerSeries κ))
    (hit : ∀ i j : ℕ, ψ.map (PowerSeries.coeff i) * ψ.map (PowerSeries.coeff j) =
      ((i + j).choose i : κ) • ψ.map (PowerSeries.coeff (i + j))) :
    ψ.map (mapAtPrime κ) = ψ.map (mapAtZero κ) * ψ.map (mapAtOne κ) := by
  ext a l e
  have h := congrFun (congrFun (hit (e 0) (e 1)) a) l
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, coeff_map_at_zero_mul_map_at_one, coeff_map_at_char]
  exact h.symm

lemma map_add_coeff {κ : Type u} [Field κ] (f : PowerSeries κ) (h : mapAtPrime κ f = mapAtZero κ f + mapAtOne κ f) :
    PowerSeries.coeff 0 f = 0 ∧ ∀ n i : ℕ, 0 < i → i < n → (n.choose i : κ) * PowerSeries.coeff n f = 0 := by
  constructor
  · have h0 := congrArg (MvPowerSeries.coeff (R := κ) (0 : Fin 2 →₀ ℕ)) h
    rw [map_add, coeff_map_at_char, coeff_map_at_zero, coeff_map_at_one] at h0
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Nat.choose_self, Nat.cast_one,
      one_mul, if_true] at h0
    have hz : PowerSeries.coeff 0 f + PowerSeries.coeff 0 f - PowerSeries.coeff 0 f = 0 := by
      rw [← h0]; ring
    simpa using hz
  · intro n i hi hin
    have h0 := congrArg
      (MvPowerSeries.coeff (R := κ) (single 0 i + single 1 (n - i) : Fin 2 →₀ ℕ)) h
    rw [map_add, coeff_map_at_char, coeff_map_at_zero, coeff_map_at_one] at h0
    have e0 : (single 0 i + single 1 (n - i) : Fin 2 →₀ ℕ) 0 = i := by simp
    have e1 : (single 0 i + single 1 (n - i) : Fin 2 →₀ ℕ) 1 = n - i := by simp
    have hni : n - i ≠ 0 := by omega
    have hi' : i ≠ 0 := by omega
    have hsum : i + (n - i) = n := by omega
    rw [e0, e1, if_neg hni, if_neg hi', hsum, add_zero] at h0
    exact h0

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
