import Foliation.CodimOne.Local.DerivationExponentialFlowTaylor
import Foliation.CodimOne.PowerSeries.OrderFiltration

universe u

open MvPowerSeries Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Ssum

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

theorem adicSeriesSum_mul (a b : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) (hb : ∀ j, b j ∈ varsIdeal σ K ^ j) :
    adicSeriesSum a * adicSeriesSum b = adicSeriesSum (fun j : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j, a ij.1 * b ij.2) := by
  have hc : ∀ j : ℕ, (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j, a ij.1 * b ij.2) ∈ varsIdeal σ K ^ j := by
    intro j; refine Ideal.sum_mem _ (fun ij hij => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]; exact Ideal.mul_mem_mul (ha _) (hb _)
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have h1 := adicSeriesSum_sub_partialSum_mem a ha N
  have h2 := adicSeriesSum_sub_partialSum_mem b hb N
  have h3 := adicSeriesSum_sub_partialSum_mem _ hc N
  have hCN : ∑ j ∈ Finset.range N, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j, a ij.1 * b ij.2 =
      ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range (N - i), a i * b l := by
    rw [← Finset.sum_range_diag_flip N (fun i l => a i * b l)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hD : (∑ j ∈ Finset.range N, a j) * (∑ j ∈ Finset.range N, b j) -
      ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range (N - i), a i * b l ∈ varsIdeal σ K ^ N := by
    rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N i), add_sub_cancel_left]
    refine Ideal.sum_mem _ (fun l hl => ?_)
    rw [Finset.mem_Ico] at hl
    have hl1 := hl.1
    have hNil : N ≤ i + l := by omega
    exact varsIdeal_pow_antitone hNil (by rw [pow_add]; exact Ideal.mul_mem_mul (ha i) (hb l))
  rw [hCN] at h3
  have e : adicSeriesSum a * adicSeriesSum b - adicSeriesSum (fun j => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j, a ij.1 * b ij.2) =
      (adicSeriesSum a - ∑ j ∈ Finset.range N, a j) * adicSeriesSum b +
      (∑ j ∈ Finset.range N, a j) * (adicSeriesSum b - ∑ j ∈ Finset.range N, b j) +
      ((∑ j ∈ Finset.range N, a j) * (∑ j ∈ Finset.range N, b j) -
        ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range (N - i), a i * b l) -
      (adicSeriesSum (fun j => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j, a ij.1 * b ij.2) -
        ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range (N - i), a i * b l) := by ring
  rw [e]
  exact sub_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)) hD) h3

theorem adicSeriesSum_add' (a b : ℕ → MvPowerSeries σ K) : adicSeriesSum (fun j => a j + b j) = adicSeriesSum a + adicSeriesSum b := by
  ext n
  rw [coeff_adicSeriesSum, map_add, coeff_adicSeriesSum, coeff_adicSeriesSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_add]

theorem adicSeriesSum_zero : adicSeriesSum (fun _ => (0 : MvPowerSeries σ K)) = 0 := by
  ext n; rw [coeff_adicSeriesSum]; simp

theorem adicSeriesSum_eq_sum_of_eq_zero (a : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) (M : ℕ)
    (hz : ∀ j, M ≤ j → a j = 0) : adicSeriesSum a = ∑ j ∈ Finset.range M, a j := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rcases le_or_gt M N with h | h
  · have := adicSeriesSum_sub_partialSum_mem a ha N
    rwa [← Finset.sum_range_add_sum_Ico _ h, Finset.sum_eq_zero (s := Finset.Ico M N)
      (fun j hj => hz j (Finset.mem_Ico.mp hj).1), add_zero] at this
  · have := adicSeriesSum_sub_partialSum_mem a ha M
    exact varsIdeal_pow_antitone h.le this

end Ssum

section Subst

variable {V W : Type*} [Fintype V] [Fintype W] {κ κ₂ : Type*} [Field κ] [Field κ₂]
variable (σ : κ →+* MvPowerSeries W κ₂) (b : V → MvPowerSeries W κ₂)

noncomputable abbrev mvPolynomialSubst : MvPolynomial V κ →+* MvPowerSeries W κ₂ := MvPolynomial.eval₂Hom σ b

theorem mvPolynomialSubst_mem_pow (hb : ∀ v, b v ∈ varsIdeal W κ₂) (N : ℕ) {P : MvPolynomial V κ}
    (hP : P ∈ MvPolynomial.idealOfVars V κ ^ N) : mvPolynomialSubst σ b P ∈ varsIdeal W κ₂ ^ N := by
  have h1 : Ideal.map (mvPolynomialSubst σ b) (MvPolynomial.idealOfVars V κ) ≤ varsIdeal W κ₂ := by
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    show mvPolynomialSubst σ b (MvPolynomial.X v) ∈ varsIdeal W κ₂
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; exact hb v
  have h2 : mvPolynomialSubst σ b P ∈ Ideal.map (mvPolynomialSubst σ b) (MvPolynomial.idealOfVars V κ ^ N) := Ideal.mem_map_of_mem _ hP
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 N h2

noncomputable def powerSeriesSubst (f : MvPowerSeries V κ) : MvPowerSeries W κ₂ :=
  fun n => coeff n (mvPolynomialSubst σ b (truncTotal (n.degree + 1) f))

theorem coeff_powerSeriesSubst (f : MvPowerSeries V κ) (n : W →₀ ℕ) :
    coeff n (powerSeriesSubst σ b f) = coeff n (mvPolynomialSubst σ b (truncTotal (n.degree + 1) f)) := rfl

variable {b}

theorem powerSeriesSubst_sub_trunc (hb : ∀ v, b v ∈ varsIdeal W κ₂) (f : MvPowerSeries V κ) (N : ℕ) :
    powerSeriesSubst σ b f - mvPolynomialSubst σ b (truncTotal N f) ∈ varsIdeal W κ₂ ^ N := by
  rw [mem_varsIdeal_pow_iff]
  intro n hn
  have h := mvPolynomialSubst_mem_pow σ b hb (n.degree + 1) (truncTotal_sub_truncTotal_mem_pow_idealOfVars
    (l := n.degree + 1) (m := n.degree + 1) (n := N) le_rfl (by omega) f)
  have := (mem_varsIdeal_pow_iff (n.degree + 1) _).mp h n (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [map_sub, coeff_powerSeriesSubst, this, sub_self]

theorem powerSeriesSubst_add (hb : ∀ v, b v ∈ varsIdeal W κ₂) (f g : MvPowerSeries V κ) :
    powerSeriesSubst σ b (f + g) = powerSeriesSubst σ b f + powerSeriesSubst σ b g := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have e : powerSeriesSubst σ b (f + g) - (powerSeriesSubst σ b f + powerSeriesSubst σ b g) =
      (powerSeriesSubst σ b (f + g) - mvPolynomialSubst σ b (truncTotal N (f + g))) - (powerSeriesSubst σ b f - mvPolynomialSubst σ b (truncTotal N f)) -
      (powerSeriesSubst σ b g - mvPolynomialSubst σ b (truncTotal N g)) := by rw [map_add, map_add]; ring
  rw [e]
  exact sub_mem (sub_mem (powerSeriesSubst_sub_trunc σ hb _ N) (powerSeriesSubst_sub_trunc σ hb _ N)) (powerSeriesSubst_sub_trunc σ hb _ N)

theorem powerSeriesSubst_mul (hb : ∀ v, b v ∈ varsIdeal W κ₂) (f g : MvPowerSeries V κ) :
    powerSeriesSubst σ b (f * g) = powerSeriesSubst σ b f * powerSeriesSubst σ b g := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have h4 := mvPolynomialSubst_mem_pow σ b hb N (truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars (n := N) f g)
  rw [map_sub, RingHom.map_mul] at h4
  have e : powerSeriesSubst σ b (f * g) - powerSeriesSubst σ b f * powerSeriesSubst σ b g =
      (powerSeriesSubst σ b (f * g) - mvPolynomialSubst σ b (truncTotal N (f * g))) +
      (mvPolynomialSubst σ b (truncTotal N (f * g)) - mvPolynomialSubst σ b (truncTotal N f) * mvPolynomialSubst σ b (truncTotal N g)) -
      (powerSeriesSubst σ b f - mvPolynomialSubst σ b (truncTotal N f)) * powerSeriesSubst σ b g -
      mvPolynomialSubst σ b (truncTotal N f) * (powerSeriesSubst σ b g - mvPolynomialSubst σ b (truncTotal N g)) := by ring
  rw [e]
  exact sub_mem (sub_mem (add_mem (powerSeriesSubst_sub_trunc σ hb _ N) h4)
    (Ideal.mul_mem_right _ _ (powerSeriesSubst_sub_trunc σ hb _ N))) (Ideal.mul_mem_left _ _ (powerSeriesSubst_sub_trunc σ hb _ N))

theorem powerSeriesSubst_coe (hb : ∀ v, b v ∈ varsIdeal W κ₂) (P : MvPolynomial V κ) :
    powerSeriesSubst σ b (P : MvPowerSeries V κ) = mvPolynomialSubst σ b P := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have h1 := powerSeriesSubst_sub_trunc σ hb (P : MvPowerSeries V κ) N
  have h2 : P - truncTotal N (P : MvPowerSeries V κ) ∈ MvPolynomial.idealOfVars V κ ^ N := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, MvPolynomial.coeff_coe, sub_self]
  have h3 := mvPolynomialSubst_mem_pow σ b hb N h2
  rw [map_sub] at h3
  have e : powerSeriesSubst σ b (P : MvPowerSeries V κ) - mvPolynomialSubst σ b P =
      (powerSeriesSubst σ b (P : MvPowerSeries V κ) - mvPolynomialSubst σ b (truncTotal N (P : MvPowerSeries V κ))) -
      (mvPolynomialSubst σ b P - mvPolynomialSubst σ b (truncTotal N (P : MvPowerSeries V κ))) := by ring
  rw [e]; exact sub_mem h1 h3

theorem powerSeriesSubst_mem_pow (hb : ∀ v, b v ∈ varsIdeal W κ₂) (N : ℕ) {f : MvPowerSeries V κ} (hf : f ∈ varsIdeal V κ ^ N) :
    powerSeriesSubst σ b f ∈ varsIdeal W κ₂ ^ N := by
  have h1 := powerSeriesSubst_sub_trunc σ hb f N
  have h2 : truncTotal N f ∈ MvPolynomial.idealOfVars V κ ^ N := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_truncTotal _ hx]
    exact (mem_varsIdeal_pow_iff N f).mp hf x hx
  have := add_mem h1 (mvPolynomialSubst_mem_pow σ b hb N h2)
  rwa [sub_add_cancel] at this

noncomputable def powerSeriesSubstHom (hb : ∀ v, b v ∈ varsIdeal W κ₂) : MvPowerSeries V κ →+* MvPowerSeries W κ₂ where
  toFun := powerSeriesSubst σ b
  map_one' := by
    rw [← MvPolynomial.coe_one, powerSeriesSubst_coe σ hb, map_one]
  map_mul' := powerSeriesSubst_mul σ hb
  map_zero' := by
    rw [← MvPolynomial.coe_zero, powerSeriesSubst_coe σ hb, map_zero]
  map_add' := powerSeriesSubst_add σ hb

theorem powerSeriesSubstHom_apply (hb : ∀ v, b v ∈ varsIdeal W κ₂) (f : MvPowerSeries V κ) : powerSeriesSubstHom σ hb f = powerSeriesSubst σ b f := rfl

theorem powerSeriesSubstHom_C (hb : ∀ v, b v ∈ varsIdeal W κ₂) (c : κ) : powerSeriesSubstHom σ hb (C c) = σ c := by
  rw [powerSeriesSubstHom_apply, ← MvPolynomial.coe_C, powerSeriesSubst_coe σ hb, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

theorem powerSeriesSubstHom_X (hb : ∀ v, b v ∈ varsIdeal W κ₂) (v : V) : powerSeriesSubstHom σ hb (X v) = b v := by
  rw [powerSeriesSubstHom_apply, ← MvPolynomial.coe_X, powerSeriesSubst_coe σ hb, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

end Subst

end Foliation.AllRanks.Local.Slicing
