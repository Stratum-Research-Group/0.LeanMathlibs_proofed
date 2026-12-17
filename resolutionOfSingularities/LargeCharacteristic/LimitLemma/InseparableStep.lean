import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.CentreLemma
import LargeCharacteristic.Foundations.PBasisLifting
import LargeCharacteristic.LimitLemma.TauGauss
import LargeCharacteristic.LimitLemma.TauFormula

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

universe u

def TauDerivation.IsShiftOrTaylor {k : Type u} [Field k] {m : ℕ} {om : Fin m → ℝ} (p : ℕ)
    (D : TauDerivation k (Fin m) om) (o : ℕ) : Prop :=
  (o = 1 ∧ ∃ i, D.shift = om i ∧
      (∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c)) ∧
      (∀ j, j ≠ i → D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j)) ∧
      D.tr (MvPowerSeries.X i) = PowerSeries.C (MvPowerSeries.X i) + PowerSeries.X) ∨
    (o = 0 ∧ ∃ (ι : Type u) (b : ι → k) (i₀ : ι), IsPBasis p b ∧ D.shift = 0 ∧
      (∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.mk fun l =>
        MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
          (taylorMap b {i₀} c))) ∧
      ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))

private theorem insepStep_coeff_one_mul {R : Type*} [CommRing R] (tr : R →+* PowerSeries R)
    (htr : ∀ g, PowerSeries.constantCoeff (tr g) = g) (f g : R) :
    PowerSeries.coeff 1 (tr (f * g)) =
      f * PowerSeries.coeff 1 (tr g) + g * PowerSeries.coeff 1 (tr f) := by
  rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, htr]
  ring

private theorem insepStep_coeff_one_pow {R : Type*} [CommRing R] (tr : R →+* PowerSeries R)
    (htr : ∀ g, PowerSeries.constantCoeff (tr g) = g) (f : R) (n : ℕ) :
    PowerSeries.coeff 1 (tr (f ^ n)) = (n : R) * f ^ (n - 1) * PowerSeries.coeff 1 (tr f) := by
  induction n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, insepStep_coeff_one_mul tr htr, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

private theorem insepStep_quot {R : Type*} [CommRing R] {p : ℕ} (hp2 : 2 ≤ p) (hp : (p : R) = 0)
    (tr : R →+* PowerSeries R) (htr : ∀ g, PowerSeries.constantCoeff (tr g) = g) (a b : R) :
    PowerSeries.coeff 1 (tr (a * b ^ (p - 1))) * b =
      b ^ (p - 1) * (PowerSeries.coeff 1 (tr a) * b - a * PowerSeries.coeff 1 (tr b)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [insepStep_coeff_one_mul tr htr, insepStep_coeff_one_pow tr htr]
  simp only [show q + 2 - 1 = q + 1 by omega, Nat.add_sub_cancel]
  push_cast at hp ⊢
  linear_combination (a * b ^ (q + 1) * PowerSeries.coeff 1 (tr b)) * hp

private theorem insepStep_pow_of_derivation {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {ι : Type*} [DecidableEq ι] (b : ι → k) (hb : IsPBasis p b) (Dv : ι → Derivation ℤ k k)
    (hDb : ∀ i j, Dv i (b j) = if j = i then 1 else 0) (hDp : ∀ i x, Dv i (x ^ p) = 0)
    (x : k) (hx : ∀ i, Dv i x = 0) : ∃ y, y ^ p = x := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha, rfl⟩ := hb.isPGenerating x
  have key : ∀ i (μ : ι →₀ ℕ), b i * Dv i (PBasis.monomial b μ) =
      (μ i : k) * PBasis.monomial b μ := by
    intro i μ
    induction μ using Finsupp.induction_linear with
    | zero => simp [PBasis.monomial_zero]
    | add f g hf hg =>
      rw [PBasis.monomial_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Finsupp.add_apply]
      push_cast
      linear_combination (PBasis.monomial b f) * hg + (PBasis.monomial b g) * hf
    | single j n =>
      have hm : PBasis.monomial b (Finsupp.single j n) = b j ^ n := by
        simp [PBasis.monomial, Finsupp.prod_single_index]
      rw [hm, Derivation.leibniz_pow, hDb, nsmul_eq_mul, smul_eq_mul]
      by_cases hj : j = i
      · subst hj
        rcases n with _ | n
        · simp
        · simp only [if_true, Finsupp.single_eq_same, Nat.add_sub_cancel, mul_one]
          rw [pow_succ]
          push_cast
          ring
      · rw [if_neg hj, Finsupp.single_apply, if_neg hj]
        simp
  have hcomb : ∀ i, b i * Dv i (PBasis.combination p b a) =
      PBasis.combination p b (Finsupp.onFinset a.support (fun μ => (μ i : k) * a μ) (fun μ h => by
        rw [Finsupp.mem_support_iff]
        intro h0
        exact h (by rw [h0, mul_zero]))) := by
    intro i
    simp only [PBasis.combination]
    rw [Finsupp.onFinset_sum _ (fun μ => by rw [zero_pow hp0, zero_mul]),
      Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Derivation.leibniz, hDp, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_pow]
    have hcast : ((μ i : ℕ) : k) ^ p = (μ i : k) := by
      have := map_natCast (frobenius k p) (μ i)
      rwa [frobenius_def] at this
    rw [hcast]
    linear_combination (a μ ^ p) * key i μ
  have hzero : ∀ μ ∈ a.support, μ = 0 := by
    intro μ hμ
    ext i
    have h1 := hcomb i
    rw [hx i, mul_zero] at h1
    have h2 := hb.isPIndependent _ (fun ν hν => ha ν (Finsupp.support_onFinset_subset hν)) h1.symm
    have h3 : (μ i : k) * a μ = 0 := by
      have := congrArg (fun f => f μ) h2
      simpa using this
    have h4 : (μ i : k) = 0 := (mul_eq_zero.1 h3).resolve_right (Finsupp.mem_support_iff.1 hμ)
    rw [CharP.cast_eq_zero_iff k p] at h4
    simpa using Nat.eq_zero_of_dvd_of_lt h4 (ha μ hμ i)
  refine ⟨a 0, ?_⟩
  have hsingle : a = Finsupp.single 0 (a 0) := by
    ext μ
    by_cases h : μ = 0
    · subst h; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm h)]
      by_contra hne
      exact h (hzero μ (Finsupp.mem_support_iff.2 hne))
  conv_rhs => rw [hsingle]
  rw [PBasis.combination_single hp0, PBasis.monomial_zero, mul_one]

private theorem insepStep_coeff_pderiv {σ k : Type*} [Field k] [DecidableEq σ] (i : σ)
    (F : MvPolynomial σ k) (t : σ →₀ ℕ) :
    MvPolynomial.coeff t (MvPolynomial.pderiv i F) =
      MvPolynomial.coeff (t + Finsupp.single i 1) F * ((t i : ℕ) + 1 : k) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : s = t + Finsupp.single i 1
    · subst h
      simp
    · rw [if_neg h, zero_mul]
      by_cases h2 : s - Finsupp.single i 1 = t
      · rw [if_pos h2]
        by_cases hs : s i = 0
        · simp [hs]
        · exfalso
          apply h
          rw [← h2]
          ext j
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp [Ne.symm hj]
      · rw [if_neg h2]
  | add f g hf hg => rw [map_add, MvPolynomial.coeff_add_apply, hf, hg, MvPolynomial.coeff_add_apply, add_mul]

private theorem insepStep_dvd_of_pderiv {σ k : Type*} [Field k] {p : ℕ} [CharP k p] [DecidableEq σ]
    (F : MvPolynomial σ k) (hF : ∀ i, MvPolynomial.pderiv i F = 0) :
    ∀ s ∈ F.support, ∀ i, p ∣ s i := by
  intro s hs i
  by_cases h0 : s i = 0
  · rw [h0]; exact dvd_zero p
  have h1 := insepStep_coeff_pderiv i F (s - Finsupp.single i 1)
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  rw [hF i, hs', MvPolynomial.coeff_zero_apply] at h1
  have h2 : ((((s - Finsupp.single i 1 : σ →₀ ℕ)) i : ℕ) : k) + 1 = ((s i : ℕ) : k) := by
    have : (s - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = s i := by simp; omega
    rw [← this]
    push_cast
    ring
  rw [h2] at h1
  have h3 := (mul_eq_zero.1 h1.symm).resolve_left (MvPolynomial.mem_support_iff.1 hs)
  exact (CharP.cast_eq_zero_iff k p _).1 h3

private theorem insepStep_exists_pow {σ k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (F : MvPolynomial σ k) (hdiv : ∀ s ∈ F.support, ∀ i, p ∣ s i)
    (hroot : ∀ s, ∃ y : k, y ^ p = MvPolynomial.coeff s F) : ∃ G : MvPolynomial σ k, G ^ p = F := by
  classical
  choose r hr using hroot
  refine ⟨∑ s ∈ F.support,
    MvPolynomial.monomial (Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) s) (r s), ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff F]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : p • Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) s = s := by
    ext i
    simp [Nat.mul_div_cancel' (hdiv s hs i)]
  rw [MvPolynomial.monomial_pow, hr, hs']

private theorem insepStep_coeff_one_shift {σ : Type*} [Fintype σ] [DecidableEq σ] {k : Type*} [Field k]
    {om : σ → ℝ} (D : TauDerivation k σ om) (i : σ)
    (hC : ∀ c : k, D.tr (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c))
    (hXo : ∀ j, j ≠ i → D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    (hXi : D.tr (MvPowerSeries.X i) = PowerSeries.C (MvPowerSeries.X i) + PowerSeries.X)
    (F : MvPolynomial σ k) :
    PowerSeries.coeff 1 (D.tr (F : MvPowerSeries σ k)) =
      ((MvPolynomial.pderiv i F : MvPolynomial σ k) : MvPowerSeries σ k) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, hC, PowerSeries.coeff_C]
    simp
  | add f g hf hg => rw [MvPolynomial.coe_add, map_add, map_add, hf, hg, map_add, MvPolynomial.coe_add]
  | mul_X f j hf =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, insepStep_coeff_one_mul D.tr D.constantCoeff_tr,
      hf, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
      MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_X]
    by_cases hj : j = i
    · subst hj
      rw [hXi]
      simp
    · rw [hXo j hj]
      simp [hj]

private theorem insepStep_coeff_one_monomial_one {σ : Type*} [Fintype σ] {k : Type*} [Field k]
    {om : σ → ℝ} (D : TauDerivation k σ om)
    (hX : ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j)) (s : σ →₀ ℕ) :
    PowerSeries.coeff 1
      (D.tr ((MvPolynomial.monomial s (1 : k) : MvPolynomial σ k) : MvPowerSeries σ k)) = 0 := by
  induction s using Finsupp.induction with
  | zero => simp [PowerSeries.coeff_one]
  | single_add j n s _ _ ih =>
    have hm : (MvPolynomial.monomial (Finsupp.single j n + s) (1 : k) : MvPolynomial σ k) =
        MvPolynomial.X j ^ n * MvPolynomial.monomial s 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    rw [hm, MvPolynomial.coe_mul, insepStep_coeff_one_mul D.tr D.constantCoeff_tr, ih,
      MvPolynomial.coe_pow, MvPolynomial.coe_X, insepStep_coeff_one_pow D.tr D.constantCoeff_tr, hX]
    simp

private theorem insepStep_coeff_one_coeffMap {σ : Type*} [Fintype σ] {k : Type*} [Field k]
    {om : σ → ℝ} (D : TauDerivation k σ om) (d : k →+ k)
    (hC : ∀ c : k, PowerSeries.coeff 1 (D.tr (MvPowerSeries.C c)) = MvPowerSeries.C (d c))
    (hX : ∀ j, D.tr (MvPowerSeries.X j) = PowerSeries.C (MvPowerSeries.X j))
    (F : MvPolynomial σ k) :
    PowerSeries.coeff 1 (D.tr (F : MvPowerSeries σ k)) =
      (((AddMonoidAlgebra.coeff F).sum (fun s a => MvPolynomial.monomial s (d a)) : MvPolynomial σ k) : MvPowerSeries σ k) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    have hm : (MvPolynomial.monomial s a : MvPolynomial σ k) =
        MvPolynomial.C a * MvPolynomial.monomial s 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, MvPolynomial.coe_mul, insepStep_coeff_one_mul D.tr D.constantCoeff_tr,
      insepStep_coeff_one_monomial_one D hX, MvPolynomial.coe_C, hC, mul_zero, zero_add,
      ← MvPolynomial.coe_C, ← MvPolynomial.coe_mul, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  | add f g hf hg =>
    rw [MvPolynomial.coe_add, map_add, map_add, hf, hg, ← MvPolynomial.coe_add,
      AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (fun _ _ _ => by simp [map_add])]

private theorem insepStep_coeff_coeffMap {σ k : Type*} [Field k] (d : k →+ k) (F : MvPolynomial σ k)
    (t : σ →₀ ℕ) :
    MvPolynomial.coeff t ((AddMonoidAlgebra.coeff F).sum (fun s a => MvPolynomial.monomial s (d a)) : MvPolynomial σ k) =
      d (MvPolynomial.coeff t F) := by
  classical
  rw [MvPolynomial.sum_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

theorem inseparable_exists_tauDerivation {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} (om : Fin m → ℝ) (hom : ∀ s, 0 ≤ om s) (A1 B1 : MvPolynomial (Fin m) k)
    (hB1 : B1 ≠ 0)
    (hnot : ¬ ∃ f : FractionRing (MvPolynomial (Fin m) k),
      f ^ p = algebraMap _ _ A1 / algebraMap _ _ B1) :
    ∃ (D : TauDerivation k (Fin m) om) (o : ℕ), D.IsShiftOrTaylor p o ∧
      PowerSeries.coeff 1 (D.tr (A1 : MvPowerSeries (Fin m) k)) * (B1 : MvPowerSeries (Fin m) k) ≠
        (A1 : MvPowerSeries (Fin m) k) * PowerSeries.coeff 1 (D.tr (B1 : MvPowerSeries (Fin m) k)) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hnot
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : ((p : ℕ) : MvPowerSeries (Fin m) k) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin m) (R := k)), CharP.cast_eq_zero, map_zero]
  set F : MvPolynomial (Fin m) k := A1 * B1 ^ (p - 1) with hF
  have hquot : ∀ D : TauDerivation k (Fin m) om, (∃ o, D.IsShiftOrTaylor p o) →
      PowerSeries.coeff 1 (D.tr (F : MvPowerSeries (Fin m) k)) * (B1 : MvPowerSeries (Fin m) k) =
        0 := by
    rintro D ⟨o, hD⟩
    have h := insepStep_quot hp2 hpR D.tr D.constantCoeff_tr (A1 : MvPowerSeries (Fin m) k)
      (B1 : MvPowerSeries (Fin m) k)
    rw [hcon D o hD, sub_self, mul_zero] at h
    rw [hF, MvPolynomial.coe_mul, MvPolynomial.coe_pow]
    exact h
  have hpd : ∀ i, MvPolynomial.pderiv i F = 0 := by
    intro i
    obtain ⟨D, hsh, hC, hXo, hXi⟩ := tauDerivation_exists_shift (k := k) om hom i
    have h := hquot D ⟨1, Or.inl ⟨rfl, i, hsh, hC, hXo, hXi⟩⟩
    rw [insepStep_coeff_one_shift D i hC hXo hXi, ← MvPolynomial.coe_mul] at h
    have h' : MvPolynomial.pderiv i F * B1 = 0 :=
      MvPolynomial.coe_injective (Fin m) k (by rw [MvPolynomial.coe_zero]; exact h)
    exact (mul_eq_zero.1 h').resolve_right hB1
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) k
  have hder : ∀ i₀ : B, ∃ Dv : Derivation ℤ k k,
      (∀ x, Dv x = MvPowerSeries.coeff
        (Finsupp.single (id (⟨i₀, Set.mem_singleton i₀⟩ : ({i₀} : Set B))) 1)
        (taylorMap (Subtype.val : B → k) {i₀} x)) ∧
      (∀ j : B, Dv (j : k) = if j = i₀ then 1 else 0) ∧ ∀ x, Dv (x ^ p) = 0 := fun i₀ =>
    (taylorMap_isTaylorMap_of_isPBasis hB ({i₀} : Set B)).exists_derivation Function.injective_id
      i₀ (Set.mem_singleton i₀)
  choose Dv hDv hDb hDp using hder
  have hcoef : ∀ s, ∀ i₀ : B, Dv i₀ (MvPolynomial.coeff s F) = 0 := by
    intro s i₀
    obtain ⟨D, hsh, hC, hX⟩ := tauDerivation_exists_taylor (σ := Fin m) hB i₀ om
    have h := hquot D ⟨0, Or.inr ⟨rfl, B, Subtype.val, i₀, hB, hsh, hC, hX⟩⟩
    have hC' : ∀ c : k, PowerSeries.coeff 1 (D.tr (MvPowerSeries.C c)) =
        MvPowerSeries.C ((Dv i₀).toLinearMap.toAddMonoidHom c) := by
      intro c
      rw [hC, PowerSeries.coeff_mk]
      exact congrArg MvPowerSeries.C (hDv i₀ c).symm
    rw [insepStep_coeff_one_coeffMap D _ hC' hX, ← MvPolynomial.coe_mul] at h
    have h' := (mul_eq_zero.1 (MvPolynomial.coe_injective (Fin m) k
      (by rw [MvPolynomial.coe_zero]; exact h))).resolve_right hB1
    have h'' := congrArg (MvPolynomial.coeff s) h'
    rw [insepStep_coeff_coeffMap, MvPolynomial.coeff_zero_apply] at h''
    exact h''
  have hroot : ∀ s, ∃ y : k, y ^ p = MvPolynomial.coeff s F := fun s =>
    insepStep_pow_of_derivation (Subtype.val : B → k) hB Dv hDb hDp _ (hcoef s)
  obtain ⟨G, hG⟩ := insepStep_exists_pow F (insepStep_dvd_of_pderiv F hpd) hroot
  have hBne : algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) B1 ≠ 0 :=
    fun h => hB1 (IsFractionRing.injective (MvPolynomial (Fin m) k)
      (FractionRing (MvPolynomial (Fin m) k)) (by rw [h, map_zero]))
  refine ⟨algebraMap _ _ G / algebraMap _ _ B1, ?_⟩
  rw [div_pow, ← map_pow, hG, hF, map_mul, map_pow, div_eq_div_iff (pow_ne_zero _ hBne) hBne,
    mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]

private theorem insepStep_le_of_forall_coe {x y : WithTop ℝ}
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe y =>
      exfalso
      have := h (y + 1) le_top
      have := WithTop.coe_le_coe.1 this
      linarith
  | coe x => exact h x le_rfl

private theorem insepStep_coe_le_toWithTop {a : ℝ} {x : ℝ≥0∞} (h : ENNReal.ofReal a ≤ x) :
    (a : WithTop ℝ) ≤ centreValuation_toWithTop x := by
  induction x using ENNReal.recTopCoe with
  | top => exact le_top
  | coe x =>
    rw [centreValuation_toWithTop_coe]
    refine WithTop.coe_le_coe.2 ?_
    rcases le_or_gt a 0 with ha | ha
    · exact ha.trans x.2
    · rw [← ENNReal.ofReal_coe_nnreal] at h
      exact (ENNReal.ofReal_le_ofReal_iff x.2).1 h

private theorem insepStep_sub_le_toWithTop {c r : ℝ} (hc : 0 ≤ c) {x y : ℝ≥0∞}
    (hxy : x ≤ y + ENNReal.ofReal c) (hr : (r : WithTop ℝ) ≤ centreValuation_toWithTop x) :
    ((r - c : ℝ) : WithTop ℝ) ≤ centreValuation_toWithTop y := by
  induction y using ENNReal.recTopCoe with
  | top => exact le_top
  | coe y =>
    rw [centreValuation_toWithTop_coe]
    refine WithTop.coe_le_coe.2 ?_
    induction x using ENNReal.recTopCoe with
    | top => simp at hxy
    | coe x =>
      rw [centreValuation_toWithTop_coe] at hr
      have hr' : r ≤ (x : ℝ) := WithTop.coe_le_coe.1 hr
      rw [ENNReal.ofReal, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hxy
      have h2 : (x : ℝ) ≤ (y : ℝ) + c := by
        have := NNReal.coe_le_coe.2 hxy
        rwa [NNReal.coe_add, Real.coe_toNNReal _ hc] at this
      linarith

private theorem insepStep_exists_ringHom {Λ B : Type*} [CommRing Λ] [CommRing B] (io : Λ →+* B)
    (hio : Function.Injective io) (T : B →+* PowerSeries B) (F : Λ → PowerSeries Λ)
    (hF : ∀ g, T (io g) = PowerSeries.map io (F g)) :
    ∃ Tr : Λ →+* PowerSeries Λ, ∀ g, Tr g = F g := by
  have hinj : Function.Injective (PowerSeries.map io) := fun x y h => by
    ext n
    apply hio
    have := congrArg (PowerSeries.coeff n) h
    simpa using this
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun _ => rfl⟩
  · apply hinj
    rw [← hF, map_one, map_one, map_one]
  · intro x y
    apply hinj
    rw [← hF, map_mul, map_mul, map_mul, hF, hF]
  · apply hinj
    rw [← hF, map_zero, map_zero, map_zero]
  · intro x y
    apply hinj
    rw [← hF, map_add, map_add, map_add, hF, hF]

private theorem insepStep_gauss_image {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO]
    [CommRing AK] [IsDomain AK] (RS : RootSetting A AO AK) (T : AK →+* PowerSeries AK)
    (TrO : AO →+* PowerSeries AO) (hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g)
    (hcomp : ∀ g, T (RS.incl g) = PowerSeries.map RS.incl (TrO g))
    (V : RealValuation (PowerSeries AK)) (tK L : ℝ) (hLt : L ≤ tK)
    (hV : ∀ (G : PowerSeries AK) (s : ℝ), (s : WithTop ℝ) ≤ V G ↔
      ∀ l : ℕ, ((s - l * tK : ℝ) : WithTop ℝ) ≤ RS.nuLow (PowerSeries.coeff l G))
    (hest : ∀ (g : AK) (l : ℕ) (r : ℝ), (r : WithTop ℝ) ≤ RS.nuLow g →
      ((r - l * L : ℝ) : WithTop ℝ) ≤ RS.nuLow (PowerSeries.coeff l (T g)))
    (γ : AO) (m : ℝ) (hm : (m : WithTop ℝ) ≤ RS.nuLow (RS.centre - RS.incl γ))
    (hmR : RS.R - m ≤ tK - L) (Wl : Polynomial AO) :
    RS.nuKO Wl ≤ rootGaussValue V (PowerSeries.C RS.centre) RS.R
      (((Wl.map TrO).comp (Polynomial.X + Polynomial.C (TrO γ - PowerSeries.C γ))).map
        (PowerSeries.map RS.incl)) := by
  have hring : (PowerSeries.map RS.incl).comp TrO = T.comp RS.incl := by
    ext1 g
    exact (hcomp g).symm
  have hmap : ((Wl.map TrO).comp (Polynomial.X + Polynomial.C (TrO γ - PowerSeries.C γ))).map
      (PowerSeries.map RS.incl) = ((Wl.map RS.incl).map T).comp
        (Polynomial.X + Polynomial.C (T (RS.incl γ) - PowerSeries.C (RS.incl γ))) := by
    rw [Polynomial.map_comp, Polynomial.map_map, hring, ← Polynomial.map_map]
    congr 1
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_sub, hcomp, PowerSeries.map_C]
  rw [hmap, tauGauss_rootGaussValue_comp]
  have hcc : ((RS.R : ℝ) : WithTop ℝ) ≤ V (PowerSeries.C RS.centre +
      (T (RS.incl γ) - PowerSeries.C (RS.incl γ)) - T RS.centre) := by
    have hrw : PowerSeries.C RS.centre + (T (RS.incl γ) - PowerSeries.C (RS.incl γ)) - T RS.centre =
        PowerSeries.C (RS.centre - RS.incl γ) - T (RS.centre - RS.incl γ) := by
      rw [map_sub, map_sub]
      ring
    rw [hrw, hV]
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0,
        PowerSeries.constantCoeff_C, sub_self, AddValuation.map_zero]
      exact le_top
    · rw [map_sub, PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl), zero_sub,
        AddValuation.map_neg]
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hest _ l m hm)
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith
  rw [tauGauss_rootGaussValue_centre V (T RS.centre) _ RS.R RS.R_pos.le hcc]
  refine le_trans ?_ (tauGauss_rootGaussValue_le_map T RS.nuLow V (fun g => ?_) RS.centre RS.R
    (Wl.map RS.incl))
  · exact le_rfl
  · refine insepStep_le_of_forall_coe fun a ha => (hV _ a).2 fun l => ?_
    refine le_trans (WithTop.coe_le_coe.2 ?_) (hest g l a ha)
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith

private theorem insepStep_ord_image {A : Type*} [CommRing A] (ord : RealValuation A)
    (ordT : RealValuation (PowerSeries A)) (o : ℝ)
    (hordT : ∀ (G : PowerSeries A) (s : ℝ), (s : WithTop ℝ) ≤ ordT G ↔
      ∀ l : ℕ, ((s - l * o : ℝ) : WithTop ℝ) ≤ ord (PowerSeries.coeff l G))
    (F : A →+* PowerSeries A) (hF : ∀ (g : A) (l : ℕ) (s : ℝ), (s : WithTop ℝ) ≤ ord g →
      ((s - l * o : ℝ) : WithTop ℝ) ≤ ord (PowerSeries.coeff l (F g)))
    (δ : PowerSeries A) (hδ : (1 : WithTop ℝ) ≤ ordT δ) (W : Polynomial A) :
    rootGaussValue ord 0 1 W ≤ rootGaussValue ordT 0 1 ((W.map F).comp
      (Polynomial.X + Polynomial.C δ)) := by
  rw [tauGauss_rootGaussValue_comp, zero_add,
    tauGauss_rootGaussValue_centre ordT 0 δ 1 zero_le_one (by rw [sub_zero]; exact_mod_cast hδ)]
  have h := tauGauss_rootGaussValue_le_map F ord ordT (fun g => insepStep_le_of_forall_coe
    fun a ha => (hordT _ a).2 fun l => hF g l a ha) 0 1 W
  rwa [map_zero] at h

namespace LimitLemma

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

abbrev RootCluster.adj (RC : RootCluster D) :
    Subalgebra (MvPowerSeries (Fin (n + 1)) S.k) (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) :=
  Algebra.adjoin _ (Set.range RC.th)

abbrev RootCluster.rootField (RC : RootCluster D) :
    IntermediateField (FractionRing (MvPowerSeries (Fin (n + 1)) S.k))
      (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) :=
  IntermediateField.adjoin _ (Set.range RC.th)

def inseparableZeta (P : ProjectedData g S) (sc : P.ScaleData) : ℝ :=
  max (6 * sc.Xs + 4 * P.deltaLow) (300 * sc.Xs)

def inseparableShift {om : Fin (n + 1) → ℝ} (Dt : TauDerivation S.k (Fin (n + 1)) om)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (c0 c1 : MvPowerSeries (Fin (n + 1)) S.k) : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k) :=
  Dt.conj φ (c1 - c0) - PowerSeries.C (c1 - c0)

def inseparableImage {om : Fin (n + 1) → ℝ} (Dt : TauDerivation S.k (Fin (n + 1)) om)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (c0 c1 : MvPowerSeries (Fin (n + 1)) S.k) (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) :
    Polynomial (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)) :=
  (W.map (Dt.conj φ)).comp (Polynomial.X + Polynomial.C (inseparableShift Dt φ c0 c1))

def WeierstrassData.IsTauSetting (D : WeierstrassData P sc pr ep0)
    (RSt : RootSetting (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k)))
      (PowerSeries (MvPowerSeries (Fin (n + 1)) S.K')))
    (t : ℝ) (Wt : Polynomial (PowerSeries (MvPowerSeries (Fin (n + 1)) S.k))) : Prop :=
  RSt.R = S.maxWeight ∧ RSt.Z = P.zPrime ep0 ∧
    (∀ (G : PowerSeries (MvPowerSeries (Fin (n + 1)) S.k)) (s : ℝ),
      (s : WithTop ℝ) ≤ RSt.nu G ↔ ∀ l : ℕ, ((s - l * t : ℝ) : WithTop ℝ) ≤
        (P.rootSetting (P.zPrime ep0) pr.c0).nu (PowerSeries.coeff l G)) ∧
    Wt.Monic ∧ Wt.natDegree = D.W.natDegree ∧
    (∃ Wl : Polynomial (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))),
      Wl.Monic ∧ Wl.natDegree = D.W.natDegree ∧ RSt.redPoly Wl = Wt ∧
      ((D.a : ℝ) : WithTop ℝ) ≤ RSt.nuKO Wl ∧ ((D.a / S.maxWeight : ℝ) : WithTop ℝ) ≤ RSt.Ord Wt) ∧
    ∃ Wl0 : Polynomial (PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))),
      Wl0.Monic ∧ Wl0.natDegree = D.W.natDegree ∧ RSt.redPoly Wl0 = D.W.map PowerSeries.C ∧
      ((D.a : ℝ) : WithTop ℝ) ≤ RSt.nuKO Wl0 ∧
      ((D.a / S.maxWeight : ℝ) : WithTop ℝ) ≤ RSt.Ord (D.W.map PowerSeries.C)

private theorem insepStep_nonneg_of_isIntegral {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    (v : RealValuation F) (hA : ∀ a : A, 0 ≤ v (algebraMap A F a)) {x : F}
    (hx : IsIntegral A x) : 0 ≤ v x := by
  obtain ⟨f, hm, hf⟩ := hx
  by_contra hneg
  push Not at hneg
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hneg
    exact absurd hneg (not_lt.2 le_top)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 hx0)
  have hr0 : r < 0 := by
    rw [← hr] at hneg
    exact_mod_cast hneg
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have h1 : c = 1 := by rwa [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm
    subst h1
    simp at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  have h2 := congrArg v hf
  rw [AddValuation.map_neg, AddValuation.map_pow, ← hr] at h2
  have h3 : ((f.natDegree : ℕ) • ((r : ℝ) : WithTop ℝ)) <
      v (∑ i ∈ Finset.range f.natDegree, algebraMap A F (f.coeff i) * x ^ i) := by
    refine AddValuation.map_lt_sum v ?_ fun i hi => ?_
    · rw [← WithTop.coe_nsmul]
      exact WithTop.coe_ne_top
    · rw [AddValuation.map_mul, AddValuation.map_pow, ← hr, ← WithTop.coe_nsmul,
        ← WithTop.coe_nsmul]
      have hi' : i < f.natDegree := Finset.mem_range.1 hi
      have hc := hA (f.coeff i)
      generalize v (algebraMap A F (f.coeff i)) = w at hc ⊢
      induction w using WithTop.recTopCoe with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe w =>
        rw [← WithTop.coe_add]
        refine WithTop.coe_lt_coe.2 ?_
        have hw : (0 : ℝ) ≤ w := by exact_mod_cast hc
        simp only [nsmul_eq_mul]
        have : ((i : ℝ)) < f.natDegree := by exact_mod_cast hi'
        nlinarith
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem RootCluster.nuHat_adj (h : HypZ P sc pr ep0) (RC : RootCluster D) :
    (∀ u, 0 ≤ (RC.nuHat.comap (RC.adj.val : RC.adj →+* _)) u) ∧
      ∀ u, u ≠ 0 → (RC.nuHat.comap (RC.adj.val : RC.adj →+* _)) u ≠ ⊤ := by
  have hint : ∀ a, IsIntegral (MvPowerSeries (Fin (n + 1)) S.k) (RC.th a) := by
    intro a
    refine ⟨D.W, D.isWeierstrass.1, ?_⟩
    rw [← Polynomial.eval_map, RC.th_spec, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  have hle : RC.adj ≤ integralClosure (MvPowerSeries (Fin (n + 1)) S.k)
      (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact hint a)
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · change 0 ≤ RC.nuHat (u : RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
    refine insepStep_nonneg_of_isIntegral RC.nuHat (fun a => ?_) (hle u.2)
    rw [RC.nuHat_ext a]
    exact (P.rootSetting (P.zPrime ep0) pr.c0).nu_nonneg a
  · change RC.nuHat (u : RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) ≠ ⊤
    rw [Ne, AddValuation.top_iff]
    exact fun h => hu (Subtype.ext h)

private theorem insepStep_exists_coords (h : HypZ P sc pr ep0) :
    ∃ Xc : Fin (n + 1) → P.tail.Lam, P.tail.IsCoordinates Xc ∧ (∀ l, P.tail.red (Xc l) = P.Xp l) ∧
      ∀ l, ENNReal.ofReal (P.be l) ≤ P.tail.nuK (Xc l) := by
  have hw : ∀ i, 0 < P.tail.centre.w i := fun i => h.weights_pos i.succ
  have hne : ∀ l, P.Xp l ≠ 0 := by
    intro l hl
    have h1 := P.Xp_isParameters.linearIndependent.ne_zero l
    apply h1
    simp only [hl]
    exact (linearPartMap (Fin (n + 1)) S.k).map_zero
  choose Xc hXc1 hXc2 using fun l => P.tail.exists_lift_nuK_eq_ubar hw (hne l)
  refine ⟨Xc, ?_, hXc1, fun l => ?_⟩
  · have : (fun i => P.tail.red (Xc i)) = P.Xp := funext hXc1
    rw [Setting.IsCoordinates, this]
    exact P.Xp_isParameters
  · rw [hXc2 l, ProjectedData.be]
    exact ENNReal.ofReal_toReal_le

private theorem insepStep_exists_gamma (hw : ∀ i, 0 < S.centre.w i)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1)) :
    ∃ γ : MvPowerSeries (Fin (n + 1)) (PowerSeries S.k),
      (P.rootSetting (P.zPrime ep0) pr.c0).red γ = c1 - pr.c0 ∧
      ((S.maxWeight - 3 * sc.Xs - P.deltaLow : ℝ) : WithTop ℝ) ≤
        (P.rootSetting (P.zPrime ep0) pr.c0).nuLow ((P.rootSetting (P.zPrime ep0) pr.c0).centre -
          (P.rootSetting (P.zPrime ep0) pr.c0).incl γ) := by
  set RS := P.rootSetting (P.zPrime ep0) pr.c0 with hRS
  have hW1 : IsWeierstrassPoly (Polynomial.X - Polynomial.C (c1 - pr.c0)) := by
    refine ⟨Polynomial.monic_X_sub_C _, fun i hi => ?_⟩
    rw [Polynomial.natDegree_X_sub_C] at hi
    obtain rfl : i = 0 := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp [hc1, pr.constantCoeff_c0]
  obtain ⟨Wt1, hm, hdeg, hred, hval⟩ := P.rootSetting_exists_lift (P.zPrime ep0) pr.c0
    pr.constantCoeff_c0 _ hW1 hw
  rw [Polynomial.natDegree_X_sub_C] at hdeg
  have hWt1 := hm.eq_X_add_C hdeg
  refine ⟨-Wt1.coeff 0, ?_, ?_⟩
  · have h0 := congrArg (fun q => Polynomial.coeff q 0) hred
    simp only [RootSetting.redPoly, Polynomial.coeff_map, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub] at h0
    rw [map_neg, h0, neg_neg]
  · have hser : rootPolySeries S pr.c0 (Polynomial.X - Polynomial.C (c1 - pr.c0)) =
        X 0 - S.embA c1 := by
      simp only [rootPolySeries, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      ring
    have h1 : ((S.maxWeight - 3 * sc.Xs - P.deltaLow : ℝ) : WithTop ℝ) ≤ RS.nuKO Wt1 := by
      rw [hval, hser]
      exact insepStep_coe_le_toWithTop hT1
    rw [RootSetting.nuKO, RootSetting.nuK, le_rootGaussValue_iff] at h1
    have h2 := h1 0
    simp only [Nat.cast_zero, zero_mul, sub_zero] at h2
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, hWt1] at h2
    simpa [sub_eq_add_neg, add_comm] using h2

private theorem insepStep_exists_translation (h : HypZ P sc pr ep0)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o) :
    ∃ (T : P.tail.BB →+* PowerSeries P.tail.BB)
      (TrO : P.tail.Lam →+* PowerSeries P.tail.Lam) (tK o' L : ℝ),
      (∀ g, PowerSeries.constantCoeff (T g) = g) ∧
      (∀ g, T (P.tail.io g) = PowerSeries.map P.tail.io (TrO g)) ∧
      (∀ g (s : ℕ), P.tail.red (PowerSeries.coeff s (TrO g)) =
        PowerSeries.coeff s (Dt.conj φ (P.tail.red g))) ∧
      (∀ g (s : ℕ), P.tail.centre.value g ≤
        P.tail.centre.value (PowerSeries.coeff s (T g)) + ENNReal.ofReal (s * L)) ∧
      0 < tK ∧ 0 < o' ∧ 0 ≤ L ∧ L ≤ tK ∧ 3 * sc.Xs + P.deltaLow ≤ tK - L ∧
      tK + (P.zPrime ep0 : ℝ) * o' = Dt.shift + inseparableZeta P sc ∧
      ∀ (g : MvPowerSeries (Fin (n + 1)) S.k) (l : ℕ) (s : ℝ),
        (s : WithTop ℝ) ≤ centreValuation (rootOrdCentre S.k (n + 1)) g →
        ((s - l * o' : ℝ) : WithTop ℝ) ≤
          centreValuation (rootOrdCentre S.k (n + 1)) (PowerSeries.coeff l (Dt.conj φ g)) := by
  classical
  have hnum := h.numbers
  have hX : 0 < sc.Xs := hnum.2.2.2.2.1
  have hΔ : 0 ≤ P.deltaLow := hnum.2.2.2.2.2.2.1
  have hZ' : 0 < (P.zPrime ep0 : ℝ) := by
    have h1 := hnum.2.1
    rw [ProjectedData.zPrime, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hζ1 : 6 * sc.Xs + 4 * P.deltaLow ≤ inseparableZeta P sc := le_max_left _ _
  have hζ2 : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
  have hom : ∀ s, 0 < (P.vZ (P.zPrime ep0)).w s := fun s =>
    add_pos_of_pos_of_nonneg (P.b_pos s) (P.zPrime ep0).2
  obtain ⟨Xc, hXc, hXred, hXbe⟩ := insepStep_exists_coords h
  obtain ⟨φΛ, hφΛ⟩ := P.tail.exists_algEquiv_of_isCoordinates hXc
  have hφ' : ∀ l, φ (P.tail.red (Xc l)) = X l := fun l => by rw [hXred, hφ]
  have hbe0 : ∀ l, 0 ≤ P.be l := fun l => ENNReal.toReal_nonneg
  have hsumΔ : (∑ l, P.tail.centre.w l - ∑ l, P.be l) = P.deltaLow := rfl
  rcases hDt with ⟨-, i, hsh, hC, hXo, hXi⟩ | ⟨-, ι, b, i₀, hb, hsh, hC, hX⟩
  · obtain ⟨T, hT0, hTio, hTest⟩ := P.tail.exists_hasseTranslation hXc φΛ hφΛ i
    obtain ⟨TrO, hTrO⟩ := insepStep_exists_ringHom P.tail.io P.tail.io_injective T _ hTio
    have hbi : P.be i ≤ P.b i := P.be_le_b i
    have hbi0 := hbe0 i
    refine ⟨T, TrO, P.b i + inseparableZeta P sc, 1, P.be i + 2 * P.deltaLow, hT0,
      fun g => by rw [hTrO]; exact hTio g, fun g s => ?_, fun g s => ?_,
      by linarith [P.b_pos i], one_pos, by linarith, by linarith,
      by linarith, ?_, fun g l s hs => ?_⟩
    · rw [hTrO, PowerSeries.coeff_mk]
      exact tauFormula_red_shift P.tail hom Dt i hsh hC hXo hXi φΛ hφΛ φ hφ' g s
    · have := hTest P.be hbe0 hXbe g s
      rwa [hsumΔ] at this
    · rw [hsh]
      simp only [ProjectedData.vZ]
      ring
    · have hco : PowerSeries.coeff l (Dt.conj φ g) =
          φ.symm (hasseDerivRing (Finsupp.single i l) (φ g)) := by
        simp only [TauDerivation.conj, RingHom.coe_comp, Function.comp_apply,
          PowerSeries.coeff_map]
        rw [tauFormula_shift hom Dt i hsh hC hXo hXi]
        rfl
      rw [hco, tauFormula_ord_algEquiv, mul_one]
      exact tauFormula_ord_hasse i l (φ g) s (by rwa [tauFormula_ord_algEquiv])
  · obtain ⟨T, hT0, -, hTio, -, hTest⟩ := P.tail.exists_pBasisTranslation hb i₀ hXc φΛ hφΛ
    obtain ⟨TrO, hTrO⟩ := insepStep_exists_ringHom P.tail.io P.tail.io_injective T _ hTio
    refine ⟨T, TrO, inseparableZeta P sc - 3 * sc.Xs, 3 * sc.Xs / (P.zPrime ep0 : ℝ),
      2 * P.deltaLow, hT0, fun g => by rw [hTrO]; exact hTio g, fun g s => ?_, fun g s => ?_,
      by linarith, div_pos (by linarith) hZ', by linarith, by linarith, by linarith, ?_,
      fun g l s hs => ?_⟩
    · rw [hTrO, PowerSeries.coeff_mk]
      exact tauFormula_red_taylor P.tail hom b i₀ Dt hsh hC hX φΛ hφΛ φ hφ' g s
    · have := hTest P.be hbe0 hXbe g s
      rwa [hsumΔ] at this
    · rw [hsh, mul_div_cancel₀ _ hZ'.ne']
      ring
    · let d : S.k →+ S.k :=
        { toFun := fun c => MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
            (taylorMap b {i₀} c)
          map_zero' := by simp
          map_add' := fun x y => by simp }
      let u : MvPowerSeries (Fin (n + 1)) S.k := fun e => d (MvPowerSeries.coeff e (φ g))
      have hco : PowerSeries.coeff l (Dt.conj φ g) = φ.symm u := by
        simp only [TauDerivation.conj, RingHom.coe_comp, Function.comp_apply,
          PowerSeries.coeff_map]
        refine congrArg φ.symm (MvPowerSeries.ext fun e => ?_)
        exact tauFormula_taylor hom b i₀ Dt hsh hC hX (φ g) l e
      rw [hco, tauFormula_ord_algEquiv]
      have h1 : (s : WithTop ℝ) ≤ centreValuation (rootOrdCentre S.k (n + 1)) u :=
        le_trans hs (le_trans (le_of_eq (tauFormula_ord_algEquiv φ g).symm)
          (tauFormula_ord_coeffMap d (φ g)))
      refine le_trans (WithTop.coe_le_coe.2 ?_) h1
      have : 0 ≤ (l : ℝ) * (3 * sc.Xs / (P.zPrime ep0 : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (div_pos (by linarith) hZ').le
      linarith

private theorem insepStep_tauSetting_of (h : HypZ P sc pr ep0) (D : WeierstrassData P sc pr ep0)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w)
    (T : P.tail.BB →+* PowerSeries P.tail.BB) (TrO : P.tail.Lam →+* PowerSeries P.tail.Lam)
    (tK o' L : ℝ) (hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g)
    (hcomp : ∀ g, T (P.tail.io g) = PowerSeries.map P.tail.io (TrO g))
    (hTred : ∀ g (s : ℕ), P.tail.red (PowerSeries.coeff s (TrO g)) =
      PowerSeries.coeff s (Dt.conj φ (P.tail.red g)))
    (hTest : ∀ g (s : ℕ), P.tail.centre.value g ≤
      P.tail.centre.value (PowerSeries.coeff s (T g)) + ENNReal.ofReal (s * L))
    (htK : 0 < tK) (ho' : 0 < o') (hL0 : 0 ≤ L) (hLt : L ≤ tK)
    (hslack : 3 * sc.Xs + P.deltaLow ≤ tK - L)
    (hweight : tK + (P.zPrime ep0 : ℝ) * o' = Dt.shift + inseparableZeta P sc)
    (hordF : ∀ (g : MvPowerSeries (Fin (n + 1)) S.k) (l : ℕ) (s : ℝ),
      (s : WithTop ℝ) ≤ centreValuation (rootOrdCentre S.k (n + 1)) g →
      ((s - l * o' : ℝ) : WithTop ℝ) ≤
        centreValuation (rootOrdCentre S.k (n + 1)) (PowerSeries.coeff l (Dt.conj φ g)))
    (γ : MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))
    (hγred : (P.rootSetting (P.zPrime ep0) pr.c0).red γ = c1 - pr.c0)
    (hγ : ((S.maxWeight - 3 * sc.Xs - P.deltaLow : ℝ) : WithTop ℝ) ≤
      (P.rootSetting (P.zPrime ep0) pr.c0).nuLow ((P.rootSetting (P.zPrime ep0) pr.c0).centre -
        (P.rootSetting (P.zPrime ep0) pr.c0).incl γ)) :
    ∃ RSt, D.IsTauSetting RSt (Dt.shift + inseparableZeta P sc)
      (inseparableImage Dt φ pr.c0 c1 D.W) := by
  classical
  set RS := P.rootSetting (P.zPrime ep0) pr.c0 with hRS
  obtain ⟨hred, hincl, hR, hZ, hnuLow, hvb, hord, hnu, hcen⟩ :=
    P.rootSetting_spec (P.zPrime ep0) pr.c0
  have hnum := h.numbers
  have hX : 0 < sc.Xs := hnum.2.2.2.2.1
  have hΔ : 0 ≤ P.deltaLow := hnum.2.2.2.2.2.2.1
  have hZ' : 0 < (P.zPrime ep0 : ℝ) := by
    have h1 := hnum.2.1
    rw [ProjectedData.zPrime, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hζ1 : 6 * sc.Xs + 4 * P.deltaLow ≤ inseparableZeta P sc := le_max_left _ _
  have hζ2 : 300 * sc.Xs ≤ inseparableZeta P sc := le_max_right _ _
  obtain ⟨W0, hW0m, hW0d, hW0r, hW0v⟩ := P.rootSetting_exists_lift (P.zPrime ep0) pr.c0
    pr.constantCoeff_c0 D.W D.isWeierstrass h.weights_pos
  have hlow0 : ∀ e, 0 ≤ RS.nuLow e := fun e => by
    rw [hnuLow, centreValuation_apply, ← centreValuation_toWithTop_zero]
    exact centreValuation_toWithTop_monotone (by simp)
  obtain ⟨RSt, hRred, hRincl, hRR, hRZ, hRcen, hRlow, hRvb, hRord, hRnu⟩ :=
    tauGauss_rootSetting RS hlow0 tK o' htK ho'
  have hRF : (PowerSeries.map RS.red).comp TrO = (Dt.conj φ).comp RS.red := by
    ext1 g
    refine PowerSeries.ext fun s => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
    rw [hred]
    exact hTred g s
  have hest : ∀ (g : MvPowerSeries (Fin (n + 1)) S.K') (l : ℕ) (r : ℝ),
      (r : WithTop ℝ) ≤ RS.nuLow g → ((r - l * L : ℝ) : WithTop ℝ) ≤
        RS.nuLow (PowerSeries.coeff l (T g)) := by
    intro g l r hr
    rw [hnuLow, centreValuation_apply] at hr ⊢
    exact insepStep_sub_le_toWithTop (mul_nonneg (Nat.cast_nonneg _) hL0) (hTest g l) hr
  have hcomp' : ∀ g, T (RS.incl g) = PowerSeries.map RS.incl (TrO g) := fun g => by
    rw [hincl]
    exact hcomp g
  have hconst : ∀ g, PowerSeries.constantCoeff (Dt.conj φ g) = g := fun g => by
    simp only [TauDerivation.conj, RingHom.coe_comp, Function.comp_apply]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Dt.constantCoeff_tr]
    simp
  have haW : ((D.a : ℝ) : WithTop ℝ) ≤ RS.nuKO W0 := by
    rw [hW0v]
    exact insepStep_coe_le_toWithTop D.ubar_W
  refine ⟨RSt, hRR.trans hR, hRZ.trans hZ, fun G s => ?_, ?_, ?_,
    ⟨(W0.map TrO).comp (Polynomial.X + Polynomial.C (TrO γ - PowerSeries.C γ)), ?_, ?_, ?_, ?_, ?_⟩,
    ⟨W0.map PowerSeries.C, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hRnu G s, hZ, hweight]
  · exact (D.isWeierstrass.1.map _).comp_X_add_C _
  · rw [inseparableImage, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
      D.isWeierstrass.1.natDegree_map]
  · exact (hW0m.map _).comp_X_add_C _
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hW0m.natDegree_map, hW0d]
  · rw [RootSetting.redPoly, hRred, Polynomial.map_comp, Polynomial.map_map, hRF,
      ← Polynomial.map_map]
    have hW0r' : W0.map RS.red = D.W := hW0r
    rw [hW0r', inseparableImage]
    congr 1
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_sub, PowerSeries.map_C]
    have h1 : PowerSeries.map RS.red (TrO γ) = Dt.conj φ (RS.red γ) :=
      RingHom.congr_fun hRF γ
    rw [h1, hγred]
    rfl
  · rw [RootSetting.nuKO, RootSetting.nuK, hRincl, hRcen, hRR]
    refine le_trans haW (insepStep_gauss_image RS T TrO hT0 hcomp' RSt.nuLow tK L hLt hRlow hest
      γ (S.maxWeight - 3 * sc.Xs - P.deltaLow) hγ (by rw [hR]; linarith) W0)
  · refine le_trans D.Ord_ge ?_
    refine insepStep_ord_image RS.ord RSt.ord o' hRord (Dt.conj φ) (fun g l s hs => ?_) _ ?_ D.W
    · rw [hord] at hs ⊢
      exact hordF g l s hs
    · have h1 := (hRord (inseparableShift Dt φ pr.c0 c1) 1).2 fun l => ?_
      · exact_mod_cast h1
      · rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp only [inseparableShift, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            hconst, PowerSeries.constantCoeff_C, sub_self, AddValuation.map_zero]
          exact le_top
        · rw [inseparableShift, map_sub, PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl),
            sub_zero, hord]
          have h2 := hordF (c1 - pr.c0) l 1 (tauFormula_ord_one_le _ (by
            simp [hc1, pr.constantCoeff_c0]))
          exact h2
  · exact hW0m.map _
  · rw [hW0m.natDegree_map, hW0d]
  · rw [RootSetting.redPoly, hRred, Polynomial.map_map]
    have h1 : (PowerSeries.map RS.red).comp (PowerSeries.C (R := MvPowerSeries (Fin (n + 1))
        (PowerSeries S.k))) = PowerSeries.C.comp RS.red :=
      RingHom.ext fun g => PowerSeries.map_C _ _
    rw [h1, ← Polynomial.map_map]
    have hW0r' : W0.map RS.red = D.W := hW0r
    rw [hW0r']
  · rw [RootSetting.nuKO, RootSetting.nuK, hRincl, hRcen, hRR]
    refine le_trans haW ?_
    have h1 : (W0.map PowerSeries.C).map (PowerSeries.map RS.incl) =
        (W0.map RS.incl).map PowerSeries.C := by
      rw [Polynomial.map_map, Polynomial.map_map,
        show (PowerSeries.map RS.incl).comp (PowerSeries.C (R := MvPowerSeries (Fin (n + 1))
          (PowerSeries S.k))) = PowerSeries.C.comp RS.incl from
          RingHom.ext fun g => PowerSeries.map_C _ _]
    refine le_trans (tauGauss_rootGaussValue_le_map
      (PowerSeries.C (R := MvPowerSeries (Fin (n + 1)) S.K')) RS.nuLow RSt.nuLow (fun g => ?_)
      RS.centre RS.R (W0.map RS.incl))
      (le_of_eq (congrArg (rootGaussValue RSt.nuLow (PowerSeries.C RS.centre) RS.R) h1.symm))
    refine insepStep_le_of_forall_coe fun a ha => (hRlow _ a).2 fun l => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using ha
    · rw [PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl), AddValuation.map_zero]
      exact le_top
  · refine le_trans D.Ord_ge ?_
    have h1 := insepStep_ord_image RS.ord RSt.ord o' hRord PowerSeries.C (fun g l s hs => ?_) 0
      (by rw [AddValuation.map_zero]; exact le_top) D.W
    · simpa [RootSetting.Ord] using h1
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · simpa using hs
      · rw [PowerSeries.coeff_C, if_neg (Nat.pos_iff_ne_zero.1 hl), AddValuation.map_zero]
        exact le_top

theorem WeierstrassData.exists_tauSetting (h : HypZ P sc pr ep0) (D : WeierstrassData P sc pr ep0)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (c1 : MvPowerSeries (Fin (n + 1)) S.k) (hc1 : constantCoeff c1 = 0)
    (hT1 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1))
    (hT2 : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0))
    (Dt : TauDerivation S.k (Fin (n + 1)) (P.vZ (P.zPrime ep0)).w) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o) :
    ∃ RSt, D.IsTauSetting RSt (Dt.shift + inseparableZeta P sc)
      (inseparableImage Dt φ pr.c0 c1 D.W) := by
  obtain ⟨T, TrO, tK, o', L, hT0, hcomp, hTred, hTest, htK, ho', hL0, hLt, hslack, hweight,
    hordF⟩ := insepStep_exists_translation h φ hφ Dt o hDt
  obtain ⟨γ, hγred, hγ⟩ := insepStep_exists_gamma (ep0 := ep0) (pr := pr) h.weights_pos c1 hc1 hT1
  exact insepStep_tauSetting_of h D φ c1 hc1 Dt T TrO tK o' L hT0 hcomp hTred hTest htK ho' hL0 hLt
    hslack hweight hordF γ hγred hγ
end ProjectedData

end LimitLemma

end LargeCharacteristic
