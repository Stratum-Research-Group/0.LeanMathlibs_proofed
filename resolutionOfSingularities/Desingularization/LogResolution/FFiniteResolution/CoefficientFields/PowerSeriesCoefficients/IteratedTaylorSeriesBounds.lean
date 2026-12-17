import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.AdditivePolynomials.AdditivePowerSeries
open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitBoundedAtRadius

open PowerSeries

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

attribute [local instance] Desingularization.LogResolution.AnalyticFrames.AdditiveSpan.charP_powerSeries

theorem coeff_pow_charP (f : PowerSeries K) (k : ℕ) :
    coeff k (f ^ p) = if p ∣ k then coeff (k / p) f ^ p else 0 := by
  simpa using Desingularization.LogResolution.AnalyticFrames.AdditiveSpan.coeff_pow_prime_pow p f 1 k

private theorem mem_range_map_subtype_iff (S : Subring K) (f : PowerSeries K) :
    f ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, coeff n f ∈ S := by
  constructor
  · rintro ⟨g, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (coeff n g).2
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨coeff n f, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

theorem powerSeriesCoeff_mem_of_pSpans (θ : K →+* PowerSeries K) (hc : ∀ g, powerSeriesCoeff θ 0 g = g) (S : Subring K) {N : ℕ} (τ : Fin N → K)
    (hτ : ∀ i m, powerSeriesCoeff θ m (τ i) ∈ S)
    (hspan : ∀ g ∈ S, ∃ a : (Fin N → Fin p) → K, (∀ I, a I ∈ S) ∧ g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p) :
    ∀ m, ∀ g ∈ S, powerSeriesCoeff θ m g ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hg
  obtain ⟨a, haS, rfl⟩ := hspan g hg
  have hmon : ∀ I : Fin N → Fin p, θ (∏ i, τ i ^ (I i : ℕ)) ∈ (PowerSeries.map S.subtype).range := by
    intro I
    rw [map_prod]
    refine Subring.prod_mem _ fun i _ => ?_
    rw [map_pow]
    refine Subring.pow_mem _ ?_ _
    rw [mem_range_map_subtype_iff]
    exact hτ i
  unfold powerSeriesCoeff
  rw [map_sum, map_sum]
  refine Subring.sum_mem _ fun I _ => ?_
  rw [map_mul, map_pow, coeff_mul]
  refine Subring.sum_mem _ fun x hxm => Subring.mul_mem _ ((mem_range_map_subtype_iff S _).1 (hmon I) _) ?_
  rw [coeff_pow_charP]
  split_ifs with hd
  · refine Subring.pow_mem _ ?_ _
    by_cases hlt : x.2 / p < m
    · exact ih _ hlt _ (haS I)
    · have hx2 : x.2 ≤ m := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hxm
        omega
      have hle : x.2 / p ≤ x.2 := Nat.div_le_self _ _
      have heq : x.2 / p = x.2 := by omega
      have hz : x.2 = 0 := by
        by_contra hne
        have : x.2 / p < x.2 := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (Fact.out : p.Prime).one_lt
        omega
      rw [hz, Nat.zero_div]
      have := hc (a I)
      unfold powerSeriesCoeff at this
      rw [this]
      exact haS I
  · exact Subring.zero_mem _

section
variable (v : Valuation K ℝ≥0) (ρ σ : ℝ≥0)

def IsUnitBoundedAtRadius (f : PowerSeries K) : Prop :=
  (∀ n, v (coeff n f) * ρ ^ n ≤ 1) ∧ ∀ n, 0 < n → v (coeff n f) * ρ ^ n ≤ σ

variable {v ρ σ}

theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → K) (r B : ℝ≥0) (h : ∀ i ∈ s, v (f i) * r ≤ B) :
    v (∑ i ∈ s, f i) * r ≤ B := by
  by_cases hr : r = 0
  · simp [hr]
  · have hr' : 0 < r := pos_iff_ne_zero.2 hr
    have : v (∑ i ∈ s, f i) ≤ B / r := v.map_sum_le fun i hi => (le_div_iff₀ hr').2 (h i hi)
    exact (le_div_iff₀ hr').1 this

theorem isUnitBoundedAtRadius_one (_hσ : σ ≤ 1) : IsUnitBoundedAtRadius v ρ σ 1 := by
  constructor
  · intro n
    rw [coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · intro n hn
    rw [coeff_one, if_neg (by omega)]
    simp

theorem isUnitBoundedAtRadius_mul {f g : PowerSeries K} (hσ : σ ≤ 1) (hf : IsUnitBoundedAtRadius v ρ σ f) (hg : IsUnitBoundedAtRadius v ρ σ g) :
    IsUnitBoundedAtRadius v ρ σ (f * g) := by
  constructor
  · intro n
    rw [coeff_mul]
    refine valuation_sum_mul_le _ _ _ _ fun x hx => ?_
    rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), map_mul, pow_add]
    calc v (coeff x.1 f) * v (coeff x.2 g) * (ρ ^ x.1 * ρ ^ x.2)
        = (v (coeff x.1 f) * ρ ^ x.1) * (v (coeff x.2 g) * ρ ^ x.2) := by ring
      _ ≤ 1 * 1 := mul_le_mul' (hf.1 _) (hg.1 _)
      _ = 1 := one_mul 1
  · intro n hn
    rw [coeff_mul]
    refine valuation_sum_mul_le _ _ _ _ fun x hx => ?_
    have hxn := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hxn, map_mul, pow_add]
    have e : v (coeff x.1 f) * v (coeff x.2 g) * (ρ ^ x.1 * ρ ^ x.2)
        = (v (coeff x.1 f) * ρ ^ x.1) * (v (coeff x.2 g) * ρ ^ x.2) := by ring
    rw [e]
    rcases Nat.eq_zero_or_pos x.1 with h1 | h1
    · have h2 : 0 < x.2 := by omega
      calc _ ≤ 1 * σ := mul_le_mul' (hf.1 _) (hg.2 _ h2)
        _ = σ := one_mul σ
    · calc _ ≤ σ * 1 := mul_le_mul' (hf.2 _ h1) (hg.1 _)
        _ = σ := mul_one σ

theorem isUnitBoundedAtRadius_pow {f : PowerSeries K} (hσ : σ ≤ 1) (hf : IsUnitBoundedAtRadius v ρ σ f) (n : ℕ) : IsUnitBoundedAtRadius v ρ σ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitBoundedAtRadius_one hσ
  | succ n ih => rw [pow_succ]; exact isUnitBoundedAtRadius_mul hσ ih hf

theorem isUnitBoundedAtRadius_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K) (hσ : σ ≤ 1) (hf : ∀ i ∈ s, IsUnitBoundedAtRadius v ρ σ (f i)) :
    IsUnitBoundedAtRadius v ρ σ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitBoundedAtRadius_one hσ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitBoundedAtRadius_mul hσ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable (σ) in
theorem powerSeriesCoeff_mul_pow_le_of_pSpans (θ : K →+* PowerSeries K) (hc : ∀ g, powerSeriesCoeff θ 0 g = g) (S : Subring K) (hS1 : ∀ a ∈ S, v a ≤ 1)
    {e : ℕ} (s : Fin e → K) (hsS : ∀ k, s k ∈ S)
    (hspan : ∀ g ∈ S, ∃ a : (Fin e → Fin p) → K, (∀ I, a I ∈ S) ∧ g = ∑ I, (∏ i, s i ^ (I i : ℕ)) * a I ^ p)
    (hσ : σ ≤ 1) (hs : ∀ k m, 0 < m → v (powerSeriesCoeff θ m (s k)) * ρ ^ m ≤ σ) :
    ∀ m, 0 < m → ∀ a ∈ S, v (powerSeriesCoeff θ m a) * ρ ^ m ≤ σ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm g hg
  obtain ⟨a, haS, rfl⟩ := hspan g hg
  have hgood : ∀ k, IsUnitBoundedAtRadius v ρ σ (θ (s k)) := by
    intro k
    refine ⟨fun n => ?_, fun n hn => hs k n hn⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := hc (s k)
      unfold powerSeriesCoeff at this
      rw [this, pow_zero, mul_one]
      exact hS1 _ (hsS k)
    · exact (hs k n h).trans hσ
  have hmon : ∀ I : Fin e → Fin p, IsUnitBoundedAtRadius v ρ σ (θ (∏ i, s i ^ (I i : ℕ))) := by
    intro I
    rw [map_prod]
    exact isUnitBoundedAtRadius_prod _ _ hσ fun i _ => by rw [map_pow]; exact isUnitBoundedAtRadius_pow hσ (hgood i) _
  unfold powerSeriesCoeff
  rw [map_sum, map_sum]
  refine valuation_sum_mul_le _ _ _ _ fun I _ => ?_
  rw [map_mul, map_pow, coeff_mul]
  refine valuation_sum_mul_le _ _ _ _ fun x hx => ?_
  have hxn := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hxn, map_mul, pow_add]
  have e : v (coeff x.1 (θ (∏ i, s i ^ (I i : ℕ)))) * v (coeff x.2 (θ (a I) ^ p)) * (ρ ^ x.1 * ρ ^ x.2)
      = (v (coeff x.1 (θ (∏ i, s i ^ (I i : ℕ)))) * ρ ^ x.1) * (v (coeff x.2 (θ (a I) ^ p)) * ρ ^ x.2) := by
    ring
  rw [e]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · have h1 : 0 < x.1 := by omega
    have hb : v (coeff x.2 (θ (a I) ^ p)) * ρ ^ x.2 ≤ 1 := by
      rw [h2, coeff_pow_charP, if_pos (dvd_zero p), Nat.zero_div, pow_zero, mul_one, map_pow]
      have := hc (a I)
      unfold powerSeriesCoeff at this
      rw [this]
      exact pow_le_one' (hS1 _ (haS I)) _
    calc _ ≤ σ * 1 := mul_le_mul' ((hmon I).2 _ h1) hb
      _ = σ := mul_one σ
  · rw [coeff_pow_charP]
    split_ifs with hd
    · obtain ⟨q, hq⟩ := hd
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hqd : x.2 / p = q := by rw [hq]; exact Nat.mul_div_cancel_left q hp0
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [hq, h, mul_zero] at h2; omega
        · exact h
      have hqm : q < m := by
        have : q < x.2 := by rw [hq]; exact lt_mul_left hq0 (Fact.out : p.Prime).one_lt
        omega
      have hih := ih q hqm hq0 (a I) (haS I)
      unfold powerSeriesCoeff at hih
      rw [hqd, map_pow, hq, pow_mul', ← mul_pow]
      have hσp : σ ^ p ≤ σ := pow_le_of_le_one zero_le' hσ (Fact.out : p.Prime).ne_zero
      have : (v (coeff q (θ (a I))) * ρ ^ q) ^ p ≤ σ := (pow_le_pow_left₀ zero_le' hih p).trans hσp
      calc _ ≤ 1 * σ := mul_le_mul' ((hmon I).1 _) this
        _ = σ := one_mul σ
    · simp

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitBoundedAtRadius

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UniformRadiusMargin

theorem exists_lt_one_uniform_bound {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0) (Λ : ℝ≥0)
    (h1 : ∀ k m, 0 < m → f k m * Λ ^ m < 1) (h0 : ∀ k, Tendsto (fun m => f k m * Λ ^ m) atTop (nhds 0)) :
    ∃ q : ℝ≥0, q < 1 ∧ ∀ k m, 0 < m → f k m * Λ ^ m ≤ q := by
  classical
  have hM : ∀ k, ∃ M, ∀ m ≥ M, f k m * Λ ^ m < 1 / 2 := fun k =>
    eventually_atTop.1 ((h0 k).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2)))
  choose M hM using hM
  let qk : ι → ℝ≥0 := fun k => max (1 / 2) ((Finset.Icc 1 (M k)).sup fun m => f k m * Λ ^ m)
  refine ⟨Finset.univ.sup qk, ?_, ?_⟩
  · rw [Finset.sup_lt_iff (by norm_num)]
    intro k _
    refine max_lt (by norm_num) ?_
    rw [Finset.sup_lt_iff (by norm_num)]
    intro m hm
    exact h1 k m (by simp at hm; omega)
  · intro k m hm
    refine le_trans ?_ (Finset.le_sup (f := qk) (Finset.mem_univ k))
    by_cases hmM : m ≤ M k
    · exact le_max_of_le_right (Finset.le_sup (f := fun m => f k m * Λ ^ m) (by simp; omega))
    · exact le_max_of_le_left (hM k m (by omega)).le

theorem exists_larger_radius_uniform_margin {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0) (Λ Λ' C : ℝ≥0) (hΛ0 : 0 < Λ) (hΛ : Λ < Λ')
    (h1 : ∀ k m, 0 < m → f k m * Λ ^ m < 1) (h0 : ∀ k, Tendsto (fun m => f k m * Λ ^ m) atTop (nhds 0))
    (hC : ∀ k m, f k m * Λ' ^ m ≤ C) :
    ∃ Λ'' σ : ℝ≥0, Λ < Λ'' ∧ Λ'' ≤ Λ' ∧ σ < 1 ∧ ∀ k m, 0 < m → f k m * Λ'' ^ m ≤ σ := by
  obtain ⟨q, hq1, hq⟩ := exists_lt_one_uniform_bound f Λ h1 h0
  have ht : Tendsto (fun n : ℕ => q ^ n * C) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le' hq1).mul_const C
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1)))
  have hn1 : (n + 1 : ℕ) ≠ 0 := by omega
  set r : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  refine ⟨(Λ ^ n * Λ') ^ r, (q ^ n * C) ^ r, ?_, ?_, ?_, ?_⟩
  · rw [← pow_lt_pow_iff_left₀ zero_le' zero_le' hn1, NNReal.rpow_inv_natCast_pow _ hn1, pow_succ]
    exact mul_lt_mul_of_pos_left hΛ (pow_pos hΛ0 n)
  · rw [← pow_le_pow_iff_left₀ zero_le' zero_le' hn1, NNReal.rpow_inv_natCast_pow _ hn1, pow_succ]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le' hΛ.le n) le_rfl
  · rw [← pow_lt_pow_iff_left₀ zero_le' zero_le' hn1, NNReal.rpow_inv_natCast_pow _ hn1, one_pow]
    exact hn n le_rfl
  · intro k m hm
    rw [← pow_le_pow_iff_left₀ zero_le' zero_le' hn1, NNReal.rpow_inv_natCast_pow _ hn1, mul_pow,
      ← pow_mul, mul_comm m, pow_mul, NNReal.rpow_inv_natCast_pow _ hn1]
    calc f k m ^ (n + 1) * (Λ ^ n * Λ') ^ m = (f k m * Λ ^ m) ^ n * (f k m * Λ' ^ m) := by ring
      _ ≤ q ^ n * C := mul_le_mul' (pow_le_pow_left₀ zero_le' (hq k m hm) n) (hC k m)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UniformRadiusMargin

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisComponents

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {k F : Type u} [Field k] [Field F] [Algebra k F] [CharP k p] [CharP F p]

theorem hasPBasisComponentsIn_one {N : ℕ} (τ : Fin N → F) (A : Subalgebra k F) (hτA : ∀ i, τ i ∈ A) : HasPBasisComponentsIn p τ A 1 := by
  have := hasPBasisComponentsIn_prod_pow (p := p) τ A hτA (fun _ => 0)
  simpa using this

theorem hasPBasisComponentsIn_pow {N : ℕ} (τ : Fin N → F) (A : Subalgebra k F) (hτA : ∀ i, τ i ∈ A) {x : F}
    (hx : HasPBasisComponentsIn p τ A x) (n : ℕ) : HasPBasisComponentsIn p τ A (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasPBasisComponentsIn_one τ A hτA
  | succ n ih => rw [pow_succ]; exact hasPBasisComponentsIn_mul τ A hτA ih hx

theorem hasPBasisComponentsIn_prod {N : ℕ} (τ : Fin N → F) (A : Subalgebra k F) (hτA : ∀ i, τ i ∈ A) {ι : Type*} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, HasPBasisComponentsIn p τ A (f i)) : HasPBasisComponentsIn p τ A (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasPBasisComponentsIn_one τ A hτA
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasPBasisComponentsIn_mul τ A hτA (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_fg_subalgebra_pSpansWithin (hk : IsFrobeniusFinite p k) (hfin : Algebra.EssFiniteType k F) {N : ℕ} (τ : Fin N → F)
    (hτ : IsPBasis p τ) (Cθ : Finset F) :
    ∃ A : Subalgebra k F, A.FG ∧ (∀ i, τ i ∈ A) ∧ (∀ x ∈ Cθ, x ∈ A) ∧ PSpansWithin p (A : Set F) τ ∧
      ∀ g : F, ∃ a ∈ A, ∃ h ∈ A, g = a / h := by
  classical
  obtain ⟨sL, hloc⟩ := hfin.cond
  set B0 := Algebra.adjoin k (sL : Set F)
  have frac0 : ∀ x : F, ∃ a u : F, a ∈ B0 ∧ u ∈ B0 ∧ u ≠ 0 ∧ x = a / u := by
    intro x
    have := hloc
    obtain ⟨⟨a, u⟩, hx⟩ := IsLocalization.surj ((IsUnit.submonoid F).comap (algebraMap B0 F)) x
    have hu : IsUnit (algebraMap B0 F (u : B0)) := u.2
    refine ⟨(a : F), ((u : B0) : F), a.2, (u : B0).2, hu.ne_zero, ?_⟩
    exact (eq_div_iff hu.ne_zero).2 hx
  obtain ⟨e, s, hs⟩ := ((hasUniquePDegreeOfFrobeniusFinite.{u} p) k hk).1
  let G0 : Finset F := sL ∪ Cθ ∪ Finset.univ.image τ ∪ Finset.univ.image (fun j => algebraMap k F (s j))
  have comp : ∀ g : F, ∃ a : (Fin N → Fin p) → F, g = ∑ I, pMonomial p τ I * a I ^ p := fun g => (hτ g).exists
  choose cp hcp using comp
  choose num den hnum hden hden0 hnd using fun g I => frac0 (cp g I)
  let D : Finset F := G0.biUnion fun g => Finset.univ.image fun I => (den g I)⁻¹
  let A := Algebra.adjoin k ((G0 ∪ D : Finset F) : Set F)
  have hG0A : ∀ g ∈ G0, g ∈ A := fun g hg =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ hg))
  have hDA : ∀ I g, g ∈ G0 → (den g I)⁻¹ ∈ A := fun I g hg =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨I, Finset.mem_univ _, rfl⟩⟩)))
  have hB0A : B0 ≤ A := Algebra.adjoin_mono (fun x hx => Finset.mem_coe.2
    (Finset.mem_union_left _ (by simp only [G0, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hx)))))
  have hτA : ∀ i, τ i ∈ A := fun i => hG0A _ (by simp [G0])
  have hB0G : B0 ≤ Algebra.adjoin k (G0 : Set F) := Algebra.adjoin_mono (fun x hx => by
    simp only [G0, Finset.coe_union, Set.mem_union]; exact Or.inl (Or.inl (Or.inl hx)))
  have H1 : ∀ g ∈ G0, HasPBasisComponentsIn p τ A g := by
    intro g hg
    refine ⟨cp g, fun I => ?_, hcp g⟩
    rw [hnd g I, div_eq_mul_inv]
    exact A.mul_mem (hB0A (hnum g I)) (hDA I g hg)
  have Hk : ∀ c : k, HasPBasisComponentsIn p τ A (algebraMap k F c) := by
    intro c
    obtain ⟨b, hb⟩ := (hs c).exists
    rw [hb, map_sum]
    refine hasPBasisComponentsIn_sum τ A _ _ fun K _ => ?_
    rw [map_mul, map_pow]
    have hmon : HasPBasisComponentsIn p τ A (algebraMap k F (pMonomial p s K)) := by
      unfold pMonomial
      rw [map_prod]
      refine hasPBasisComponentsIn_prod τ A hτA _ _ fun j _ => ?_
      rw [map_pow]
      exact hasPBasisComponentsIn_pow τ A hτA (H1 _ (by simp [G0])) _
    exact hasPBasisComponentsIn_mul_pow τ A hmon (A.algebraMap_mem _)
  have H2 : ∀ x ∈ Algebra.adjoin k (G0 : Set F), HasPBasisComponentsIn p τ A x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact H1 x hx
    | algebraMap c => exact Hk c
    | add x y _ _ hx hy => exact hasPBasisComponentsIn_add τ A hx hy
    | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul τ A hτA hx hy
  have H3 : ∀ I g, g ∈ G0 → HasPBasisComponentsIn p τ A (den g I)⁻¹ := by
    intro I g hg
    have hu := hden0 g I
    have hcomp := hasPBasisComponentsIn_mul_pow τ A (hasPBasisComponentsIn_pow τ A hτA (H2 _ (hB0G (hden g I))) (p - 1)) (hDA I g hg)
    have heq : den g I ^ (p - 1) * (den g I)⁻¹ ^ p = (den g I)⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hu)]
      conv_rhs => rw [← Nat.sub_add_cancel hp.out.one_lt.le, pow_succ]
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hu, mul_one]
    rwa [heq] at hcomp
  refine ⟨A, ⟨G0 ∪ D, rfl⟩, hτA, fun x hx => hG0A x (by simp [G0, hx]), ?_, ?_⟩
  · intro f hf
    have : HasPBasisComponentsIn p τ A f := by
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
        · exact H1 x h
        · obtain ⟨g, hg, hI⟩ := Finset.mem_biUnion.1 h
          obtain ⟨I, _, rfl⟩ := Finset.mem_image.1 hI
          exact H3 I g hg
      | algebraMap c => exact Hk c
      | add x y _ _ hx hy => exact hasPBasisComponentsIn_add τ A hx hy
      | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul τ A hτA hx hy
    exact this
  · intro g
    obtain ⟨a, u, ha, hu, _, rfl⟩ := frac0 g
    exact ⟨a, hB0A ha, u, hB0A hu, rfl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisComponents

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def IteratedTaylorSeriesBoundedAtLargerRadius : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L) → ∀ (θ : L →+* PowerSeries L) (Λ : ℝ≥0), GroundFieldChange.IsConvergentFamily (Desingularization.restrict w L) θ Λ →
    (∀ g, Tendsto (fun m => Desingularization.restrict w L (PowerSeries.coeff m (θ g)) * Λ ^ m) atTop (nhds 0)) →
    ∀ (N : ℕ) (τ : Fin N → L), ThickLocalUniformization.IsPBasis p τ → (∀ i, ∃ M, ∀ m, M < m → PowerSeries.coeff m (θ (τ i)) = 0) →
    ∀ A : Subalgebra κ L, A.FG → (∀ i, τ i ∈ A) → (∀ i m, powerSeriesCoeff θ m (τ i) ∈ A) →
      PBasisAndFrobeniusFiniteness.PSpansWithin p (A : Set L) τ → (∀ g : L, ∃ a ∈ A, ∃ h ∈ A, g = a / h) →
      ∃ Λ' : ℝ≥0, Λ < Λ' ∧ ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, Desingularization.restrict w L (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ' ^ (m + l) ≤ C

variable {p Ω w}

theorem existsStableConvergentModel_of_iteratedTaylorSeriesBounded (hIteratedTaylorBounded : IteratedTaylorSeriesBoundedAtLargerRadius p Ω w) : ExistsStableConvergentModel p Ω w := by
  classical
  intro κ L hκ hL ht θ Λ hfam hconv N τ hτ hpoly
  have hpoly' := hpoly
  choose M hM using hpoly
  let Cθ : Finset L := (Finset.univ : Finset (Fin N)).biUnion fun i =>
    (Finset.range (M i + 1)).image fun m => powerSeriesCoeff θ m (τ i)
  have hκ' : PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p κ := hκ
  obtain ⟨A, hAfg, hτA, hCA, hspan, hfrac⟩ := PBasisComponents.exists_fg_subalgebra_pSpansWithin (p := p) (k := κ) (F := L) hκ' hL.1 τ hτ Cθ
  have hτco : ∀ i m, powerSeriesCoeff θ m (τ i) ∈ A := by
    intro i m
    by_cases hm : m ≤ M i
    · exact hCA _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), rfl⟩⟩)
    · have : powerSeriesCoeff θ m (τ i) = 0 := hM i m (by omega)
      rw [this]
      exact A.zero_mem
  obtain ⟨Λ', hΛ', hB⟩ := hIteratedTaylorBounded κ L hκ hL ht θ Λ hfam hconv N τ hτ hpoly' A hAfg hτA hτco hspan hfrac
  obtain ⟨e, s, hs⟩ := (PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite.{u} p κ hκ').1
  let x : Fin e → L := fun k => algebraMap κ L (s k)
  have hxA : ∀ k, x k ∈ A := fun k => A.algebraMap_mem _
  choose C hC using fun k => hB (x k) (hxA k)
  have hc0 : ∀ g, powerSeriesCoeff θ 0 g = g := hfam.const
  have hv1 : ∀ c : κ, Desingularization.restrict w L (algebraMap κ L c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le'
    · exact (hL.2.1 c h).le
  obtain ⟨Λ'', σ, h1', h2', hσ, hmarg⟩ := UniformRadiusMargin.exists_larger_radius_uniform_margin (ι := Fin e)
    (fun k m => Desingularization.restrict w L (powerSeriesCoeff θ m (x k))) Λ Λ' (Finset.univ.sup C) hfam.pos hΛ'
    (by
      intro k m hm
      by_cases hx0 : x k = 0
      · simp [hx0, powerSeriesCoeff]
      · have hs0 : s k ≠ 0 := fun h => hx0 (by simp [x, h])
        have := hfam.coeff_mul_pow_degree_lt (x k) hx0 m hm
        rw [hL.2.1 (s k) hs0] at this
        exact this)
    (fun k => hconv (x k))
    (by
      intro k m
      have := hC k 0 m
      rw [hc0, add_zero] at this
      exact this.trans (Finset.le_sup (f := C) (Finset.mem_univ k)))
  have hmargS := UnitBoundedAtRadius.powerSeriesCoeff_mul_pow_le_of_pSpans (v := Desingularization.restrict w L) (ρ := Λ'') p σ θ hc0 (algebraMap κ L).range
    (by rintro a ⟨c, rfl⟩; exact hv1 c) x (fun k => ⟨s k, rfl⟩)
    (by
      rintro g ⟨c, rfl⟩
      obtain ⟨b, hb⟩ := (hs c).exists
      refine ⟨fun I => algebraMap κ L (b I), fun I => ⟨b I, rfl⟩, ?_⟩
      rw [hb]
      simp [map_sum, map_prod, PBasisAndFrobeniusFiniteness.pMonomial, x])
    hσ.le hmarg
  refine ⟨Λ'', A, hfam, h1', hAfg, hfrac, ?_, ?_, σ, hσ, ?_⟩
  · intro g hg m
    exact UnitBoundedAtRadius.powerSeriesCoeff_mem_of_pSpans p θ hc0 A.toSubring τ hτco (fun g hg => by
      obtain ⟨a, ha, hga⟩ := hspan g hg
      exact ⟨a, ha, by simpa [PBasisAndFrobeniusFiniteness.pMonomial] using hga⟩) m g hg
  · intro g hg
    obtain ⟨Cg, hCg⟩ := hB g hg
    exact ⟨Cg, fun l m => le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h2' _)) (hCg l m)⟩
  · intro a _ m hm
    exact hmargS m hm _ ⟨a, rfl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

theorem forall_existsStableConvergentModel_of_forall_bounded
    (hIteratedTaylorBounded : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → IteratedTaylorSeriesBoundedAtLargerRadius p Ω w) :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsStableConvergentModel p Ω w :=
  fun Ω _ _ _ w hc => existsStableConvergentModel_of_iteratedTaylorSeriesBounded (hIteratedTaylorBounded Ω w hc)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
