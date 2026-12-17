import Mathlib
import Foliation.CodimOne.ClosedForms.InvolutiveModuleStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

section PS

variable {K : Type u} [Field K] {σ : Type v}

theorem mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero (f : MvPowerSeries σ K) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem mvPowerSeries_mem_maximalIdeal_pow_of_coeff_eq_zero [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K)
    (hf : ∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_X]; exact mem_pow_span_X_of_coeff_eq_zero N f hf

theorem mvPowerSeries_coeff_eq_zero_of_mem_maximalIdeal_pow_of_degree_lt (N : ℕ) : ∀ (f : MvPowerSeries σ K),
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N → ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = 0 := by
  classical
  induction N with
  | zero => intro f _ e he; omega
  | succ N ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb e he
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 0
      · rw [h1, coeff_zero_eq_constantCoeff_apply, (Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero a).1 ha, MulZeroClass.zero_mul]
      · have h1' : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
        have h2 : p.2.degree < N := by
          have := congrArg Finsupp.degree hp
          rw [map_add] at this
          omega
        rw [ih b hb p.2 h2, MulZeroClass.mul_zero]
    · intro x y hx hy e he
      rw [map_add, hx e he, hy e he, add_zero]

theorem mvPowerSeries_exists_limit_of_sub_mem_maximalIdeal_pow [Fintype σ] (a : ℕ → MvPowerSeries σ K)
    (ha : ∀ k, a (k + 1) - a k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k) :
    ∃ z : MvPowerSeries σ K, ∀ k, z - a k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k := by
  have hmono : ∀ l k, l ≤ k → a k - a l ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ l := by
    intro l k hlk
    induction k, hlk using Nat.le_induction with
    | base => simp
    | succ k hlk ih =>
      have : a (k + 1) - a l = (a (k + 1) - a k) + (a k - a l) := by ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right hlk (ha k)) ih
  obtain ⟨z, hz⟩ : ∃ z : MvPowerSeries σ K, ∀ e, coeff e z = coeff e (a (e.degree + 1)) :=
    ⟨fun e => coeff e (a (e.degree + 1)), fun e => rfl⟩
  refine ⟨z, fun k => ?_⟩
  apply Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_pow_of_coeff_eq_zero
  intro e he
  have h := Foliation.CodimOne.ClosedForms.mvPowerSeries_coeff_eq_zero_of_mem_maximalIdeal_pow_of_degree_lt _ _ (hmono (e.degree + 1) k (by omega)) e (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, hz, h, sub_self]

theorem mvPowerSeries_finiteDimensional_quotient_maximalIdeal_pow [Fintype σ] (n : ℕ) :
    FiniteDimensional K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) := by
  classical
  set s := (Finsupp.finite_of_degree_lt (σ := σ) n).toFinset with hs
  set P := IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n
  refine Module.finite_def.2 ⟨s.image (fun x => Submodule.Quotient.mk (p := P) (monomial x (1 : K))), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective P y
  have hmem : f - ∑ x ∈ s, monomial x (coeff x f) ∈ P := by
    apply Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_pow_of_coeff_eq_zero
    intro e he
    have hes : e ∈ s := by rw [hs, Set.Finite.mem_toFinset]; exact he
    rw [map_sub, map_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq s e, if_pos hes, sub_self]
  have heq : (Submodule.Quotient.mk f : MvPowerSeries σ K ⧸ P) =
      Submodule.Quotient.mk (∑ x ∈ s, monomial x (coeff x f)) :=
    (Submodule.Quotient.eq P).2 hmem
  rw [heq, ← Submodule.mkQ_apply, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  have : (monomial x (coeff x f) : MvPowerSeries σ K) = coeff x f • monomial x (1 : K) := by
    rw [← map_smul, smul_eq_mul, _root_.mul_one]
  rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by
    rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩))

end PS

section Der

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem derivation_eq_sum_apply_X_smul_pderiv [DecidableEq σ] (D : 𝓓) : D = ∑ j, D (X j) • MvPowerSeries.pderiv (R := K) j := by
  have := derivation_eq_zero_of_X (D - ∑ j, D (X j) • MvPowerSeries.pderiv (R := K) j)
    (fun i => by rw [Derivation.sub_apply, sum_smul_pderiv_X, sub_self])
  exact sub_eq_zero.mp this

instance instModuleFiniteMvPowerSeriesDerivation : Module.Finite 𝓡 𝓓 := by
  classical
  refine ⟨⟨Finset.univ.image (fun j => (MvPowerSeries.pderiv (R := K) j : 𝓓)), ?_⟩⟩
  rw [eq_top_iff]
  intro D _
  rw [Foliation.CodimOne.ClosedForms.derivation_eq_sum_apply_X_smul_pderiv D]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp

theorem finiteDimensional_quotient_maximalIdeal_pow_smul_top (M : Type w) [AddCommGroup M] [Module 𝓡 M] [Module.Finite 𝓡 M] [Module K M]
    [IsScalarTower K 𝓡 M] (n : ℕ) : FiniteDimensional K (M ⧸ (𝔪 ^ n • ⊤ : Submodule 𝓡 M)) := by
  haveI := Foliation.CodimOne.ClosedForms.mvPowerSeries_finiteDimensional_quotient_maximalIdeal_pow (K := K) (σ := σ) n
  exact Module.Finite.trans (𝓡 ⧸ 𝔪 ^ n) _

theorem eq_zero_of_forall_mem_maximalIdeal_pow_smul_top {M : Type w} [AddCommGroup M] [Module 𝓡 M] [Module.Finite 𝓡 M]
    (x : M) (hx : ∀ n : ℕ, x ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 M)) : x = 0 := by
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) 𝔪 (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : x ∈ ⨅ i : ℕ, (𝔪 ^ i • ⊤ : Submodule 𝓡 M) := Submodule.mem_iInf _ |>.2 hx
  rw [h] at this
  simpa using this

theorem isAdicClosed_restrictScalars_of_moduleFinite {M : Type w} [AddCommGroup M] [Module 𝓡 M] [Module.Finite 𝓡 M] [Module K M]
    [IsScalarTower K 𝓡 M] (P : Submodule 𝓡 M) : Foliation.CodimOne.ClosedForms.IsAdicClosed K σ (P.restrictScalars K) := by
  intro f hf
  rw [Submodule.restrictScalars_mem]
  have key : ∀ n : ℕ, P.mkQ f ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 (M ⧸ P)) := by
    intro n
    obtain ⟨g, hg, hfg⟩ := hf n
    rw [Submodule.restrictScalars_mem] at hg
    have h1 : P.mkQ (f - g) ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 M).map P.mkQ := Submodule.mem_map_of_mem hfg
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at h1
    have hg0 : P.mkQ g = 0 := (Submodule.Quotient.mk_eq_zero P).2 hg
    rwa [map_sub, hg0, sub_zero] at h1
  have := Foliation.CodimOne.ClosedForms.eq_zero_of_forall_mem_maximalIdeal_pow_smul_top (P.mkQ f) key
  exact (Submodule.Quotient.mk_eq_zero P).1 this

theorem exists_pow_mem_pow_smul_of_mem_pow_smul_top {M : Type w} [AddCommGroup M] [Module 𝓡 M] [Module.Finite 𝓡 M] (N : Submodule 𝓡 M) (n : ℕ) :
    ∃ k : ℕ, ∀ x ∈ N, x ∈ (𝔪 ^ k • ⊤ : Submodule 𝓡 M) → x ∈ 𝔪 ^ n • N := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 N
  refine ⟨n + c, fun x hxN hx => ?_⟩
  have : x ∈ 𝔪 ^ (n + c) • ⊤ ⊓ N := ⟨hx, hxN⟩
  rw [hc (n + c) (by omega), Nat.add_sub_cancel] at this
  exact Submodule.smul_mono le_rfl inf_le_right this

theorem derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal (D : 𝓓) (hD : ∀ f ∈ 𝔪, D f ∈ 𝔪) (n : ℕ) : ∀ f ∈ 𝔪 ^ n, D f ∈ 𝔪 ^ n := by
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf ⊢
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_mul ha (hD b hb)) ?_
      rw [mul_comm b]; exact Ideal.mul_mem_mul (ih a ha) hb
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

theorem derivation_lie_smul_eq_apply_smul_add (D Y : 𝓓) (a : 𝓡) : ⁅D, a • Y⁆ = D a • Y + a • ⁅D, Y⁆ := by
  refine Derivation.ext fun f => ?_
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem lie_mem_maximalIdeal_pow_smul_of_involutive (TT : Submodule 𝓡 𝓓) (hinv : ∀ D ∈ TT, ∀ E ∈ TT, ⁅D, E⁆ ∈ TT) (X₀ : 𝓓) (hX : X₀ ∈ TT)
    (hXm : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪) (n : ℕ) (Y : 𝓓) (hY : Y ∈ 𝔪 ^ n • TT) : ⁅X₀, Y⁆ ∈ 𝔪 ^ n • TT := by
  refine Submodule.smul_induction_on hY ?_ ?_
  · intro r hr Y' hY'
    rw [Foliation.CodimOne.ClosedForms.derivation_lie_smul_eq_apply_smul_add]
    exact add_mem (Submodule.smul_mem_smul (Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal X₀ hXm n r hr) hY')
      (Submodule.smul_mem_smul hr (hinv X₀ hX Y' hY'))
  · intro x y hx hy
    rw [lie_add]; exact add_mem hx hy

section Basis

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}
  {ι : Type*} [Fintype ι] {b : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}

theorem mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule (hb : Foliation.CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K TT b) (I : Ideal 𝓡) (Y : 𝓓) :
    Y ∈ I • TT ↔ ∃ c : ι → 𝓡, (∀ k, c k ∈ I) ∧ Y = ∑ k, c k • b k := by
  constructor
  · intro hY
    refine Submodule.smul_induction_on hY ?_ ?_
    · intro r hr Y' hY'
      obtain ⟨c, hc, -⟩ := hb.2 Y' hY'
      refine ⟨fun k => r * c k, fun k => Ideal.mul_mem_right _ _ hr, ?_⟩
      rw [hc, Finset.smul_sum]
      simp only [smul_smul]
    · rintro x y ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      refine ⟨c + c', fun k => add_mem (hc k) (hc' k), ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hc k) (hb.1 k)

theorem sum_smul_mem_of_isBasisOfDerivationSubmodule (hb : Foliation.CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K TT b) (c : ι → 𝓡) : ∑ k, c k • b k ∈ TT :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb.1 k)

theorem coeff_mem_of_sum_smul_mem_ideal_smul (hb : Foliation.CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K TT b) (I : Ideal 𝓡) (c : ι → 𝓡)
    (h : ∑ k, c k • b k ∈ I • TT) : ∀ k, c k ∈ I := by
  obtain ⟨c', hc', he⟩ := (Foliation.CodimOne.ClosedForms.mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule hb I _).1 h
  have := (hb.2 _ (Foliation.CodimOne.ClosedForms.sum_smul_mem_of_isBasisOfDerivationSubmodule hb c)).unique rfl he
  rw [this]; exact hc'

theorem exists_limit_mem_of_sub_mem_maximalIdeal_pow_smul (hb : Foliation.CodimOne.ClosedForms.IsBasisOfDerivationSubmodule K TT b) (y : ℕ → 𝓓) (hy : ∀ n, y n ∈ TT)
    (hd : ∀ n, y (n + 1) - y n ∈ 𝔪 ^ n • TT) : ∃ Y ∈ TT, ∀ n, Y - y n ∈ 𝔪 ^ n • TT := by
  choose c hc _ using fun n => hb.2 (y n) (hy n)
  have hdc : ∀ n k, c (n + 1) k - c n k ∈ 𝔪 ^ n := by
    intro n
    apply Foliation.CodimOne.ClosedForms.coeff_mem_of_sum_smul_mem_ideal_smul hb
    have := hd n
    rwa [hc (n + 1), hc n, ← Finset.sum_sub_distrib, ← funext fun k => sub_smul (c (n + 1) k) (c n k) (b k)] at this
  choose z hz using fun k => Foliation.CodimOne.ClosedForms.mvPowerSeries_exists_limit_of_sub_mem_maximalIdeal_pow (fun n => c n k) (fun n => hdc n k)
  refine ⟨∑ k, z k • b k, Foliation.CodimOne.ClosedForms.sum_smul_mem_of_isBasisOfDerivationSubmodule hb z, fun n => ?_⟩
  rw [hc n, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  exact (Foliation.CodimOne.ClosedForms.mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule hb _ _).2 ⟨fun k => z k - c n k, fun k => hz k n, rfl⟩

theorem maximalIdeal_pow_smul_le_pow_smul_top (n : ℕ) : (𝔪 ^ n • TT : Submodule 𝓡 𝓓) ≤ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓) :=
  Submodule.smul_mono le_rfl le_top

theorem eq_zero_of_forall_mem_maximalIdeal_pow_smul (Y : 𝓓) (hY : ∀ n : ℕ, Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) : Y = 0 :=
  Foliation.CodimOne.ClosedForms.eq_zero_of_forall_mem_maximalIdeal_pow_smul_top Y fun n => Foliation.CodimOne.ClosedForms.maximalIdeal_pow_smul_le_pow_smul_top n (hY n)

end Basis

end Der

end Foliation.CodimOne.ClosedForms
