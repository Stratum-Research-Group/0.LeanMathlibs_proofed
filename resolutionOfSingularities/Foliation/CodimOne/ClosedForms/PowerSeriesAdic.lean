import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.SemisimplePartDerivation

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms.PowerSeriesAdic

section Ord

variable {K : Type u} [Field K] {σ : Type v}

open Classical in
noncomputable def divXCofactor (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun m => haveI : Nonempty σ := ⟨i⟩
    if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
      coeff (m + Finsupp.single i 1) f else 0

open Classical in
lemma coeff_divXCofactor (f : MvPowerSeries σ K) (i : σ) (m : σ →₀ ℕ) :
    coeff m (PowerSeriesAdic.divXCofactor f i) = haveI : Nonempty σ := ⟨i⟩
      if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
        coeff (m + Finsupp.single i 1) f else 0 := rfl

lemma eq_sum_X_mul_divXCofactor [Fintype σ] (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * PowerSeriesAdic.divXCofactor f i := by
  classical
  ext n
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, _root_.one_mul, PowerSeriesAdic.coeff_divXCofactor]
  by_cases hn : n = 0
  · subst hn
    have : ∀ i : σ, ¬ Finsupp.single i 1 ≤ (0 : σ →₀ ℕ) := fun i h => by
      have := h i; simp at this
    simp only [this, if_false, Finset.sum_const_zero]
    simpa using hf
  · obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ n.support := Finsupp.support_nonempty_iff.mpr hn
    haveI : Nonempty σ := ⟨i0⟩
    set e := Classical.epsilon (fun j => j ∈ n.support) with he
    have hem : e ∈ n.support := Classical.epsilon_spec ⟨i0, hi0⟩
    have key : ∀ i : σ, (if Finsupp.single i 1 ≤ n then
        (haveI : Nonempty σ := ⟨i⟩
          if Classical.epsilon (fun j => j ∈ (n - Finsupp.single i 1 + Finsupp.single i 1).support) = i then
            coeff (n - Finsupp.single i 1 + Finsupp.single i 1) f else 0) else 0) =
        if e = i then coeff n f else 0 := by
      intro i
      by_cases hle : Finsupp.single i 1 ≤ n
      · rw [if_pos hle, tsub_add_cancel_of_le hle]
      · rw [if_neg hle, if_neg]
        rintro rfl
        apply hle
        intro j
        by_cases hj : j = e
        · subst hj; simp only [Finsupp.single_eq_same]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hem)
        · simp [Finsupp.single_eq_of_ne hj]
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_ite_eq]
    simp

theorem mem_pow_span_X_of_coeff_eq_zero [Fintype σ] (N : ℕ) :
    ∀ f : MvPowerSeries σ K, (∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [PowerSeriesAdic.eq_sum_X_mul_divXCofactor f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ ?_)
    intro m hm
    rw [PowerSeriesAdic.coeff_divXCofactor]
    split_ifs
    · apply hf
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem maximalIdeal_eq_span_X [Fintype σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ K) = Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  apply le_antisymm
  · intro f hf
    have h0 : constantCoeff f = 0 := by
      by_contra h
      exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    simpa using mem_pow_span_X_of_coeff_eq_zero 1 f (fun n hn => by
      have : n = 0 := (Finsupp.degree_eq_zero_iff n).mp (by omega)
      subst this; simpa using h0)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp

theorem mem_maximalIdeal_pow_of_coeff_eq_zero [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K)
    (hf : ∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_X]; exact mem_pow_span_X_of_coeff_eq_zero N f hf

theorem constantCoeff_eq_zero_of_mem_maximalIdeal {f : MvPowerSeries σ K} (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    constantCoeff f = 0 := by
  by_contra h
  exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))

theorem coeff_eq_zero_of_mem_pow (N : ℕ) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N, ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = 0 := by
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
      · rw [h1, coeff_zero_eq_constantCoeff_apply, PowerSeriesAdic.constantCoeff_eq_zero_of_mem_maximalIdeal ha, MulZeroClass.zero_mul]
      · have hd : p.1.degree + p.2.degree = e.degree := by rw [← hp, map_add]
        have : 0 < p.1.degree := by
          rcases Nat.eq_zero_or_pos p.1.degree with h | h
          · exact absurd ((Finsupp.degree_eq_zero_iff _).mp h) h1
          · exact h
        rw [ih b hb p.2 (by omega), MulZeroClass.mul_zero]
    · intro x y hx hy e he
      rw [map_add, hx e he, hy e he, add_zero]

theorem eq_zero_of_forall_mem_pow {f : MvPowerSeries σ K}
    (hf : ∀ n, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) : f = 0 := by
  ext e
  rw [map_zero]
  exact coeff_eq_zero_of_mem_pow (e.degree + 1) f (hf _) e (by omega)

theorem eq_of_forall_sub_mem_pow {f g : MvPowerSeries σ K}
    (hf : ∀ n, f - g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) : f = g :=
  sub_eq_zero.mp (eq_zero_of_forall_mem_pow hf)

end Ord

section Quot

variable {K : Type u} [Field K] {σ : Type v}

noncomputable abbrev mkQuotPow (K : Type u) [Field K] (σ : Type v) (n : ℕ) :
    MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n :=
  ((IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n).mkQ).restrictScalars K

theorem mkQuotPow_apply (n : ℕ) (f : MvPowerSeries σ K) :
    mkQuotPow K σ n f = Submodule.Quotient.mk f := rfl

theorem mkQuotPow_surjective (n : ℕ) : Function.Surjective (mkQuotPow K σ n) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H f => exact ⟨f, rfl⟩

theorem mkQuotPow_eq_iff (n : ℕ) (f g : MvPowerSeries σ K) :
    mkQuotPow K σ n f = mkQuotPow K σ n g ↔ f - g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n :=
  Submodule.Quotient.eq _

theorem finiteDimensional_quot_maximalIdeal_pow [Fintype σ] (n : ℕ) :
    FiniteDimensional K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) := by
  classical
  set T := (Finsupp.finite_of_degree_lt (σ := σ) n).toFinset
  have hspan : ∀ f : MvPowerSeries σ K, mkQuotPow K σ n f ∈
      Submodule.span K (Set.range fun e : T => mkQuotPow K σ n (monomial (e : σ →₀ ℕ) 1)) := by
    intro f
    set g : MvPowerSeries σ K := ∑ e ∈ T, coeff e f • monomial e 1
    have hfg : mkQuotPow K σ n f = mkQuotPow K σ n g := by
      rw [mkQuotPow_eq_iff]
      refine PowerSeriesAdic.mem_maximalIdeal_pow_of_coeff_eq_zero n _ fun x hx => ?_
      have hxT : x ∈ T := by simpa [T] using hx
      rw [map_sub, sub_eq_zero, map_sum]
      simp only [coeff_monomial, smul_eq_mul, map_smul, mul_ite, _root_.mul_one, MulZeroClass.mul_zero]
      rw [Finset.sum_ite_eq, if_pos hxT]
    rw [hfg, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)
  have htop : Submodule.span K (Set.range fun e : T => mkQuotPow K σ n (monomial (e : σ →₀ ℕ) 1)) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨f, rfl⟩ := mkQuotPow_surjective (K := K) (σ := σ) n q
    exact hspan f
  refine Module.Finite.of_fg_top ?_
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

noncomputable def inducedQuotEnd {M : Type*} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M →ₗ[K] M)
    (h : ∀ x ∈ P, T x ∈ P) : Module.End K (M ⧸ P) :=
  (Submodule.Quotient.restrictScalarsEquiv K P).toLinearMap ∘ₗ
    ((P.restrictScalars K).mapQ (P.restrictScalars K) T h) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K P).symm.toLinearMap

theorem inducedQuotEnd_mk {M : Type*} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M →ₗ[K] M)
    (h : ∀ x ∈ P, T x ∈ P) (x : M) :
    inducedQuotEnd P T h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := by
  rfl

theorem inducesOnQuotient_inducedQuotEnd {M : Type*} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M →ₗ[K] M)
    (h : ∀ x ∈ P, T x ∈ P) : InducesOnQuotient K σ P T (inducedQuotEnd P T h) := fun x => inducedQuotEnd_mk P T h x

theorem inducesOnQuotient_unique {M : Type*} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M → M)
    (τ τ' : Module.End K (M ⧸ P)) (h : InducesOnQuotient K σ P T τ) (h' : InducesOnQuotient K σ P T τ') : τ = τ' := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P q
  exact (h x).trans (h' x).symm

theorem mapsTo_of_inducesOnQuotient {M : Type*} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M →ₗ[K] M)
    (τ : Module.End K (M ⧸ P)) (h : InducesOnQuotient K σ P T τ) : ∀ x ∈ P, T x ∈ P := by
  intro x hx
  have := h x
  rw [(Submodule.Quotient.mk_eq_zero P).mpr hx, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero P).mp this.symm

end Quot

section Lim

def ofCoeff {K : Type u} [Field K] {σ : Type v} (c : (σ →₀ ℕ) → K) : MvPowerSeries σ K := c

theorem coeff_ofCoeff {K : Type u} [Field K] {σ : Type v} (c : (σ →₀ ℕ) → K) (e : σ →₀ ℕ) :
    coeff e (ofCoeff c) = c e := rfl

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem sub_mem_pow_of_succ_sub_mem_pow (u : ℕ → MvPowerSeries σ K)
    (h : ∀ n, u (n + 1) - u n ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) :
    ∀ b a, b ≤ a → u a - u b ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ b := by
  intro b a hba
  induction a, hba using Nat.le_induction with
  | base => simp
  | succ a hba ih =>
    rw [show u (a + 1) - u b = (u (a + 1) - u a) + (u a - u b) by abel]
    exact add_mem (Ideal.pow_le_pow_right hba (h a)) ih

theorem exists_limit_of_succ_sub_mem_pow (u : ℕ → MvPowerSeries σ K)
    (h : ∀ n, u (n + 1) - u n ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) :
    ∃ z : MvPowerSeries σ K, ∀ n, z - u n ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  refine ⟨ofCoeff fun e => coeff e (u (e.degree + 1)), fun n => PowerSeriesAdic.mem_maximalIdeal_pow_of_coeff_eq_zero n _ fun x hx => ?_⟩
  rw [map_sub, sub_eq_zero]
  show coeff x (u (x.degree + 1)) = coeff x (u n)
  have := coeff_eq_zero_of_mem_pow _ _ (sub_mem_pow_of_succ_sub_mem_pow u h (x.degree + 1) n (by omega)) x (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

theorem exists_linearMap_limit_of_succ_sub_mem_pow (φ : ℕ → MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K)
    (h : ∀ n f, φ (n + 1) f - φ n f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) :
    ∃ Φ : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K,
      ∀ n f, Φ f - φ n f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  let Φ : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K :=
    { toFun := fun f => ofCoeff fun e => coeff e (φ (e.degree + 1) f)
      map_add' := fun f g => by
        funext e
        show coeff e (φ (e.degree + 1) (f + g)) = coeff e (φ (e.degree + 1) f) + coeff e (φ (e.degree + 1) g)
        rw [map_add, map_add]
      map_smul' := fun c f => by
        funext e
        show coeff e (φ (e.degree + 1) (c • f)) = c • coeff e (φ (e.degree + 1) f)
        rw [map_smul, map_smul] }
  refine ⟨Φ, fun n f => PowerSeriesAdic.mem_maximalIdeal_pow_of_coeff_eq_zero n _ fun x hx => ?_⟩
  rw [map_sub, sub_eq_zero]
  show coeff x (φ (x.degree + 1) f) = coeff x (φ n f)
  have := coeff_eq_zero_of_mem_pow _ _ (sub_mem_pow_of_succ_sub_mem_pow (fun k => φ k f) (fun k => h k f) (x.degree + 1) n (by omega))
    x (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Lim

section Der

variable {K : Type u} [Field K] {σ : Type v}

theorem derivation_apply_mem_maximalIdeal_pow (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (n : ℕ) : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n,
      D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ'] at hf ⊢
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_mul ha (ih b hb)) ?_
      have := Ideal.mul_mem_mul (hD a ha) hb; rwa [mul_comm (D a)] at this
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy

end Der

end Foliation.CodimOne.ClosedForms.PowerSeriesAdic
