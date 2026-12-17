import LargeCharacteristic.Invariant.CompletionComparison
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

namespace LocalInvariant

universe u

section LaurentSwap

variable {σ R : Type*} [CommRing R]

private abbrev laurentCompletion_exp (x : σ →₀ ℕ) (n : ℕ) : Option σ →₀ ℕ :=
  x.mapDomain some + Finsupp.single none n

private theorem laurentCompletion_exp_some (x : σ →₀ ℕ) (n : ℕ) :
    (laurentCompletion_exp x n).some = x := by
  ext a
  simp [laurentCompletion_exp, Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)]

private theorem laurentCompletion_exp_none (x : σ →₀ ℕ) (n : ℕ) :
    laurentCompletion_exp x n none = n := by
  simp [laurentCompletion_exp, Finsupp.mapDomain_of_notMem_range]

private theorem laurentCompletion_exp_decomp (e : Option σ →₀ ℕ) :
    laurentCompletion_exp e.some (e none) = e := by
  ext o
  cases o with
  | none => exact laurentCompletion_exp_none _ _
  | some a => simp [laurentCompletion_exp, Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)]

private theorem laurentCompletion_exp_add (x y : σ →₀ ℕ) (m n : ℕ) :
    laurentCompletion_exp (x + y) (m + n) = laurentCompletion_exp x m + laurentCompletion_exp y n := by
  simp only [laurentCompletion_exp, Finsupp.mapDomain_add, Finsupp.single_add]
  abel

private def laurentCompletion_swapFun (p : MvPowerSeries (Option σ) R) :
    MvPowerSeries σ (PowerSeries R) :=
  fun x => PowerSeries.mk fun n => coeff (laurentCompletion_exp x n) p

private theorem laurentCompletion_coeff_swapFun (p : MvPowerSeries (Option σ) R) (x : σ →₀ ℕ)
    (n : ℕ) : PowerSeries.coeff n (coeff x (laurentCompletion_swapFun p)) =
      coeff (laurentCompletion_exp x n) p := by
  change PowerSeries.coeff n (PowerSeries.mk fun n => coeff (laurentCompletion_exp x n) p) = _
  rw [PowerSeries.coeff_mk]

private def laurentCompletion_swapInv (P : MvPowerSeries σ (PowerSeries R)) :
    MvPowerSeries (Option σ) R :=
  fun e => PowerSeries.coeff (e none) (coeff e.some P)

private theorem laurentCompletion_coeff_swapInv (P : MvPowerSeries σ (PowerSeries R))
    (e : Option σ →₀ ℕ) :
    coeff e (laurentCompletion_swapInv P) = PowerSeries.coeff (e none) (coeff e.some P) := rfl

private theorem laurentCompletion_swapFun_mul (p q : MvPowerSeries (Option σ) R) :
    laurentCompletion_swapFun (p * q) = laurentCompletion_swapFun p * laurentCompletion_swapFun q := by
  classical
  ext x n
  simp only [laurentCompletion_coeff_swapFun, MvPowerSeries.coeff_mul, map_sum,
    PowerSeries.coeff_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨(a.1.some, a.2.some), (a.1 none, a.2 none)⟩)
    (fun c _ => (laurentCompletion_exp c.1.1 c.2.1, laurentCompletion_exp c.1.2 c.2.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, ?_⟩
    · rw [← Finsupp.some_add, h, laurentCompletion_exp_some]
    · rw [← Finsupp.add_apply, h, laurentCompletion_exp_none]
  · rintro ⟨⟨y, z⟩, ⟨m, m'⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    dsimp only
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← laurentCompletion_exp_add, h.1, h.2]
  · rintro ⟨a, b⟩ _
    simp only [laurentCompletion_exp_decomp]
  · rintro ⟨⟨y, z⟩, ⟨m, m'⟩⟩ _
    simp only [laurentCompletion_exp_some, laurentCompletion_exp_none]
  · rintro ⟨a, b⟩ _
    simp only [laurentCompletion_exp_decomp]

private def laurentCompletion_swap : MvPowerSeries (Option σ) R ≃+* MvPowerSeries σ (PowerSeries R) where
  toFun := laurentCompletion_swapFun
  invFun := laurentCompletion_swapInv
  left_inv p := by
    ext e
    rw [laurentCompletion_coeff_swapInv, laurentCompletion_coeff_swapFun,
      laurentCompletion_exp_decomp]
  right_inv P := by
    ext x n
    rw [laurentCompletion_coeff_swapFun, laurentCompletion_coeff_swapInv,
      laurentCompletion_exp_some, laurentCompletion_exp_none]
  map_mul' := laurentCompletion_swapFun_mul
  map_add' p q := by
    ext x n
    simp [laurentCompletion_coeff_swapFun]

private theorem laurentCompletion_coeff_swap (p : MvPowerSeries (Option σ) R) (x : σ →₀ ℕ) :
    coeff x (laurentCompletion_swap p) = PowerSeries.mk fun n => coeff (laurentCompletion_exp x n) p := by
  ext n
  rw [PowerSeries.coeff_mk]
  exact laurentCompletion_coeff_swapFun p x n

end LaurentSwap

section LaurentTheta

variable {σ : Type*} {k : Type u} [Field k]

private def laurentCompletion_theta (σ : Type*) (k : Type u) [Field k] :
    MvPowerSeries (Option σ) k →+* MvPowerSeries σ (LaurentSeries k) :=
  (MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k)).comp
    (laurentCompletion_swap (σ := σ) (R := k)).toRingHom

private theorem laurentCompletion_theta_apply (a : MvPowerSeries (Option σ) k) :
    laurentCompletion_theta σ k a =
      MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) (laurentCompletion_swap a) := rfl

private theorem laurentCompletion_theta_swap_symm (P : MvPowerSeries σ (PowerSeries k)) :
    laurentCompletion_theta σ k (laurentCompletion_swap.symm P) =
      MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) P := by
  rw [laurentCompletion_theta_apply, RingEquiv.apply_symm_apply]

private theorem laurentCompletion_coeff_theta (a : MvPowerSeries (Option σ) k) (d : σ →₀ ℕ) :
    coeff d (laurentCompletion_theta σ k a) = HahnSeries.ofPowerSeries ℤ k
      (PowerSeries.mk fun j => coeff (d.mapDomain some + Finsupp.single none j) a) := by
  rw [laurentCompletion_theta_apply, MvPowerSeries.coeff_map, laurentCompletion_coeff_swap]

private theorem laurentCompletion_coeff_theta_eq_zero (a : MvPowerSeries (Option σ) k)
    (d : σ →₀ ℕ) :
    coeff d (laurentCompletion_theta σ k a) = 0 ↔ ∀ j, coeff (laurentCompletion_exp d j) a = 0 := by
  rw [laurentCompletion_coeff_theta, ← map_zero (HahnSeries.ofPowerSeries ℤ k),
    HahnSeries.ofPowerSeries_injective.eq_iff, PowerSeries.ext_iff]
  simp only [PowerSeries.coeff_mk, map_zero]

private abbrev laurentCompletion_tIdeal (σ : Type*) (k : Type u) [Field k] :
    Ideal (MvPowerSeries (Option σ) k) :=
  Ideal.span (Set.range fun s : σ => (X (some s) : MvPowerSeries (Option σ) k))

variable [Fintype σ]

private theorem laurentCompletion_tIdeal_pow_le (n : ℕ) :
    laurentCompletion_tIdeal σ k ^ n ≤ Ideal.span
      ((fun b => (monomial b (1 : k) : MvPowerSeries (Option σ) k)) '' {b | n ≤ b.some.degree}) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [laurentCompletion_tIdeal, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨b + Finsupp.single (some s) 1, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hb ⊢
      rw [Finsupp.some_add, map_add, Finsupp.some_single_some, Finsupp.degree_single]
      omega
    · simp only [X_def, monomial_mul_monomial, one_mul]

private theorem laurentCompletion_span_le_tIdeal_pow (n : ℕ) :
    Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries (Option σ) k)) ''
      {b | n ≤ b.some.degree}) ≤ laurentCompletion_tIdeal σ k ^ n := by
  classical
  rw [Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  show (monomial b (1 : k) : MvPowerSeries (Option σ) k) ∈ _
  rw [← centreIdeal_prod_X_pow, Fintype.prod_option]
  refine Ideal.mul_mem_left _ _ ?_
  refine Ideal.pow_le_pow_right hb ?_
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun s _ => by
    rw [Finsupp.some_apply]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self s)) _

private theorem laurentCompletion_mem_tIdeal_pow_iff (n : ℕ) (a : MvPowerSeries (Option σ) k) :
    a ∈ laurentCompletion_tIdeal σ k ^ n ↔
      ∀ e : Option σ →₀ ℕ, coeff e a ≠ 0 → n ≤ e.some.degree := by
  have hU : ∀ b c : Option σ →₀ ℕ, b ∈ {b : Option σ →₀ ℕ | n ≤ b.some.degree} → b ≤ c →
      c ∈ {b : Option σ →₀ ℕ | n ≤ b.some.degree} := fun b c hb hbc => by
    show n ≤ _
    refine le_trans hb (Finsupp.degree_mono (Finsupp.le_def.2 fun s => ?_))
    rw [Finsupp.some_apply, Finsupp.some_apply]
    exact Finsupp.le_def.1 hbc (some s)
  rw [le_antisymm (laurentCompletion_tIdeal_pow_le n) (laurentCompletion_span_le_tIdeal_pow n)]
  exact centreIdeal_mem_span_monomial_iff hU a

private theorem laurentCompletion_theta_mem_pow_iff (n : ℕ) (a : MvPowerSeries (Option σ) k) :
    laurentCompletion_theta σ k a ∈ seriesMaximalIdeal σ (LaurentSeries k) ^ n ↔
      a ∈ laurentCompletion_tIdeal σ k ^ n := by
  rw [← le_seriesOrder_iff_mem_pow, laurentCompletion_mem_tIdeal_pow_iff]
  constructor
  · intro h e he
    by_contra hlt
    push Not at hlt
    have h1 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlt) h)
    rw [laurentCompletion_coeff_theta_eq_zero] at h1
    have h2 := h1 (e none)
    rw [laurentCompletion_exp_decomp] at h2
    exact he h2
  · intro h
    refine nat_le_order fun d hd => ?_
    rw [laurentCompletion_coeff_theta_eq_zero]
    intro j
    by_contra hne
    have h3 := h _ hne
    rw [laurentCompletion_exp_some] at h3
    omega

private theorem laurentCompletion_comap_theta :
    (seriesMaximalIdeal σ (LaurentSeries k)).comap (laurentCompletion_theta σ k) =
      laurentCompletion_tIdeal σ k := by
  ext a
  have h := laurentCompletion_theta_mem_pow_iff (σ := σ) (k := k) 1 a
  rw [pow_one, pow_one] at h
  rw [Ideal.mem_comap, h]

private theorem laurentCompletion_theta_mem_pow_iff_exists (n : ℕ)
    (a : MvPowerSeries (Option σ) k) :
    laurentCompletion_theta σ k a ∈ seriesMaximalIdeal σ (LaurentSeries k) ^ n ↔
      ∃ s ∉ laurentCompletion_tIdeal σ k, s * a ∈ laurentCompletion_tIdeal σ k ^ n := by
  constructor
  · intro h
    refine ⟨1, ?_, by rwa [one_mul, ← laurentCompletion_theta_mem_pow_iff]⟩
    rw [← laurentCompletion_comap_theta, Ideal.mem_comap, map_one]
    exact one_notMem_seriesMaximalIdeal
  · rintro ⟨s, hs, hsa⟩
    rw [← laurentCompletion_theta_mem_pow_iff, map_mul] at hsa
    rw [← laurentCompletion_comap_theta, Ideal.mem_comap, mem_seriesMaximalIdeal] at hs
    have hu : IsUnit (laurentCompletion_theta σ k s) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.2 hs
    obtain ⟨u, hu⟩ := hu
    have he : laurentCompletion_theta σ k a =
        ↑u⁻¹ * (laurentCompletion_theta σ k s * laurentCompletion_theta σ k a) := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [he]
    exact Ideal.mul_mem_left _ _ hsa

private theorem laurentCompletion_theta_dense (n : ℕ) (y : MvPowerSeries σ (LaurentSeries k)) :
    ∃ a s : MvPowerSeries (Option σ) k, s ∉ laurentCompletion_tIdeal σ k ∧
      laurentCompletion_theta σ k s * y - laurentCompletion_theta σ k a ∈
        seriesMaximalIdeal σ (LaurentSeries k) ^ n := by
  classical
  let S : Finset (σ →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => n)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (PowerSeries k)) S
    (fun d => coeff d y)
  have hint : ∀ d ∈ S, ∃ r : PowerSeries k,
      algebraMap (PowerSeries k) (LaurentSeries k) r = (b : PowerSeries k) • coeff d y :=
    fun d hd => RingHom.mem_rangeS.1 (hb d hd)
  let P : MvPowerSeries σ (PowerSeries k) := fun d => if h : d ∈ S then (hint d h).choose else 0
  refine ⟨laurentCompletion_swap.symm P, laurentCompletion_swap.symm (C (b : PowerSeries k)), ?_, ?_⟩
  · rw [← laurentCompletion_comap_theta, Ideal.mem_comap, mem_seriesMaximalIdeal,
      laurentCompletion_theta_swap_symm, MvPowerSeries.constantCoeff_map, constantCoeff_C]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 (nonZeroDivisors.coe_ne_zero b)
  · rw [← le_seriesOrder_iff_mem_pow]
    refine nat_le_order fun d hd => ?_
    have hdS : d ∈ S := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro s
      have hs : d s ≤ d.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      omega
    have hP : coeff d P = (hint d hdS).choose := by
      change (if h : d ∈ S then (hint d h).choose else 0) = _
      rw [dif_pos hdS]
    rw [laurentCompletion_theta_swap_symm, laurentCompletion_theta_swap_symm, map_sub,
      MvPowerSeries.map_C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, hP,
      ← LaurentSeries.coe_algebraMap, (hint d hdS).choose_spec, Algebra.smul_def, sub_self]

private theorem laurentCompletion_tIdeal_isPrime : (laurentCompletion_tIdeal σ k).IsPrime := by
  rw [← laurentCompletion_comap_theta]
  have : (seriesMaximalIdeal σ (LaurentSeries k)).IsPrime := RingHom.ker_isPrime _
  exact Ideal.comap_isPrime _ _

private theorem laurentCompletion_krullDim :
    ringKrullDim (MvPowerSeries (Option σ) k ⧸ laurentCompletion_tIdeal σ k) = 1 := by
  let ε : MvPowerSeries (Option σ) k →+* PowerSeries k :=
    (constantCoeff : MvPowerSeries σ (PowerSeries k) →+* PowerSeries k).comp
      (laurentCompletion_swap (σ := σ) (R := k)).toRingHom
  have hsurj : Function.Surjective ε := fun b =>
    ⟨laurentCompletion_swap.symm (C b), by simp [ε]⟩
  have hker : RingHom.ker ε = laurentCompletion_tIdeal σ k := by
    ext a
    rw [RingHom.mem_ker, ← laurentCompletion_comap_theta, Ideal.mem_comap, mem_seriesMaximalIdeal,
      laurentCompletion_theta_apply, MvPowerSeries.constantCoeff_map]
    exact (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).symm
  rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj))]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one _

end LaurentTheta

section LaurentChain

private theorem laurentCompletion_swap_X_some {σ R : Type*} [CommRing R] (s : σ) :
    laurentCompletion_swap (X (some s) : MvPowerSeries (Option σ) R) = X s := by
  classical
  ext x n
  rw [laurentCompletion_coeff_swap, PowerSeries.coeff_mk, coeff_X, coeff_X]
  have key : laurentCompletion_exp x n = Finsupp.single (some s) 1 ↔
      x = Finsupp.single s 1 ∧ n = 0 := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 := congrArg Finsupp.some h
        rwa [laurentCompletion_exp_some, Finsupp.some_single_some] at h1
      · have h1 := congrArg (fun f : Option σ →₀ ℕ => f none) h
        simp only [laurentCompletion_exp_none] at h1
        rw [h1, Finsupp.single_apply, if_neg (Option.some_ne_none s)]
    · rintro ⟨rfl, rfl⟩
      simp [laurentCompletion_exp, Finsupp.mapDomain_single]
  by_cases hx : x = Finsupp.single s 1
  · by_cases hn : n = 0
    · rw [if_pos (key.2 ⟨hx, hn⟩), if_pos hx, hn, PowerSeries.coeff_zero_one]
    · rw [if_neg (fun h => hn (key.1 h).2), if_pos hx, PowerSeries.coeff_one, if_neg hn]
  · rw [if_neg (fun h => hx (key.1 h).1), if_neg hx, map_zero]

private theorem laurentCompletion_theta_X_some {σ : Type*} {k : Type u} [Field k] (s : σ) :
    laurentCompletion_theta σ k (X (some s)) = X s := by
  rw [laurentCompletion_theta_apply, laurentCompletion_swap_X_some, MvPowerSeries.map_X]

private def laurentChain_reindex (e : ℕ) (τ : Type*) : Fin (e + 1) ⊕ τ ≃ Option (Fin e ⊕ τ) where
  toFun := Sum.elim (fun i => Fin.cases none (fun j => some (Sum.inl j)) i)
    (fun t => some (Sum.inr t))
  invFun := fun o => Option.elim o (Sum.inl 0) (Sum.elim (fun j => Sum.inl j.succ) Sum.inr)
  left_inv := by
    rintro (i | t)
    · cases i using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (_ | (j | t)) <;> simp

private theorem laurentChain_coeff_rename {α β R : Type*} [CommSemiring R] (E : α ≃ β)
    (a : MvPowerSeries α R) (x : β →₀ ℕ) :
    coeff x (MvPowerSeries.renameEquiv R E a) = coeff (x.equivMapDomain E.symm) a := by
  have h : x = Finsupp.embDomain E.toEmbedding (x.equivMapDomain E.symm) := by
    ext b
    obtain ⟨c, rfl⟩ := E.surjective b
    rw [show E c = E.toEmbedding c from rfl, Finsupp.embDomain_apply_self,
      Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  conv_lhs => rw [h]
  exact coeff_embDomain_rename E.toEmbedding a _

private def laurentChain_step (e : ℕ) (τ : Type*) (k : Type u) [Field k] :
    MvPowerSeries (Fin (e + 1) ⊕ τ) k →+* MvPowerSeries (Fin e ⊕ τ) (LaurentSeries k) :=
  (laurentCompletion_theta (Fin e ⊕ τ) k).comp
    (MvPowerSeries.renameEquiv k (laurentChain_reindex e τ)).toRingEquiv.toRingHom

private theorem laurentChain_step_apply (e : ℕ) (τ : Type*) (k : Type u) [Field k]
    (a : MvPowerSeries (Fin (e + 1) ⊕ τ) k) :
    laurentChain_step e τ k a =
      laurentCompletion_theta (Fin e ⊕ τ) k (MvPowerSeries.renameEquiv k (laurentChain_reindex e τ) a) :=
  rfl

private theorem laurentChain_step_X (e : ℕ) (τ : Type*) (k : Type u) [Field k] (t : τ) :
    laurentChain_step e τ k (X (Sum.inr t)) = X (Sum.inr t) := by
  rw [laurentChain_step_apply]
  change laurentCompletion_theta (Fin e ⊕ τ) k
    (MvPowerSeries.rename (laurentChain_reindex e τ) (X (Sum.inr t))) = _
  rw [MvPowerSeries.rename_X]
  exact laurentCompletion_theta_X_some (Sum.inr t)

private theorem laurentChain_step_coeff (e : ℕ) (τ : Type*) (k : Type u) [Field k]
    (a : MvPowerSeries (Fin (e + 1) ⊕ τ) k) :
    (∀ d : Fin (e + 1) ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d a = 0) ↔
      ∀ d : Fin e ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d (laurentChain_step e τ k a) = 0 := by
  simp only [laurentChain_step_apply, laurentCompletion_coeff_theta_eq_zero, laurentChain_coeff_rename]
  constructor
  · intro h d' hd' j
    apply h
    intro t
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    show laurentCompletion_exp d' j (some (Sum.inr t)) = 0
    rw [← Finsupp.some_apply, laurentCompletion_exp_some]
    exact hd' t
  · intro h D hD
    have h1 := h (D.equivMapDomain (laurentChain_reindex e τ)).some (fun t => by
      rw [Finsupp.some_apply, Finsupp.equivMapDomain_apply]
      exact hD t) ((D.equivMapDomain (laurentChain_reindex e τ)) none)
    rw [laurentCompletion_exp_decomp] at h1
    have hb : (D.equivMapDomain (laurentChain_reindex e τ)).equivMapDomain
        (laurentChain_reindex e τ).symm = D := by
      ext c
      simp [Finsupp.equivMapDomain_apply]
    rwa [hb] at h1

private theorem laurentChain_charP {p : ℕ} (k : Type u) [Field k] [CharP k p] :
    CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p

private theorem laurentChain_step_inv_le {p N : ℕ} [Fact p.Prime] [NeZero N] (g : Gauge N)
    (hg : g.Good p) {k : Type u} [Field k] [CharP k p] (e : ℕ) (τ : Type*) [Fintype τ]
    (hcard : e + 1 + Fintype.card τ + 1 ≤ N) {ι : Type*} [Finite ι]
    (F : MonicSystem (MvPowerSeries (Fin (e + 1) ⊕ τ) k) ι) :
    F.inv g ≤ (F.map (laurentChain_step e τ k)).inv g := by
  have : CharP (LaurentSeries k) p := laurentChain_charP k
  have := laurentCompletion_tIdeal_isPrime (σ := Fin e ⊕ τ) (k := k)
  have hσ : Fintype.card (Option (Fin e ⊕ τ)) + 1 ≤ N := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← F.inv_map_ringEquiv (MvPowerSeries.renameEquiv k (laurentChain_reindex e τ)).toRingEquiv
    (laurentChain_reindex e τ) g, laurentChain_step, ← MonicSystem.map_map]
  exact MonicSystem.sc1_inv_le _ g hg hσ (laurentCompletion_tIdeal (Fin e ⊕ τ) k)
    laurentCompletion_krullDim (laurentCompletion_theta (Fin e ⊕ τ) k)
    ⟨laurentCompletion_comap_theta, fun n =>
      ⟨laurentCompletion_theta_dense n, laurentCompletion_theta_mem_pow_iff_exists n⟩⟩

private theorem laurentChain_aux {p N : ℕ} [Fact p.Prime] [NeZero N] (g : Gauge N)
    (hg : g.Good p) (τ : Type*) [Fintype τ] (e : ℕ) :
    ∀ (k : Type u) [Field k] [CharP k p], e + Fintype.card τ + 1 ≤ N →
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p)
      (χ : MvPowerSeries (Fin e ⊕ τ) k →+* MvPowerSeries τ K),
      (∀ t, χ (X (Sum.inr t)) = X t) ∧
      (∀ a, (∀ d : Fin e ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d a = 0) ↔
        constantCoeff (χ a) = 0) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries (Fin e ⊕ τ) k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  induction e with
  | zero =>
    intro k _ _ _
    refine ⟨k, inferInstance, inferInstance,
      (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ)).toRingEquiv.toRingHom,
      fun t => ?_, fun a => ?_, fun F => ?_⟩
    · show MvPowerSeries.rename (Equiv.emptySum (Fin 0) τ) (X (Sum.inr t)) = X t
      rw [MvPowerSeries.rename_X]
      simp
    · rw [← coeff_zero_eq_constantCoeff_apply]
      show _ ↔ coeff 0 (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ) a) = 0
      rw [laurentChain_coeff_rename, Finsupp.equivMapDomain_zero]
      constructor
      · intro h
        exact h 0 fun t => rfl
      · intro h d hd
        have hd0 : d = 0 := by
          ext i
          cases i with
          | inl i => exact i.elim0
          | inr t => exact hd t
        rw [hd0]
        exact h
    · exact (F.inv_map_ringEquiv (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ)).toRingEquiv
        (Equiv.emptySum (Fin 0) τ) g).ge
  | succ e ih =>
    intro k _ _ hcard
    have : CharP (LaurentSeries k) p := laurentChain_charP k
    obtain ⟨K, hK, hKp, χ', hX', hc', hinv'⟩ := ih (LaurentSeries k) (by omega)
    refine ⟨K, hK, hKp, χ'.comp (laurentChain_step e τ k), fun t => ?_, fun a => ?_, fun F => ?_⟩
    · rw [RingHom.comp_apply, laurentChain_step_X, hX']
    · rw [RingHom.comp_apply, ← hc']
      exact laurentChain_step_coeff e τ k a
    · calc F.inv g ≤ (F.map (laurentChain_step e τ k)).inv g :=
            laurentChain_step_inv_le g hg e τ (by omega) F
        _ ≤ ((F.map (laurentChain_step e τ k)).map χ').inv g := hinv' _
        _ = (F.map (χ'.comp (laurentChain_step e τ k))).inv g := by rw [MonicSystem.map_map]

private theorem laurentChain_span_eq {k : Type u} [Field k] (e : ℕ) (τ : Type*) :
    Ideal.span (Set.range fun t : τ => (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ τ) k)) =
      Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k)) ''
        {b | ∃ t, b (Sum.inr t) ≠ 0}) := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    exact Ideal.subset_span ⟨Finsupp.single (Sum.inr t) 1, ⟨t, by simp⟩, (X_def _).symm⟩
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨t, ht⟩, rfl⟩
    have hle : Finsupp.single (Sum.inr t) 1 ≤ b :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht)
    have hm : (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k) =
        monomial (b - Finsupp.single (Sum.inr t) 1) 1 * X (Sum.inr t) := by
      rw [X_def, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
    show (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k) ∈ _
    rw [hm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

end LaurentChain

theorem laurentCompletion_exists {k : Type u} [Field k] (σ : Type*) [Fintype σ] :
    ∃ θ : MvPowerSeries (Option σ) k →+* MvPowerSeries σ (LaurentSeries k),
      (Ideal.span (Set.range fun s : σ => (X (some s) : MvPowerSeries (Option σ) k))).IsPrime ∧
      ringKrullDim (MvPowerSeries (Option σ) k ⧸
        Ideal.span (Set.range fun s : σ => (X (some s) : MvPowerSeries (Option σ) k))) = 1 ∧
      MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal σ (LaurentSeries k))
        (Ideal.span (Set.range fun s : σ => (X (some s) : MvPowerSeries (Option σ) k))) θ ∧
      ∀ (a : MvPowerSeries (Option σ) k) (d : σ →₀ ℕ),
        coeff d (θ a) = HahnSeries.ofPowerSeries ℤ k
          (PowerSeries.mk fun j => coeff (d.mapDomain some + Finsupp.single none j) a) :=
  ⟨laurentCompletion_theta σ k, laurentCompletion_tIdeal_isPrime, laurentCompletion_krullDim,
    ⟨laurentCompletion_comap_theta, fun n =>
      ⟨laurentCompletion_theta_dense n, laurentCompletion_theta_mem_pow_iff_exists n⟩⟩,
    laurentCompletion_coeff_theta⟩

theorem laurentChain_exists {p N : ℕ} [Fact p.Prime] [NeZero N] (g : Gauge N) (hg : g.Good p)
    {k : Type u} [Field k] [CharP k p] (e : ℕ) (τ : Type*) [Fintype τ]
    (hcard : e + Fintype.card τ + 1 ≤ N) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p)
      (χ : MvPowerSeries (Fin e ⊕ τ) k →+* MvPowerSeries τ K),
      (∀ t, χ (X (Sum.inr t)) = X t) ∧
      (∀ a, a ∈ Ideal.span (Set.range fun t : τ => (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ τ) k)) ↔
        χ a ∈ seriesMaximalIdeal τ K) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries (Fin e ⊕ τ) k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  obtain ⟨K, hK, hKp, χ, hX, hc, hinv⟩ := laurentChain_aux g hg τ e k hcard
  refine ⟨K, hK, hKp, χ, hX, fun a => ?_, hinv⟩
  have hU : ∀ b c : Fin e ⊕ τ →₀ ℕ, b ∈ {b : Fin e ⊕ τ →₀ ℕ | ∃ t, b (Sum.inr t) ≠ 0} → b ≤ c →
      c ∈ {b : Fin e ⊕ τ →₀ ℕ | ∃ t, b (Sum.inr t) ≠ 0} := by
    rintro b c ⟨t, ht⟩ hbc
    exact ⟨t, fun h0 => ht (Nat.eq_zero_of_le_zero (h0 ▸ Finsupp.le_def.1 hbc (Sum.inr t)))⟩
  rw [laurentChain_span_eq, centreIdeal_mem_span_monomial_iff hU, mem_seriesMaximalIdeal, ← hc]
  constructor
  · intro h d hd
    by_contra hne
    obtain ⟨t, ht⟩ := h d hne
    exact ht (hd t)
  · intro h b hb
    by_contra hn
    exact hb (h b fun t => by
      by_contra ht
      exact hn ⟨t, ht⟩)

end LocalInvariant

end LargeCharacteristic

end
