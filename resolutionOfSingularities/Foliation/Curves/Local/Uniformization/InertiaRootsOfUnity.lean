import Foliation.Algebra.UnipotentOfFiniteOrder

namespace Foliation.Curves.Local.Uniformization

open IsLocalRing

theorem eq_one_of_finiteOrder_of_unipotent_cotangent {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra ℚ S]
    (σ : RingAut S) {n : ℕ} (hn : 0 < n) (hσn : σ ^ n = 1)
    (hres : ∀ s, σ s - s ∈ maximalIdeal S)
    (hunip : ∃ N : ℕ, ∀ x ∈ maximalIdeal S,
      (fun s => σ s - s)^[N] x ∈ maximalIdeal S ^ 2) :
    σ = 1 := by
  set m := maximalIdeal S with hmdef
  set T : Module.End ℚ S := (σ.toAddEquiv.toAddMonoidHom).toRatLinearMap with hTdef
  have hT1 : ∀ x, (T - 1) x = σ x - x := fun _ => rfl
  have hiter : ∀ k x, ((T - 1) ^ k) x = (fun s => σ s - s)^[k] x := by
    intro k x; rw [Module.End.pow_apply]; rfl
  have hσpow : ∀ k x, (σ ^ k) x = (⇑σ)^[k] x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, RingAut.mul_apply, ih, Function.iterate_succ_apply]
  have hTn : T ^ n = 1 := by
    ext x; rw [Module.End.pow_apply]
    have h := hσpow n x
    rw [hσn] at h
    exact h.symm
  have hmem : ∀ x ∈ m, σ x ∈ m := fun x hx => by
    have := m.add_mem hx (hres x); simpa using this

  have h2 : ∀ x ∈ m, σ x - x ∈ m ^ 2 := by
    obtain ⟨N, hN⟩ := hunip
    have := Algebra.sub_one_apply_mem_of_pow_eq_one_of_sub_one_pow_apply_mem T hn hTn (m.restrictScalars ℚ) ((m ^ 2).restrictScalars ℚ)
      (fun v hv => hmem v hv) (N := N) (fun v hv => by rw [hiter]; exact hN v hv)
    intro x hx; exact this x hx

  have hstep : ∀ j, ∀ x ∈ m ^ j, σ x - x ∈ m ^ (j + 1) := by
    intro j; induction j with
    | zero => intro x _; simpa using hres x
    | succ j ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on (C := fun y => σ y - y ∈ m ^ (j + 1 + 1)) hx ?_ ?_
      · intro a ha b hb
        have hσa : σ a ∈ m ^ j := by
          have := (m ^ j).add_mem ha (Ideal.pow_le_pow_right (Nat.le_succ j) (ih a ha))
          simpa using this
        have e : σ (a * b) - a * b = σ a * (σ b - b) + (σ a - a) * b := by rw [map_mul]; ring
        rw [e]
        refine Ideal.add_mem _ ?_ ?_
        · have : σ a * (σ b - b) ∈ m ^ (j + 2) := by
            rw [pow_add]; exact Ideal.mul_mem_mul hσa (h2 b hb)
          exact this
        · rw [pow_succ]; exact Ideal.mul_mem_mul (ih a ha) hb
      · intro x y hx hy
        have e : σ (x + y) - (x + y) = (σ x - x) + (σ y - y) := by rw [map_add]; ring
        rw [e]; exact Ideal.add_mem _ hx hy

  have hk : ∀ k, ∀ x, ((T - 1) ^ k) x ∈ m ^ k := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ' (T - 1), Module.End.mul_apply, hT1, pow_succ]; exact hstep k _ (ih x)

  have hall : ∀ k x, σ x - x ∈ m ^ k := by
    intro k x
    have := Algebra.sub_one_apply_mem_of_pow_eq_one_of_sub_one_pow_apply_mem T hn hTn ⊤ ((m ^ k).restrictScalars ℚ) (fun _ _ => Submodule.mem_top)
      (N := k) (fun v _ => hk k v)
    exact this x Submodule.mem_top

  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  ext x
  have : σ x - x ∈ (⨅ i, m ^ i) := Ideal.mem_iInf.2 (fun k => hall k x)
  rw [hbot, Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem mem_span_of_mul_monomial_eq_unit_mul_monomial {S : Type*} [CommRing S] [IsDomain S] {r : ℕ} (x' : Fin r → S)
    (hprime : ∀ i, Prime (x' i)) (hndvd : ∀ i j, i ≠ j → ¬ x' i ∣ x' j)
    {c : S} (hc : ¬ IsUnit c) (ε : Sˣ) (a b : Fin r → ℕ)
    (h : c * ∏ i, x' i ^ b i = ε * ∏ i, x' i ^ a i) :
    c ∈ Ideal.span (Set.range x') := by
  classical
  have hb_le : ∀ j, b j ≤ a j := by
    intro j
    have hpj := hprime j
    have key : ∀ d : Fin r → ℕ, emultiplicity (x' j) (∏ i, x' i ^ d i) = d j := by
      intro d
      rw [Finset.emultiplicity_prod hpj, Finset.sum_eq_single j]
      · exact emultiplicity_pow_self_of_prime hpj (d j)
      · intro i _ hij
        rw [emultiplicity_pow hpj, emultiplicity_eq_zero.2 (hndvd j i (Ne.symm hij)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have e := congrArg (emultiplicity (x' j)) h
    rw [emultiplicity_mul hpj, emultiplicity_mul hpj, key, key,
      emultiplicity_of_unit_right hpj.not_isUnit, zero_add] at e
    have : ((b j : ℕ) : ℕ∞) ≤ a j := le_add_self.trans_eq e
    exact_mod_cast this
  have hX : ∏ i, x' i ^ a i = (∏ i, x' i ^ b i) * ∏ i, x' i ^ (a i - b i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_add, Nat.add_sub_cancel' (hb_le i)]
  have hne : (∏ i, x' i ^ b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hprime i).ne_zero)
  have h' : c * ∏ i, x' i ^ b i = ((ε : S) * ∏ i, x' i ^ (a i - b i)) * ∏ i, x' i ^ b i := by
    rw [h, hX]; ring
  have hc' := mul_right_cancel₀ hne h'
  by_cases hz : ∀ i, a i - b i = 0
  · exact absurd (by rw [hc']; simp [hz]) hc
  · obtain ⟨j, hj⟩ := not_forall.1 hz
    have hd : x' j ∣ c := by
      rw [hc']
      exact Dvd.dvd.mul_left ((dvd_pow_self (x' j) hj).trans
        (Finset.dvd_prod_of_mem (fun i => x' i ^ (a i - b i)) (Finset.mem_univ j))) _
    obtain ⟨y, hy⟩ := hd
    rw [hy]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

def inertiaSet {S Γ : Type*} [CommRing S] [Group Γ] (act : Γ →* RingAut S) : Set Γ :=
  {σ | ∀ s : S, ¬ IsUnit (act σ s - s)}

variable {S Γ : Type*} [CommRing S] [IsDomain S] [IsLocalRing S] [IsNoetherianRing S]
  [Algebra ℚ S] {r c : ℕ} (x' : Fin r → S) (u : Fin c → S)
  [Group Γ] [Finite Γ] (act : Γ →* RingAut S)
  (ζ : Γ → Fin r → Sˣ) (e : Fin c → Fin r → ℤ) (cc : Γ → Fin c → S)

theorem inertiaSet_act_eq_one_of_zeta_eq_one
    (hm : maximalIdeal S = Ideal.span (Set.range x' ∪ Set.range u))
    (hprime : ∀ i, Prime (x' i)) (hndvd : ∀ i j, i ≠ j → ¬ x' i ∣ x' j)
    (hζ : ∀ σ i, act σ (x' i) = ζ σ i * x' i)
    (hu : ∀ σ p, act σ (u p) = ↑(∏ i, ζ σ i ^ e p i)⁻¹ * (u p + cc σ p))
    (hcc : ∀ σ p, cc σ p = 0 ∨ ∃ (ε : Sˣ) (a b : Fin r → ℕ),
      cc σ p * ∏ i, x' i ^ b i = ε * ∏ i, x' i ^ a i)
    {σ : Γ} (hσ : σ ∈ inertiaSet act) (h1 : ∀ i, ζ σ i = 1) :
    act σ = 1 := by
  classical
  have hn : 0 < Nat.card Γ := Nat.card_pos
  have hσn : act σ ^ Nat.card Γ = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have hres : ∀ s, act σ s - s ∈ maximalIdeal S := fun s => (mem_maximalIdeal _).2 (hσ s)
  have hmem : ∀ x ∈ maximalIdeal S, act σ x ∈ maximalIdeal S := fun x hx => by
    have := (maximalIdeal S).add_mem hx (hres x); simpa using this
  have hmem2 : ∀ y ∈ maximalIdeal S ^ 2, act σ y ∈ maximalIdeal S ^ 2 := by
    intro y hy
    rw [sq] at hy ⊢
    refine Submodule.mul_induction_on (C := fun z => act σ z ∈ maximalIdeal S * maximalIdeal S)
      hy ?_ ?_
    · intro a ha b hb; rw [map_mul]; exact Ideal.mul_mem_mul (hmem a ha) (hmem b hb)
    · intro a b ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  have hx : ∀ i, act σ (x' i) = x' i := by intro i; rw [hζ, h1]; simp
  have hu' : ∀ p, act σ (u p) = u p + cc σ p := by intro p; rw [hu]; simp [h1]
  have hxm : Ideal.span (Set.range x') ≤ maximalIdeal S := by
    rw [hm]; exact Ideal.span_mono Set.subset_union_left

  have hcspan : ∀ p, cc σ p ∈ Ideal.span (Set.range x') := by
    intro p
    rcases hcc σ p with h0 | ⟨ε, a, b, hab⟩
    · rw [h0]; exact Ideal.zero_mem _
    · refine mem_span_of_mul_monomial_eq_unit_mul_monomial x' hprime hndvd ?_ ε a b hab
      have := hσ (u p)
      rwa [hu', add_sub_cancel_left] at this
  have hsmul : ∀ a x : S, act σ (a * x) - a * x = act σ a * (act σ x - x) + (act σ a - a) * x := by
    intro a x; rw [map_mul]; ring

  have hJ : ∀ x ∈ maximalIdeal S,
      act σ x - x ∈ Ideal.span (Set.range x') ⊔ maximalIdeal S ^ 2 := by
    intro x hx
    rw [hm] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨p, rfl⟩
      · rw [hx i, sub_self]; exact Ideal.zero_mem _
      · rw [hu', add_sub_cancel_left]; exact Ideal.mem_sup_left (hcspan p)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hy hz
    | smul a y hym hy =>
      rw [smul_eq_mul, hsmul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mem_sup_right ?_)
      rw [sq]; exact Ideal.mul_mem_mul (hres a) (by rw [hm]; exact hym)
  have hB : ∀ y ∈ Ideal.span (Set.range x') ⊔ maximalIdeal S ^ 2,
      act σ y - y ∈ maximalIdeal S ^ 2 := by
    intro y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    clear hy
    rw [map_add, add_sub_add_comm]
    refine Ideal.add_mem _ ?_ (Ideal.sub_mem _ (hmem2 y2 hy2) hy2)
    induction hy1 using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; rw [hx i, sub_self]; exact Ideal.zero_mem _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hy hz
    | smul a z hzm hz =>
      rw [smul_eq_mul, hsmul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) ?_
      rw [sq]; exact Ideal.mul_mem_mul (hres a) (hxm hzm)

  exact eq_one_of_finiteOrder_of_unipotent_cotangent (act σ) hn hσn hres ⟨2, fun x hx => by
    show act σ (act σ x - x) - (act σ x - x) ∈ _
    exact hB _ (hJ x hx)⟩

theorem inertiaSet_act_eq_of_zeta_eq
    (hm : maximalIdeal S = Ideal.span (Set.range x' ∪ Set.range u))
    (hprime : ∀ i, Prime (x' i)) (hndvd : ∀ i j, i ≠ j → ¬ x' i ∣ x' j)
    (hζ : ∀ σ i, act σ (x' i) = ζ σ i * x' i)
    (hu : ∀ σ p, act σ (u p) = ↑(∏ i, ζ σ i ^ e p i)⁻¹ * (u p + cc σ p))
    (hcc : ∀ σ p, cc σ p = 0 ∨ ∃ (ε : Sˣ) (a b : Fin r → ℕ),
      cc σ p * ∏ i, x' i ^ b i = ε * ∏ i, x' i ^ a i)
    {σ τ : Γ} (hσ : σ ∈ inertiaSet act) (hτ : τ ∈ inertiaSet act) (hστ : ζ σ = ζ τ) :
    act σ = act τ := by
  have hinv : ∀ (g : Γ) (y : S), act g (act g⁻¹ y) = y := by
    intro g y
    have h := congrArg (fun f : RingAut S => f y)
      (show act g * act g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    exact h
  have hinv' : ∀ (g : Γ) (y : S), act g⁻¹ (act g y) = y := by
    intro g y
    have h := congrArg (fun f : RingAut S => f y)
      (show act g⁻¹ * act g = 1 by rw [← map_mul, inv_mul_cancel, map_one])
    exact h
  have hmul : ∀ y, act (τ⁻¹ * σ) y = act τ⁻¹ (act σ y) := by
    intro y; rw [map_mul]; rfl
  have hρI : τ⁻¹ * σ ∈ inertiaSet act := by
    intro s
    have hτ' : act τ⁻¹ (act σ s) - act σ s ∈ maximalIdeal S := by
      have := (mem_maximalIdeal _).2 (hτ (act τ⁻¹ (act σ s)))
      rw [hinv] at this
      rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 this
    have e : act (τ⁻¹ * σ) s - s = (act τ⁻¹ (act σ s) - act σ s) + (act σ s - s) := by
      rw [hmul]; ring
    rw [e]
    exact (mem_maximalIdeal _).1 (Ideal.add_mem _ hτ' ((mem_maximalIdeal _).2 (hσ s)))
  have hρζ : ∀ i, ζ (τ⁻¹ * σ) i = 1 := by
    intro i
    have h1 : act (τ⁻¹ * σ) (x' i) = x' i := by
      rw [hmul, hζ σ i, hστ, ← hζ τ i, hinv']
    have h2 : ((ζ (τ⁻¹ * σ) i : S) - 1) * x' i = 0 := by
      rw [sub_mul, one_mul, ← hζ, h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact Units.val_eq_one.1 (sub_eq_zero.1 h)
    · exact absurd h (hprime i).ne_zero
  have hk := inertiaSet_act_eq_one_of_zeta_eq_one x' u act ζ e cc hm hprime hndvd hζ hu hcc hρI hρζ
  rw [map_mul, map_inv] at hk
  exact (inv_mul_eq_one.1 hk).symm

theorem inertiaSet_zeta_injective
    (hm : maximalIdeal S = Ideal.span (Set.range x' ∪ Set.range u))
    (hprime : ∀ i, Prime (x' i)) (hndvd : ∀ i j, i ≠ j → ¬ x' i ∣ x' j)
    (hζ : ∀ σ i, act σ (x' i) = ζ σ i * x' i)
    (hu : ∀ σ p, act σ (u p) = ↑(∏ i, ζ σ i ^ e p i)⁻¹ * (u p + cc σ p))
    (hcc : ∀ σ p, cc σ p = 0 ∨ ∃ (ε : Sˣ) (a b : Fin r → ℕ),
      cc σ p * ∏ i, x' i ^ b i = ε * ∏ i, x' i ^ a i)
    (hact : Function.Injective act) :
    Set.InjOn ζ (inertiaSet act) := by
  intro σ hσ τ hτ h
  exact hact (inertiaSet_act_eq_of_zeta_eq x' u act ζ e cc hm hprime hndvd hζ hu hcc hσ hτ h)

section PowerSeriesExample

open PowerSeries in
example : Set.InjOn (fun (_ : Unit) (_ : Fin 1) => (1 : (PowerSeries ℚ)ˣ))
    (inertiaSet (1 : Unit →* RingAut (PowerSeries ℚ))) :=
  inertiaSet_zeta_injective (S := PowerSeries ℚ) (Γ := Unit) (r := 1) (c := 0) ![X] Fin.elim0 1
    (fun _ _ => 1) (fun p => Fin.elim0 p) (fun _ p => Fin.elim0 p)
    (by rw [maximalIdeal_eq_span_X]; congr 1; ext y; simp)
    (fun i => by fin_cases i; exact X_prime)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun σ i => by fin_cases i; simp)
    (fun _ p => Fin.elim0 p) (fun _ p => Fin.elim0 p)
    (fun a b _ => Subsingleton.elim a b)

end PowerSeriesExample

end Foliation.Curves.Local.Uniformization
