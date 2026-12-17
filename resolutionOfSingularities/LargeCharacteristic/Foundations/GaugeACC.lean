import LargeCharacteristic.GaugeFacts
import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.Foundations.MonomialIdealChains

noncomputable section

namespace LargeCharacteristic

open scoped BigOperators

def gaugePolytope {σ : Type*} [Fintype σ] (EE : Set ((σ →₀ ℕ) × ℕ)) : Set (σ → ℝ) :=
  {w | (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧ ∀ x ∈ EE, (x.2 : ℝ) ≤ exponentWeight w x.1}

namespace Gauge

variable {N : ℕ} (g : Gauge N)

def costSet (μ : ℕ) : Set ℝ :=
  {c | ∃ (n : ℕ) (_ : n ≤ N) (EE : Set ((Fin n →₀ ℕ) × ℕ)), (∀ x ∈ EE, 1 ≤ x.2 ∧ x.2 ≤ μ) ∧
    IsLeast (g.psi '' gaugePolytope EE) c}

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem psi_convexOn : ConvexOn ℝ Set.univ (g.psi : (σ → ℝ) → ℝ) := by
  classical
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rcases isEmpty_or_nonempty (σ ↪ Fin N) with hE | hE
  · simp [psi, Real.iSup_of_isEmpty]
  · refine ciSup_le fun ι => ?_
    have hx := g.sum_le_psi x ι
    have hy := g.sum_le_psi y ι
    have hsplit : ∑ s, g.c (ι s) * (a • x + b • y) s =
        a * ∑ s, g.c (ι s) * x s + b * ∑ s, g.c (ι s) * y s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem psi_continuous : Continuous (g.psi : (σ → ℝ) → ℝ) := by
  classical
  rcases isEmpty_or_nonempty (σ ↪ Fin N) with hE | hE
  · have h0 : (g.psi : (σ → ℝ) → ℝ) = fun _ => 0 :=
      funext fun w => by simp [psi, Real.iSup_of_isEmpty]
    rw [h0]
    exact continuous_const
  · have h0 : (g.psi : (σ → ℝ) → ℝ) = fun w => Finset.univ.sup' Finset.univ_nonempty
        (fun ι : σ ↪ Fin N => ∑ s, g.c (ι s) * w s) :=
      funext fun w => by rw [Finset.sup'_univ_eq_ciSup]; rfl
    rw [h0]
    exact Continuous.finset_sup'_apply _ fun ι _ => by fun_prop

theorem psi_strictMono (h : Fintype.card σ ≤ N) : StrictMono (g.psi : (σ → ℝ) → ℝ) := by
  classical
  have hne : Nonempty (σ ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  intro w w' hww
  obtain ⟨ι, hι⟩ := exists_eq_ciSup_of_finite (f := fun ι : σ ↪ Fin N => ∑ s, g.c (ι s) * w s)
  rw [Pi.lt_def] at hww
  obtain ⟨hle, s0, hs0⟩ := hww
  calc g.psi w = ∑ s, g.c (ι s) * w s := hι.symm
    _ < ∑ s, g.c (ι s) * w' s :=
      Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (g.pos _).le)
        ⟨s0, Finset.mem_univ _, mul_lt_mul_of_pos_left hs0 (g.pos _)⟩
    _ ≤ g.psi w' := g.sum_le_psi w' ι

theorem psi_max_le [NeZero N] {p : ℕ} (hG : ConditionG N g.c p) {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s)
    {e : ℝ} (he : 0 ≤ e) : g.psi (fun s => max (w s) e) ≤ g.psi w + 2 * g.first * e := by
  classical
  have hsum : ∑ j, g.c j ≤ 2 * g.first := by
    have h0 := g.sum_lt_of_conditionG p hG 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
    have hfe : Finset.univ.erase (0 : Fin N) = Finset.univ.filter (fun j => (0 : Fin N) < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      exact (Fin.pos_iff_ne_zero' j).symm
    rw [hfe]
    unfold first
    linarith
  have hfirst : 0 < g.first := g.pos 0
  rcases isEmpty_or_nonempty (σ ↪ Fin N) with hE | hE
  · simp only [psi, Real.iSup_of_isEmpty]
    positivity
  · refine ciSup_le fun ι => ?_
    have h1 : ∑ s, g.c (ι s) * max (w s) e ≤ ∑ s, g.c (ι s) * w s + e * ∑ s, g.c (ι s) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have hm : max (w s) e ≤ w s + e := max_le (by linarith) (by linarith [hw s])
      nlinarith [g.pos (ι s)]
    have h2 : ∑ s, g.c (ι s) ≤ ∑ j, g.c j := by
      have hmap := Finset.sum_map Finset.univ ι g.c
      rw [← hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => (g.pos j).le
    have h3 := g.sum_le_psi w ι
    calc _ ≤ ∑ s, g.c (ι s) * w s + e * ∑ s, g.c (ι s) := h1
      _ ≤ g.psi w + e * (2 * g.first) :=
        add_le_add h3 (mul_le_mul_of_nonneg_left (h2.trans hsum) he)
      _ = g.psi w + 2 * g.first * e := by ring

theorem psi_comp_equiv (e : τ ≃ σ) (w : σ → ℝ) : g.psi (w ∘ e) = g.psi w := by
  classical
  unfold psi
  let E : (σ ↪ Fin N) ≃ (τ ↪ Fin N) := Equiv.embeddingCongr e.symm (Equiv.refl _)
  rw [← E.iSup_comp]
  refine iSup_congr fun κ => ?_
  show ∑ t, g.c (κ (e t)) * w (e t) = _
  exact e.sum_comp (fun s => g.c (κ s) * w s)

theorem psi_sum_elim_zero {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (h : Fintype.card σ + Fintype.card τ ≤ N) : g.psi (Sum.elim w (0 : τ → ℝ)) = g.psi w := by
  classical
  clear hw
  have hne : Nonempty (σ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin]; omega)
  have hne' : Nonempty (σ ⊕ τ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin, Fintype.card_sum]; omega)
  apply le_antisymm
  · refine ciSup_le fun ι => ?_
    have hι : ∑ x, g.c (ι x) * Sum.elim w (0 : τ → ℝ) x =
        ∑ s, g.c ((Function.Embedding.inl.trans ι) s) * w s := by
      rw [Fintype.sum_sum_type]
      simp
    rw [hι]
    exact g.sum_le_psi w _
  · refine ciSup_le fun κ => ?_
    obtain ⟨ι, hι⟩ : ∃ ι : σ ⊕ τ ↪ Fin N, ∀ s, ι (Sum.inl s) = κ s := by
      let S : Finset (Fin N) := (Finset.univ.map κ)ᶜ
      have hc : Fintype.card τ ≤ Fintype.card S := by
        rw [Fintype.card_coe, Finset.card_compl, Finset.card_map, Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨μ⟩ := Function.Embedding.nonempty_of_card_le hc
      refine ⟨⟨Sum.elim κ (fun t => (μ t).1),
        κ.injective.sumElim (Subtype.val_injective.comp μ.injective) fun s t hst => ?_⟩,
        fun s => rfl⟩
      have hmem := (μ t).2
      simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
        not_exists] at hmem
      exact hmem s hst
    have hsum : ∑ x, g.c (ι x) * Sum.elim w (0 : τ → ℝ) x = ∑ s, g.c (κ s) * w s := by
      rw [Fintype.sum_sum_type]
      simp [hι]
    rw [← hsum]
    exact g.sum_le_psi _ ι

private theorem gaugeACC_exists_sorting (w : σ → ℝ) (h : Fintype.card σ ≤ N) :
    ∃ e : σ ↪ Fin N, (∀ s t, e s < e t → w t ≤ w s) ∧ ∀ s, (e s : ℕ) < Fintype.card σ := by
  classical
  let q := Fintype.equivFin σ
  let f : Fin (Fintype.card σ) → ℝᵒᵈ := fun i => OrderDual.toDual (w (q.symm i))
  have hmono := Tuple.monotone_sort f
  let e0 : σ → Fin N := fun s => Fin.castLE h ((Tuple.sort f).symm (q s))
  have hinj : Function.Injective e0 := fun s t hst =>
    q.injective ((Tuple.sort f).symm.injective (Fin.castLE_injective h hst))
  refine ⟨⟨e0, hinj⟩, fun s t hst => ?_, fun s => ((Tuple.sort f).symm (q s)).isLt⟩
  have hlt : (Tuple.sort f).symm (q s) < (Tuple.sort f).symm (q t) := by
    exact hst
  have hft := hmono hlt.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply, f, Equiv.symm_apply_apply,
    OrderDual.toDual_le_toDual] at hft
  exact hft

private theorem gaugeACC_psi_eq_sorted (h : Fintype.card σ ≤ N) {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) :
    ∃ e : σ ↪ Fin N, (∀ s t, e s < e t → w t ≤ w s) ∧ (∀ s, (e s : ℕ) < Fintype.card σ) ∧
      g.psi w = ∑ s, g.c (e s) * w s := by
  obtain ⟨e, he, hi⟩ := gaugeACC_exists_sorting w h
  exact ⟨e, he, hi, g.psi_eq_sum_of_antitone hw e he hi⟩

private theorem gaugeACC_sum_reindex (e : σ ↪ Fin N) (u : σ → ℝ) :
    ∑ s, g.c (e s) * u s = ∑ j, g.c j * ∑ s, (if e s = j then u s else 0) := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Finset.sum_ite_eq]

private theorem gaugeACC_eq_of_sum_eq (Q Q' : Fin N → ℚ)
    (hQ : ∑ j, g.c j * (Q j : ℝ) = ∑ j, g.c j * (Q' j : ℝ)) : Q = Q' := by
  have key : ∑ j, (fun j => Q j - Q' j) j • g.c j = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_comm] using hQ
  funext j
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 g.linearIndependent _ key j)

private theorem gaugeACC_spread (e : σ ↪ Fin N) (q : σ → ℚ) :
    (∀ s, (∑ s', if e s' = e s then q s' else 0) = q s) ∧
      ∀ j, (∀ s, e s ≠ j) → (∑ s', if e s' = j then q s' else 0) = 0 := by
  refine ⟨fun s => ?_, fun j hj => Finset.sum_eq_zero fun s _ => if_neg (hj s)⟩
  rw [Finset.sum_eq_single s (fun b _ hb => if_neg fun h => hb (e.injective h)) (by simp)]
  simp

theorem psi_eq_psi_of_rational {w : σ → ℝ} {w' : τ → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : ∀ t, 0 ≤ w' t)
    (hq : ∀ s, ∃ q : ℚ, w s = q) (hq' : ∀ t, ∃ q : ℚ, w' t = q) (h : Fintype.card σ ≤ N)
    (h' : Fintype.card τ ≤ N) (hψ : g.psi w = g.psi w') :
    ∃ e : {s // 0 < w s} ≃ {t // 0 < w' t}, ∀ s, w' (e s) = w s := by
  classical
  obtain ⟨e, -, -, hpsi⟩ := gaugeACC_psi_eq_sorted g h hw
  obtain ⟨e', -, -, hpsi'⟩ := gaugeACC_psi_eq_sorted g h' hw'
  choose q hq using hq
  choose q' hq' using hq'
  set W : Fin N → ℚ := fun j => ∑ s, if e s = j then q s else 0 with hW
  set W' : Fin N → ℚ := fun j => ∑ t, if e' t = j then q' t else 0 with hW'
  have hWe : ∀ s, W (e s) = q s := (gaugeACC_spread e q).1
  have hW'e : ∀ t, W' (e' t) = q' t := (gaugeACC_spread e' q').1
  have hW'out : ∀ j, (∀ t, e' t ≠ j) → W' j = 0 := (gaugeACC_spread e' q').2
  have hWout : ∀ j, (∀ s, e s ≠ j) → W j = 0 := (gaugeACC_spread e q).2
  have hsumW : ∑ j, g.c j * (W j : ℝ) = g.psi w := by
    rw [hpsi, gaugeACC_sum_reindex g e w]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hW, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, ← hq]
  have hsumW' : ∑ j, g.c j * (W' j : ℝ) = g.psi w' := by
    rw [hpsi', gaugeACC_sum_reindex g e' w']
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hW', Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, ← hq']
  have hWW : W = W' := gaugeACC_eq_of_sum_eq g W W' (by rw [hsumW, hsumW', hψ])
  have hval : ∀ s t, e' t = e s → w' t = w s := by
    intro s t hst
    rw [hq s, hq' t, ← hW'e t, hst, ← hWW, hWe]
  have hpos : ∀ s, 0 < w s → ∃ t, e' t = e s := by
    intro s hs
    by_contra hne
    push Not at hne
    have h0 := hW'out (e s) hne
    rw [← hWW, hWe] at h0
    rw [hq s, h0] at hs
    simp at hs
  have hpos' : ∀ t, 0 < w' t → ∃ s, e s = e' t := by
    intro t ht
    by_contra hne
    push Not at hne
    have h0 := hWout (e' t) hne
    rw [hWW, hW'e] at h0
    rw [hq' t, h0] at ht
    simp at ht
  choose F hF using hpos
  let Φ : {s // 0 < w s} → {t // 0 < w' t} := fun s =>
    ⟨F s s.2, by rw [hval s (F s s.2) (hF s s.2)]; exact s.2⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun s₁ s₂ h12 => Subtype.ext (e.injective ?_), fun t => ?_⟩
    · have h12' : F s₁ s₁.2 = F s₂ s₂.2 := congrArg Subtype.val h12
      rw [← hF s₁ s₁.2, ← hF s₂ s₂.2, h12']
    · obtain ⟨s, hs⟩ := hpos' t t.2
      have hws : 0 < w s := by rw [← hval s t hs.symm]; exact t.2
      refine ⟨⟨s, hws⟩, Subtype.ext (e'.injective ?_)⟩
      show e' (F s hws) = e' t
      rw [hF s hws, hs]
  refine ⟨Equiv.ofBijective Φ hΦ, fun s => ?_⟩
  show w' (F s s.2) = w s
  exact hval s (F s s.2) (hF s s.2)

private theorem gaugeACC_exponentWeight_mono {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) {b b' : σ →₀ ℕ}
    (hb : b ≤ b') : exponentWeight w b ≤ exponentWeight w b' := by
  unfold exponentWeight
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finsupp.le_def.1 hb s) (hw s)

private theorem gaugeACC_exists_finset {EE : Set ((σ →₀ ℕ) × ℕ)}
    (hEE : ∃ μ : ℕ, ∀ x ∈ EE, x.2 ≤ μ) :
    ∃ F : Finset ((σ →₀ ℕ) × ℕ), ↑F ⊆ EE ∧
      gaugePolytope (F : Set ((σ →₀ ℕ) × ℕ)) = gaugePolytope EE := by
  classical
  obtain ⟨μ, hμ⟩ := hEE
  let S : Set ((σ →₀ ℕ) × ℕ) := ⋃ l ∈ Set.Iic μ,
    (fun b => (b, l)) '' {b | Minimal (fun b => (b, l) ∈ EE) b}
  have hS : S.Finite := by
    refine (Set.finite_Iic μ).biUnion fun l _ => Set.Finite.image _ ?_
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hxy hle
    exact hxy (le_antisymm hle (hy.2 hx.1 hle))
  have hsub : ↑hS.toFinset ⊆ EE := by
    intro x hx
    rw [Set.Finite.coe_toFinset] at hx
    obtain ⟨l, -, b, hb, rfl⟩ := Set.mem_iUnion₂.1 hx
    exact hb.1
  refine ⟨hS.toFinset, hsub, ?_⟩
  ext w
  constructor
  · rintro ⟨hbox, hF⟩
    refine ⟨hbox, fun x hx => ?_⟩
    obtain ⟨b0, hb0le, hb0⟩ :=
      exists_minimal_le_of_wellFoundedLT (fun b => (b, x.2) ∈ EE) x.1 hx
    have hmem : (b0, x.2) ∈ (hS.toFinset : Set ((σ →₀ ℕ) × ℕ)) := by
      rw [Set.Finite.coe_toFinset]
      exact Set.mem_iUnion₂.2 ⟨x.2, Set.mem_Iic.2 (hμ x hx), b0, hb0, rfl⟩
    exact (hF _ hmem).trans (gaugeACC_exponentWeight_mono (fun s => (hbox s).1) hb0le)
  · rintro ⟨hbox, hE⟩
    exact ⟨hbox, fun x hx => hE x (hsub hx)⟩

private theorem gaugeACC_isCompact (EE : Set ((σ →₀ ℕ) × ℕ)) : IsCompact (gaugePolytope EE) := by
  have hsub : gaugePolytope EE ⊆ Set.univ.pi fun _ : σ => Set.Icc (0 : ℝ) 1 :=
    fun w hw s _ => ⟨(hw.1 s).1, (hw.1 s).2⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {w : σ → ℝ | ∀ s, 0 ≤ w s ∧ w s ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => (isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_le (continuous_apply s) continuous_const)
  have h2 : IsClosed {w : σ → ℝ | ∀ x ∈ EE, (x.2 : ℝ) ≤ exponentWeight w x.1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    unfold exponentWeight
    fun_prop
  exact h1.inter h2

private theorem gaugeACC_convex (EE : Set ((σ →₀ ℕ) × ℕ)) : Convex ℝ (gaugePolytope EE) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s => ?_, fun z hz => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 s).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 s).2 hb
    constructor
    · nlinarith [mul_nonneg ha (hx.1 s).1, mul_nonneg hb (hy.1 s).1]
    · linarith
  · have hlin : exponentWeight (a • x + b • y) z.1 =
        a * exponentWeight x z.1 + b * exponentWeight y z.1 := by
      unfold exponentWeight
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
    have h3 : (z.2 : ℝ) = a * z.2 + b * z.2 := by rw [← add_mul, hab, one_mul]
    linarith

private theorem gaugeACC_exists_min {EE : Set ((σ →₀ ℕ) × ℕ)} (hne : (gaugePolytope EE).Nonempty) :
    ∃ w ∈ gaugePolytope EE, ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w' := by
  obtain ⟨w, hw, hmin⟩ :=
    (gaugeACC_isCompact EE).exists_isMinOn hne (g.psi_continuous).continuousOn
  exact ⟨w, hw, fun w' hw' => hmin hw'⟩

private theorem gaugeACC_eventually_nonneg (a l : ℝ) (ha : 0 ≤ a) (hal : a = 0 → l = 0) :
    ∀ᶠ ε in nhds (0 : ℝ), 0 ≤ a + ε * l := by
  rcases ha.lt_or_eq with ha | ha
  · have hc : Continuous fun ε : ℝ => a + ε * l := by fun_prop
    exact ((hc.tendsto' 0 a (by simp)).eventually (lt_mem_nhds ha)).mono fun ε h => h.le
  · have hl := hal ha.symm
    exact Filter.Eventually.of_forall fun ε => by rw [← ha, hl]; simp

private theorem gaugeACC_rat_of_injective {K : Type*} [Fintype K] (A : Matrix K σ ℚ) (r : K → ℚ)
    (w : σ → ℝ) (hw : ∀ k, ∑ s, (A k s : ℝ) * w s = r k)
    (hA : ∀ d : σ → ℚ, (∀ k, ∑ s, A k s * d s = 0) → d = 0) : ∀ s, ∃ q : ℚ, w s = q := by
  classical
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro d hd
    apply hA d
    intro k
    have hk := congrFun hd k
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using hk
  obtain ⟨G, hG⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective hker
  set B := LinearMap.toMatrix' G
  have hBA : B * A = 1 := by
    have h0 := congrArg LinearMap.toMatrix' hG
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h0
  have hBA' : B.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, hBA]
    simp
  have hAw : Matrix.mulVec (A.map (Rat.castHom ℝ)) w = fun k => (r k : ℝ) := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using hw k
  intro s
  refine ⟨Matrix.mulVec B r s, ?_⟩
  have h1 : w = Matrix.mulVec (B.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ)) w := by
    rw [hBA', Matrix.one_mulVec]
  rw [h1, ← Matrix.mulVec_mulVec, hAw]
  exact (RingHom.map_mulVec (Rat.castHom ℝ) B r s).symm

private theorem gaugeACC_rational_finset (h : Fintype.card σ ≤ N) (F : Finset ((σ →₀ ℕ) × ℕ))
    {w : σ → ℝ} (hw : w ∈ gaugePolytope (F : Set ((σ →₀ ℕ) × ℕ)))
    (hmin : ∀ w' ∈ gaugePolytope (F : Set ((σ →₀ ℕ) × ℕ)), g.psi w ≤ g.psi w') :
    ∀ s, ∃ q : ℚ, w s = q := by
  classical
  have hw0 : ∀ s, 0 ≤ w s := fun s => (hw.1 s).1
  obtain ⟨e, he, hi, hpsi⟩ := gaugeACC_psi_eq_sorted g h hw0
  let K1 := {x : F // ((x.1.2 : ℕ) : ℝ) = exponentWeight w x.1.1}
  let K2 := {s : σ // w s = 0}
  let K3 := {s : σ // w s = 1}
  let K4 := {p : σ × σ // w p.1 = w p.2}
  let A : Matrix (K1 ⊕ K2 ⊕ K3 ⊕ K4) σ ℚ := Matrix.of (Sum.elim
    (fun x s => ((x.1.1.1 s : ℕ) : ℚ))
    (Sum.elim (fun s0 s => if s = s0.1 then 1 else 0)
      (Sum.elim (fun s0 s => if s = s0.1 then 1 else 0)
        (fun p s => (if s = p.1.1 then 1 else 0) - (if s = p.1.2 then 1 else 0)))))
  let r : K1 ⊕ K2 ⊕ K3 ⊕ K4 → ℚ := Sum.elim (fun x => ((x.1.1.2 : ℕ) : ℚ))
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
  apply gaugeACC_rat_of_injective A r w
  · rintro (x | s0 | s0 | p)
    · simp only [A, r, Matrix.of_apply, Sum.elim_inl, Rat.cast_natCast]
      exact x.2.symm
    · simp [A, r, apply_ite (Rat.cast : ℚ → ℝ), ite_mul, s0.2]
    · simp [A, r, apply_ite (Rat.cast : ℚ → ℝ), ite_mul, s0.2]
    · simp [A, r, apply_ite (Rat.cast : ℚ → ℝ), ite_mul, sub_mul, Finset.sum_sub_distrib, p.2]
  · intro d hd
    have hdF : ∀ x ∈ F, ((x.2 : ℕ) : ℝ) = exponentWeight w x.1 →
        ∑ s, ((x.1 s : ℕ) : ℝ) * (d s : ℝ) = 0 := by
      intro x hx ht
      have hk := hd (Sum.inl ⟨⟨x, hx⟩, ht⟩)
      simp only [A, Matrix.of_apply, Sum.elim_inl] at hk
      exact_mod_cast hk
    have hd0 : ∀ s, w s = 0 → d s = 0 := by
      intro s hs
      have hk := hd (Sum.inr (Sum.inl ⟨s, hs⟩))
      simpa [A] using hk
    have hd1 : ∀ s, w s = 1 → d s = 0 := by
      intro s hs
      have hk := hd (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩)))
      simpa [A] using hk
    have hdeq : ∀ s t, w s = w t → d s = d t := by
      intro s t hst
      have hk := hd (Sum.inr (Sum.inr (Sum.inr ⟨(s, t), hst⟩)))
      simp [A, sub_mul, Finset.sum_sub_distrib] at hk
      linarith
    set D : σ → ℝ := fun s => (d s : ℝ) with hD
    let v : ℝ → σ → ℝ := fun ε s => w s + ε * D s
    have hEW : ∀ ε (b : σ →₀ ℕ),
        exponentWeight (v ε) b = exponentWeight w b + ε * ∑ s, (b s : ℝ) * D s := by
      intro ε b
      unfold exponentWeight
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [v]; ring
    have hC : ∀ᶠ ε in nhds (0 : ℝ), (∀ x ∈ F, ((x.2 : ℕ) : ℝ) ≤ exponentWeight (v ε) x.1) ∧
        (∀ s, 0 ≤ v ε s) ∧ (∀ s, v ε s ≤ 1) ∧ (∀ s t, e s < e t → v ε t ≤ v ε s) := by
      refine ((Filter.eventually_all_finset F).2 fun x hx => ?_).and
        ((Filter.eventually_all.2 fun s => ?_).and ((Filter.eventually_all.2 fun s => ?_).and
          (Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun t => ?_)))
      · have hev := gaugeACC_eventually_nonneg (exponentWeight w x.1 - x.2)
          (∑ s, (x.1 s : ℝ) * D s) (by linarith [hw.2 x hx]) (fun h0 => hdF x hx (by linarith))
        exact hev.mono fun ε hε => by rw [hEW]; linarith
      · have hev := gaugeACC_eventually_nonneg (w s) (D s) (hw0 s)
          (fun h0 => by simp [hD, hd0 s h0])
        exact hev.mono fun ε hε => by simpa [v] using hε
      · have hev := gaugeACC_eventually_nonneg (1 - w s) (-D s) (by linarith [(hw.1 s).2])
          (fun h0 => by simp [hD, hd1 s (by linarith)])
        exact hev.mono fun ε hε => by simp only [v]; simp only [mul_neg] at hε; linarith
      · by_cases hst : e s < e t
        · have hev := gaugeACC_eventually_nonneg (w s - w t) (D s - D t)
            (by linarith [he s t hst]) (fun h0 => by simp [hD, hdeq s t (by linarith)])
          exact hev.mono fun ε hε _ => by simp only [v]; simp only [mul_sub] at hε; linarith
        · exact Filter.Eventually.of_forall fun ε h => absurd h hst
    obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1 hC
    have hval : ∀ ε : ℝ, dist ε 0 < δ → 0 ≤ ε * ∑ s, g.c (e s) * D s := by
      intro ε hε
      obtain ⟨h1, h2, h3, h4⟩ := hδC hε
      have hmem : v ε ∈ gaugePolytope (F : Set ((σ →₀ ℕ) × ℕ)) :=
        ⟨fun s => ⟨h2 s, h3 s⟩, fun x hx => h1 x hx⟩
      have hψv : g.psi (v ε) = ∑ s, g.c (e s) * v ε s := g.psi_eq_sum_of_antitone h2 e h4 hi
      have hle := hmin _ hmem
      have hexp : ∑ s, g.c (e s) * v ε s = g.psi w + ε * ∑ s, g.c (e s) * D s := by
        rw [hpsi, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [v]; ring
      linarith
    have hS : ∑ s, g.c (e s) * D s = 0 := by
      have hp1 : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
      have hp2 : dist (-(δ / 2)) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith
      have a1 := hval _ hp1
      have a2 := hval _ hp2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith
      · nlinarith
    have hQ := gaugeACC_eq_of_sum_eq g (fun j => ∑ s, if e s = j then d s else 0) 0 (by
      simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, Finset.sum_const_zero]
      rw [← hS, gaugeACC_sum_reindex g e D]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, hD])
    funext s
    have h2 : (∑ s', if e s' = e s then d s' else 0) = 0 := congrFun hQ (e s)
    rw [(gaugeACC_spread e d).1 s] at h2
    exact h2

private theorem gaugeACC_rational (h : Fintype.card σ ≤ N) {EE : Set ((σ →₀ ℕ) × ℕ)}
    (hEE : ∃ μ : ℕ, ∀ x ∈ EE, x.2 ≤ μ) {w : σ → ℝ} (hw : w ∈ gaugePolytope EE)
    (hmin : ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w') : ∀ s, ∃ q : ℚ, w s = q := by
  obtain ⟨F, -, hF⟩ := gaugeACC_exists_finset hEE
  rw [← hF] at hw hmin
  exact gaugeACC_rational_finset g h F hw hmin

theorem existsUnique_isMinOn_gaugePolytope (h : Fintype.card σ ≤ N)
    {EE : Set ((σ →₀ ℕ) × ℕ)} (hEE : ∃ μ : ℕ, ∀ x ∈ EE, x.2 ≤ μ)
    (hne : (gaugePolytope EE).Nonempty) :
    ∃! w, w ∈ gaugePolytope EE ∧ ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w' := by
  obtain ⟨w, hw, hmin⟩ := gaugeACC_exists_min g hne
  refine ⟨w, ⟨hw, hmin⟩, fun w₂ hw₂' => ?_⟩
  obtain ⟨hw₂, hmin₂⟩ := hw₂'
  by_contra hne2
  obtain ⟨s, hs⟩ : ∃ s, w₂ s ≠ w s := by
    by_contra hc
    push Not at hc
    exact hne2 (funext hc)
  set t : ℝ := √2 / 2 with ht_def
  have ht : Irrational t := by
    have h2 := irrational_sqrt_two.div_natCast (m := 2) two_ne_zero
    rwa [Nat.cast_ofNat] at h2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one two_pos]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  let v : σ → ℝ := (1 - t) • w + t • w₂
  have hv : v ∈ gaugePolytope EE := gaugeACC_convex EE hw hw₂ (by linarith) ht0 (by ring)
  have hψv : g.psi v ≤ g.psi w := by
    have hc := (g.psi_convexOn (σ := σ)).2 (Set.mem_univ w) (Set.mem_univ w₂)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
    have h2 := hmin₂ w hw
    simp only [smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left h2 ht0]
  have hvmin : ∀ w' ∈ gaugePolytope EE, g.psi v ≤ g.psi w' := fun w' hw' =>
    hψv.trans (hmin w' hw')
  obtain ⟨qv, hqv⟩ := gaugeACC_rational g h hEE hv hvmin s
  obtain ⟨q1, hq1⟩ := gaugeACC_rational g h hEE hw hmin s
  obtain ⟨q2, hq2⟩ := gaugeACC_rational g h hEE hw₂ hmin₂ s
  apply ht
  have hvs : v s = (1 - t) * w s + t * w₂ s := by simp [v, smul_eq_mul]
  refine ⟨(qv - q1) / (q2 - q1), ?_⟩
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_sub, ← hqv, ← hq1, ← hq2, hvs,
    div_eq_iff (sub_ne_zero.2 hs)]
  ring

theorem rational_of_isMinOn_gaugePolytope (h : Fintype.card σ ≤ N) {EE : Set ((σ →₀ ℕ) × ℕ)}
    (hEE : ∃ μ : ℕ, ∀ x ∈ EE, x.2 ≤ μ) {w : σ → ℝ} (hw : w ∈ gaugePolytope EE) (hmin : ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w') :
    ∀ s, ∃ q : ℚ, w s = q :=
  gaugeACC_rational g h hEE hw hmin

theorem costSet_mono {μ μ' : ℕ} (h : μ ≤ μ') : g.costSet μ ⊆ g.costSet μ' := by
  rintro c ⟨n, hn, EE, hEE, hc⟩
  exact ⟨n, hn, EE, fun x hx => ⟨(hEE x hx).1, (hEE x hx).2.trans h⟩, hc⟩

private theorem gaugeACC_upper_subseq (μ : ℕ) {n : ℕ} (U : ℕ → ℕ → Set (Fin n →₀ ℕ))
    (hU : ∀ i l, IsUpperSet (U i l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l ≤ μ, ∀ i j, i ≤ j → U (φ j) l ⊆ U (φ i) l := by
  induction μ with
  | zero =>
    obtain ⟨φ, hφ, h⟩ := upperSet_exists_antitone_subseq (fun i => U i 0) (fun i => hU i 0)
    exact ⟨φ, hφ, fun l hl i j hij => by rw [Nat.le_zero.1 hl]; exact h i j hij⟩
  | succ m ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    obtain ⟨φ₂, hφ₂, h'⟩ :=
      upperSet_exists_antitone_subseq (fun i => U (φ i) (m + 1)) (fun i => hU _ _)
    refine ⟨φ ∘ φ₂, hφ.comp hφ₂, fun l hl i j hij => ?_⟩
    rcases Nat.lt_or_ge l (m + 1) with hlt | hge
    · exact h l (Nat.lt_succ_iff.1 hlt) (φ₂ i) (φ₂ j) (hφ₂.monotone hij)
    · rw [le_antisymm hl hge]
      exact h' i j hij

private theorem gaugeACC_not_strictMono_fixed (μ n : ℕ) (b : ℕ → ℝ) (hb : StrictMono b)
    (EE : ℕ → Set ((Fin n →₀ ℕ) × ℕ)) (hEE : ∀ i, ∀ x ∈ EE i, x.2 ≤ μ)
    (hc : ∀ i, IsLeast (g.psi '' gaugePolytope (EE i)) (b i)) : False := by
  let U : ℕ → ℕ → Set (Fin n →₀ ℕ) := fun i l => {b' | ∃ b₀, (b₀, l) ∈ EE i ∧ b₀ ≤ b'}
  have hU : ∀ i l, IsUpperSet (U i l) := fun i l x y hxy hx => by
    obtain ⟨b₀, hb₀, hle⟩ := hx
    exact ⟨b₀, hb₀, hle.trans hxy⟩
  obtain ⟨φ, hφ, hsub⟩ := gaugeACC_upper_subseq μ U hU
  have hP : gaugePolytope (EE (φ 0)) ⊆ gaugePolytope (EE (φ 1)) := by
    rintro w ⟨hbox, hcon⟩
    refine ⟨hbox, fun x hx => ?_⟩
    have hxU : x.1 ∈ U (φ 1) x.2 := ⟨x.1, hx, le_rfl⟩
    obtain ⟨b₀, hb₀, hle⟩ := hsub x.2 (hEE _ x hx) 0 1 zero_le_one hxU
    exact (hcon _ hb₀).trans (gaugeACC_exponentWeight_mono (fun s => (hbox s).1) hle)
  obtain ⟨⟨w, hw, hwv⟩, -⟩ := hc (φ 0)
  have h1 := (hc (φ 1)).2 ⟨w, hP hw, hwv⟩
  have h2 := hb (hφ zero_lt_one)
  linarith

theorem costSet_not_strictMono (μ : ℕ) : ¬ ∃ a : ℕ → ℝ, StrictMono a ∧ ∀ i, a i ∈ g.costSet μ := by
  rintro ⟨a, ha, hmem⟩
  let C : ℕ → Set ℝ := fun n => {c | ∃ EE : Set ((Fin n →₀ ℕ) × ℕ),
    (∀ x ∈ EE, 1 ≤ x.2 ∧ x.2 ≤ μ) ∧ IsLeast (g.psi '' gaugePolytope EE) c}
  have hC : ∀ i, ∃ n, n ≤ N ∧ a i ∈ C n := by
    intro i
    obtain ⟨n, hn, EE, hEE, hc⟩ := hmem i
    exact ⟨n, hn, EE, hEE, hc⟩
  choose n hn hnC using hC
  obtain ⟨m, hm⟩ :=
    Finite.exists_infinite_fiber (fun i => (⟨n i, Nat.lt_succ_of_le (hn i)⟩ : Fin (N + 1)))
  have hfreq : ∃ᶠ i in Filter.atTop,
      (⟨n i, Nat.lt_succ_of_le (hn i)⟩ : Fin (N + 1)) = m :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hm)
  obtain ⟨φ, hφ, hφm⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hCm : ∀ k, a (φ k) ∈ C m := by
    intro k
    have hk : n (φ k) = m := congrArg Fin.val (hφm k)
    have hk' := hnC (φ k)
    rw [hk] at hk'
    exact hk'
  choose EE hEE hc using hCm
  exact gaugeACC_not_strictMono_fixed g μ m (a ∘ φ) (ha.comp hφ) EE
    (fun i x hx => (hEE i x hx).2) hc

theorem exists_lt_forall_costSet_notMem_Ioo (μ : ℕ) (c : ℝ) :
    ∃ c' < c, ∀ x ∈ g.costSet μ, x ∉ Set.Ioo c' c := by
  by_contra hcon
  push Not at hcon
  choose F hF hFI using fun c' : {x : ℝ // x < c} => hcon c'.1 c'.2
  let sq : ℕ → {x : ℝ // x < c} := fun k =>
    Nat.rec ⟨c - 1, by linarith⟩ (fun _ s => ⟨F s, (hFI s).2⟩) k
  apply g.costSet_not_strictMono μ
  refine ⟨fun k => (sq (k + 1)).1, strictMono_nat_of_lt_succ fun k => ?_, fun k => hF (sq k)⟩
  exact (hFI (sq (k + 1))).1

end Gauge

theorem gaugePolytope_exists_finset {σ : Type*} [Fintype σ] {EE : Set ((σ →₀ ℕ) × ℕ)}
    (hEE : ∃ μ : ℕ, ∀ x ∈ EE, x.2 ≤ μ) :
    ∃ F : Finset ((σ →₀ ℕ) × ℕ), ↑F ⊆ EE ∧ gaugePolytope (F : Set ((σ →₀ ℕ) × ℕ)) =
      gaugePolytope EE :=
  Gauge.gaugeACC_exists_finset hEE

end LargeCharacteristic

end
