import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionRootsClose
import LargeCharacteristic.LimitLemma.RootData

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma Polynomial
open scoped ENNReal NNReal

theorem reductionClose_value_mem_range {n : ℕ} {k : Type*} [Field k] (C : Centre (Fin n) k)
    (g : MvPowerSeries (Fin n) k) (x : ℝ) (hx : centreValuation C g = x) :
    x ∈ Set.range (exponentWeight C.w) := by
  classical
  have hg : g ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  have hφg : φ g ≠ 0 := fun h => hg (φ.injective (by rw [h, map_zero]))
  obtain ⟨b₀, hb₀⟩ : ∃ b, MvPowerSeries.coeff b (φ g) ≠ 0 := by
    by_contra h
    push Not at h
    exact hφg (MvPowerSeries.ext fun b => by rw [h b, map_zero])
  have hw : ∀ b : Fin n →₀ ℕ, 0 ≤ exponentWeight C.w b := fun b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)
  set T : Set ℝ := {t | ∃ b, MvPowerSeries.coeff b (φ g) ≠ 0 ∧ exponentWeight C.w b = t ∧
    t ≤ exponentWeight C.w b₀} with hT
  have hTfin : T.Finite := by
    refine (Centre.finite_exponentWeight_le C.w C.nonneg (exponentWeight C.w b₀)).subset ?_
    rintro t ⟨b, -, rfl, ht⟩
    exact ⟨⟨b, rfl⟩, ht⟩
  have hTne : T.Nonempty := ⟨_, b₀, hb₀, rfl, le_rfl⟩
  obtain ⟨m₀, hm₀T, hm₀min⟩ := Set.exists_min_image T id hTfin hTne
  obtain ⟨b₁, hb₁, hb₁w, -⟩ := hm₀T
  have hval : C.value g = ENNReal.ofReal m₀ := by
    rw [C.value_eq_iInf hφ]
    refine le_antisymm ?_ (le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_)
    · rw [← hb₁w]
      exact iInf₂_le b₁ hb₁
    · by_cases hbb : exponentWeight C.w b ≤ exponentWeight C.w b₀
      · exact hm₀min _ ⟨b, hb, rfl, hbb⟩
      · exact (hm₀min _ ⟨b₀, hb₀, rfl, le_rfl⟩).trans (not_le.1 hbb).le
  rw [centreValuation_apply, hval, reductionRoots_toWithTop_ofReal (by rw [← hb₁w]; exact hw b₁)]
    at hx
  have : m₀ = x := WithTop.coe_injective hx
  exact ⟨b₁, hb₁w.trans this⟩

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionClose_exists {m : ℕ} {ι : Type*} (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (i : ι) (hW : (F.map S.red).IsWeierstrass)
    (V : Centre (Fin (m + 1)) S.k) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (D : ℝ) (hD : 0 ≤ D)
    (hclose : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ θ' ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        ((1 + Z : ℝ) : WithTop ℝ) ≤ ν (θ - θ'))
    (L : S.Ser → ℕ → Prop)
    (hlift : ∀ a : S.Ser, MvPowerSeries.constantCoeff a = 0 → ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ 1 + Z →
      (∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        (s₀ : WithTop ℝ) ≤ ν (θ - algebraMap S.Ser (RootClosure S.Ser) a)) →
      ∀ e : ℕ, F.deg ≤ p ^ e → ∃ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 ∧
        (s₀ : WithTop ℝ) ≤ centreValuation (reductionShift V Z hZ) a' ∧ L (a + a') e)
    (hbound : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ a : S.Ser, MvPowerSeries.constantCoeff a = 0 → ∀ ts : ℝ, 0 < ts → ts < 1 + Z →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts →
      (∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
        ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts) →
      ∀ e : ℕ, F.deg ≤ p ^ e → L a e →
        1 + Z ≤ ts + (4 * D + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) / p)
    (s : ℝ) (hs : s < 1 + Z - 4 * D / p) :
    ∃ a : S.Ser, MvPowerSeries.constantCoeff a = 0 ∧
      ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        (s : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) := by
  classical
  set alg := algebraMap S.Ser (RootClosure S.Ser) with halg
  set C := reductionShift V Z hZ with hCdef
  have hpr : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hs1 : s < 1 + Z := by
    have : 0 ≤ 4 * D / p := by positivity
    linarith
  set rts := (((F.f i).map S.red).map alg).roots with hrts
  have hmonic : (((F.f i).map S.red).map alg).Monic := ((F.monic i).map _).map _
  have hcard : Multiset.card rts = F.deg := by
    rw [hrts, IsAlgClosed.card_roots_eq_natDegree, ((F.monic i).map _).natDegree_map,
      (F.monic i).natDegree_map, F.natDegree_eq i]
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ ∈ rts := by
    refine Multiset.exists_mem_of_ne_zero fun h => ?_
    rw [h, Multiset.card_zero] at hcard
    exact F.deg_pos.ne hcard

  suffices h : ∃ a, MvPowerSeries.constantCoeff a = 0 ∧ (s : WithTop ℝ) < ν (θ₀ - alg a) by
    obtain ⟨a, ha0, ha⟩ := h
    refine ⟨a, ha0, fun θ hθ => ?_⟩
    have h1 := hclose θ hθ θ₀ hθ₀
    have h2 : θ - alg a = (θ - θ₀) + (θ₀ - alg a) := by ring
    rw [h2]
    exact lt_of_lt_of_le (lt_min ((WithTop.coe_lt_coe.2 hs1).trans_le h1) ha) (ν.map_add _ _)
  by_contra hno
  push Not at hno

  have hreal : ∀ a, MvPowerSeries.constantCoeff a = 0 → ν (θ₀ - alg a) ≠ ⊤ := fun a ha =>
    ne_top_of_le_ne_top WithTop.coe_ne_top (hno a ha)
  set W₀ : Set ℝ := Set.range (exponentWeight C.w) ∩ Set.Iic s with hW₀
  have hW₀fin : W₀.Finite := Centre.finite_exponentWeight_le C.w C.nonneg s
  obtain ⟨a₀, ha₀0, ts, hts, hmax⟩ : ∃ a₀ : S.Ser, MvPowerSeries.constantCoeff a₀ = 0 ∧
      ∃ ts : ℝ, ν (θ₀ - alg a₀) = ts ∧
        ∀ a', MvPowerSeries.constantCoeff a' = 0 → ν (θ₀ - alg a') ≤ ts := by
    by_cases hout : ∃ a₁, MvPowerSeries.constantCoeff a₁ = 0 ∧
        ∃ t₁ : ℝ, ν (θ₀ - alg a₁) = t₁ ∧ t₁ ∉ W₀
    · obtain ⟨a₁, ha₁0, t₁, ht₁, ht₁W⟩ := hout
      refine ⟨a₁, ha₁0, t₁, ht₁, fun a' ha' => ?_⟩
      by_contra hlt
      push Not at hlt
      apply ht₁W
      have h1 : alg (a' - a₁) = (θ₀ - alg a₁) - (θ₀ - alg a') := by rw [map_sub]; ring
      have h2 : ν (alg (a' - a₁)) = t₁ := by
        rw [h1, AddValuation.map_sub_eq_of_lt_left ν (by rw [ht₁]; exact hlt), ht₁]
      rw [hν] at h2
      refine ⟨reductionClose_value_mem_range C _ t₁ h2, ?_⟩
      have := hno a₁ ha₁0
      rw [ht₁] at this
      exact_mod_cast this
    · push Not at hout
      set T : Set ℝ := {t | ∃ a, MvPowerSeries.constantCoeff a = 0 ∧ ν (θ₀ - alg a) = t}
        with hTdef
      have hTW : T ⊆ W₀ := by
        rintro t ⟨a, ha, hat⟩
        exact hout a ha t hat
      have hTne : T.Nonempty := by
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hreal 0 (map_zero _))
        exact ⟨t, 0, map_zero _, ht.symm⟩
      obtain ⟨t, ⟨a, ha, hat⟩, htmax⟩ := Set.exists_max_image T id (hW₀fin.subset hTW) hTne
      refine ⟨a, ha, t, hat, fun a' ha' => ?_⟩
      obtain ⟨t', ht'⟩ := WithTop.ne_top_iff_exists.1 (hreal a' ha')
      rw [← ht']
      exact WithTop.coe_le_coe.2 (htmax t' ⟨a', ha', ht'.symm⟩)
  have htss : ts ≤ s := by
    have := hno a₀ ha₀0
    rw [hts] at this
    exact_mod_cast this

  have hpos : 0 < ν θ₀ := by
    have hC : ∀ s, 0 < C.w s := fun s => add_pos_of_pos_of_nonneg (hVw s).1 hZ
    have hWP : IsWeierstrassPoly ((F.f i).map S.red) := by
      refine ⟨(F.monic i).map _, fun j hj => ?_⟩
      have h1 := congrArg (fun P => Polynomial.coeff P j) (hW i)
      simp only [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map,
        Polynomial.coeff_X_pow] at h1
      rw [(F.monic i).natDegree_map, F.natDegree_eq i] at hj
      rw [if_neg hj.ne] at h1
      rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, Polynomial.coeff_map]
      exact h1
    refine rootPolySeries_nuHat_root_pos C hC ν hν _ hWP θ₀ ?_
    have := (Polynomial.mem_roots hmonic.ne_zero).1 hθ₀
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at this
  have hts0 : 0 < ts := by
    have h1 := hmax 0 (map_zero _)
    rw [map_zero, sub_zero] at h1
    exact_mod_cast hpos.trans_le h1
  have hroots : ∀ θ ∈ rts, (ts : WithTop ℝ) ≤ ν (θ - alg a₀) := by
    intro θ hθ
    have h1 := hclose θ hθ θ₀ hθ₀
    have h2 : θ - alg a₀ = (θ - θ₀) + (θ₀ - alg a₀) := by ring
    rw [h2]
    refine le_trans (le_min ((WithTop.coe_le_coe.2 (by linarith)).trans h1) hts.ge)
      (ν.map_add _ _)
  have hbd : ∀ e : ℕ, F.deg ≤ p ^ e →
      1 + Z ≤ ts + (4 * D + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) / p := by
    intro e he
    obtain ⟨a', ha'0, ha'v, hL⟩ := hlift a₀ ha₀0 ts hts0 (by linarith) hroots e he
    have hval : ν (θ₀ - alg (a₀ + a')) = ts := by
      refine le_antisymm (hmax _ (by rw [map_add, ha₀0, ha'0, add_zero])) ?_
      have h1 : θ₀ - alg (a₀ + a') = (θ₀ - alg a₀) - alg a' := by rw [map_add]; ring
      rw [h1]
      refine le_trans (le_min hts.ge ?_) (ν.map_sub _ _)
      rw [hν]
      exact ha'v
    exact hbound θ₀ hθ₀ (a₀ + a') (by rw [map_add, ha₀0, ha'0, add_zero]) ts hts0
      (by linarith) hval (fun a' h => hval ▸ hmax a' h) e he hL
  set δ := 1 + Z - 4 * D / p - s with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (max (F.deg : ℝ) (2 * F.deg / (p * δ))) hp1
  have he1 : F.deg ≤ p ^ e := by
    have : (F.deg : ℝ) < (p : ℝ) ^ e := (le_max_left _ _).trans_lt he
    exact_mod_cast this.le
  have h1 := hbd e he1
  have hpe : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hpr.pos e
  have h2 : 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ) / p < δ := by
    rw [div_div, div_lt_iff₀ (mul_pos hpe hp0)]
    have h3 : 2 * (F.deg : ℝ) / (p * δ) < ((p ^ e : ℕ) : ℝ) := by
      push_cast
      exact (le_max_right _ _).trans_lt he
    rw [div_lt_iff₀ (mul_pos hp0 hδpos)] at h3
    nlinarith
  have h4 : (4 * D + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) / p =
      4 * D / p + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ) / p := by ring
  rw [h4] at h1
  linarith

end MonicSystem

end LargeCharacteristic

end
