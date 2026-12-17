import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

variable {σ k : Type*} [Fintype σ] [Field k]

private theorem centreIdeals_finite_plus (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ) :
    {b : σ →₀ ℕ | (∀ s, w s = 0 → b s = 0) ∧ exponentWeight w b ≤ a}.Finite := by
  classical
  refine ((Fintype.piFinset fun s => Finset.range (⌊a / w s⌋₊ + 1)).finite_toSet.image
    (fun f => Finsupp.equivFunOnFinite.symm f)).subset ?_
  rintro b ⟨hb0, hba⟩
  refine ⟨⇑b, ?_, Finsupp.equivFunOnFinite_symm_coe b⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro s
  rw [Finset.mem_range, Nat.lt_add_one_iff]
  rcases (hw s).lt_or_eq with hs | hs
  · apply Nat.le_floor
    rw [le_div_iff₀ hs]
    refine le_trans ?_ hba
    exact Finset.single_le_sum (f := fun t => (b t : ℝ) * w t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)) (Finset.mem_univ s)
  · rw [hb0 s hs.symm]
    exact Nat.zero_le _

private theorem centreIdeals_exponentWeight_filter (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (b : σ →₀ ℕ) : exponentWeight w (b.filter fun s => 0 < w s) = exponentWeight w b := by
  unfold exponentWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.filter_apply]
  split_ifs with hs
  · rfl
  · rw [le_antisymm (not_lt.1 hs) (hw s), mul_zero, mul_zero]

private theorem centreIdeals_familyMonomial_mem (C : Centre σ k) {f : σ → MvPowerSeries σ k}
    (hf : ∀ s, f s ∈ C.ideal (C.w s)) (b : σ →₀ ℕ) :
    familyMonomial f b ∈ C.ideal (exponentWeight C.w b) := by
  classical
  have hpow : ∀ s (n : ℕ), f s ^ n ∈ C.ideal (n * C.w s) := by
    intro s n
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul ih (hf s))
  have hprod : ∀ t : Finset σ, ∏ s ∈ t, f s ^ b s ∈ C.ideal (∑ s ∈ t, (b s : ℝ) * C.w s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (hpow x (b x)) ih)
  exact hprod Finset.univ

namespace Centre

variable (C : Centre σ k)

theorem ideal_eq_span_finset (a : ℝ) :
    ∃ t : Finset (σ →₀ ℕ), (∀ b ∈ t, a ≤ exponentWeight C.w b) ∧
      C.ideal a = Ideal.span (familyMonomial C.Y '' (t : Set (σ →₀ ℕ))) := by
  classical
  let U : Set (σ →₀ ℕ) := {b | a ≤ exponentWeight C.w b}
  let S : Set (σ →₀ ℕ) := {b | Minimal (· ∈ U) b}
  have hSfin : S.Finite := WellQuasiOrderedLE.finite_of_isAntichain fun x hx y hy hxy hle =>
    hxy (le_antisymm hle (hy.2 hx.1 hle))
  have hex : ∀ b ∈ U, ∃ m ∈ S, m ≤ b := fun b hb => by
    obtain ⟨m, hmb, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hb
    exact ⟨m, hm, hmb⟩
  refine ⟨hSfin.toFinset, fun b hb => (hSfin.mem_toFinset.1 hb).1, le_antisymm ?_ ?_⟩
  · rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm, hmb⟩ := hex b hb
    have e : familyMonomial C.Y b = familyMonomial C.Y (b - m) * familyMonomial C.Y m := by
      rw [← familyMonomial_add, tsub_add_cancel_of_le hmb]
    rw [SetLike.mem_coe, e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hSfin.mem_toFinset.2 hm, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact C.familyMonomial_mem_ideal (hSfin.mem_toFinset.1 hb).1

theorem finite_exponentWeight_le (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ) :
    (Set.range (exponentWeight w) ∩ Set.Iic a).Finite := by
  refine ((centreIdeals_finite_plus w hw a).image (exponentWeight w)).subset ?_
  rintro _ ⟨⟨b, rfl⟩, hba⟩
  refine ⟨b.filter fun s => 0 < w s, ⟨fun s hs => ?_, ?_⟩,
    centreIdeals_exponentWeight_filter w hw b⟩
  · rw [Finsupp.filter_apply, if_neg (by rw [hs]; exact lt_irrefl 0)]
  · rw [centreIdeals_exponentWeight_filter w hw b]
    exact hba

theorem ideal_eq_iInf_lt (a : ℝ) : C.ideal a = ⨅ (a' : ℝ) (_ : a' < a), C.ideal a' := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  apply le_antisymm
  · exact le_iInf₂ fun a' ha' => C.ideal_antitone ha'.le
  · intro g hg
    rw [C.mem_ideal_iff hφ]
    intro b hb
    by_contra hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hlt)
    have hgc : g ∈ C.ideal c := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hg c) hc2
    exact absurd ((C.mem_ideal_iff hφ c g).1 hgc b hb) (not_le.2 hc1)

theorem value_ne_top {g : MvPowerSeries σ k} (hg : g ≠ 0) : C.value g ≠ ⊤ := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.value_eq_iInf hφ]
  have hφg : φ g ≠ 0 := fun h => hg (φ.injective (by rw [h, map_zero]))
  obtain ⟨b, hb⟩ : ∃ b, coeff b (φ g) ≠ 0 := by
    by_contra h
    exact hφg (MvPowerSeries.ext fun b => by
      rw [map_zero]
      by_contra hb
      exact h ⟨b, hb⟩)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le b hb)

theorem ideal_mono_of_le (C' : Centre σ k) (hY : C.Y = C'.Y) (hw : ∀ s, C.w s ≤ C'.w s)
    (a : ℝ) : C.ideal a ≤ C'.ideal a := by
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, hY]
  exact C'.familyMonomial_mem_ideal (hb.trans (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hw s) (Nat.cast_nonneg _)))

theorem equiv_of_mem_ideal {Y' : σ → MvPowerSeries σ k} (hY' : IsParameters Y')
    (h : ∀ s, Y' s ∈ C.ideal (C.w s)) :
    (⟨Y', C.w, hY', C.nonneg⟩ : Centre σ k).Equiv C := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  obtain ⟨φ', hφ'⟩ := (isParameters_iff_isStraightenable Y').1 hY'
  let ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k := φ.trans φ'.symm
  have hψY : ∀ s, ψ (C.Y s) = Y' s := fun s => by
    show φ'.symm (φ (C.Y s)) = Y' s
    rw [hφ, AlgEquiv.symm_apply_eq, hφ']
  intro a
  have hmap : Ideal.map ψ (C.ideal a) = (⟨Y', C.w, hY', C.nonneg⟩ : Centre σ k).ideal a := by
    rw [Centre.ideal, Centre.ideal, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by simp only [familyMonomial, map_prod, map_pow, hψY]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, by simp only [familyMonomial, map_prod, map_pow, hψY]⟩
  have hle : (⟨Y', C.w, hY', C.nonneg⟩ : Centre σ k).ideal a ≤ C.ideal a := by
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact C.ideal_antitone hb (centreIdeals_familyMonomial_mem C h b)
  refine le_antisymm hle ?_
  have hJ : C.ideal a ≤ Ideal.comap ψ (C.ideal a) := by
    rw [← Ideal.map_le_iff_le_comap, hmap]
    exact hle
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Ideal (MvPowerSeries σ k),
      ∀ n, K n = (Ideal.comap ψ)^[n] (C.ideal a) := ⟨_, fun _ => rfl⟩
  have hK0 : K 0 = C.ideal a := by rw [hK]; rfl
  have hKs : ∀ n, K (n + 1) = Ideal.comap ψ (K n) := fun n => by
    rw [hK, hK, Function.iterate_succ_apply']
  have hmono : Monotone K := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero =>
      rw [hKs 0, hK0]
      exact hJ
    | succ n ih =>
      rw [hKs (n + 1), hKs n]
      rw [hKs n] at ih
      exact Ideal.comap_mono ih
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPowerSeries σ k) (MvPowerSeries σ k)) ⟨K, hmono⟩
  have hNN : K N = K (N + 1) := hN (N + 1) (Nat.le_succ N)
  have hinj : ∀ n, K (n + 1) = K (n + 1 + 1) → K n = K (n + 1) := fun n hn =>
    Ideal.comap_injective_of_surjective ψ ψ.surjective (by rw [← hKs, ← hKs]; exact hn)
  have hdown : ∀ m, K m = K (m + 1) → K 0 = K 1 := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih => exact fun hm => ih (hinj m hm)
  have h01 : C.ideal a = Ideal.comap ψ (C.ideal a) := by
    have := hdown N hNN
    rwa [hKs 0, hK0] at this
  have e : C.ideal a = Ideal.map ψ (C.ideal a) := by
    conv_lhs => rw [← Ideal.map_comap_of_surjective ψ ψ.surjective (C.ideal a)]
    rw [← h01]
  rw [← hmap]
  exact e.le

end Centre

private theorem centreIdeals_standard_mem_iff (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ)
    (g : MvPowerSeries σ k) :
    g ∈ (Centre.standard (k := k) w hw).ideal a ↔ ∀ b, coeff b g ≠ 0 → a ≤ exponentWeight w b :=
  (Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) a g

private theorem centreIdeals_coeff_sum (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : (σ →₀ ℕ) →₀ MvPowerSeries σ k) (h1 : ∀ b ∈ h.support, ∀ s, w s = 0 → b s = 0)
    (h2 : ∀ b (α : σ →₀ ℕ), coeff α (h b) ≠ 0 → ∀ s, 0 < w s → α s = 0) (β : σ →₀ ℕ) :
    coeff β (h.sum fun b c => c * monomial b 1) =
      coeff (β.filter fun s => ¬0 < w s) (h (β.filter fun s => 0 < w s)) := by
  classical
  rw [Finsupp.sum, map_sum]
  simp only [coeff_mul_monomial, mul_one]
  set βp := β.filter fun s => 0 < w s with hβp
  set β0 := β.filter fun s => ¬0 < w s with hβ0
  have hβ : βp + β0 = β := Finsupp.filter_add_filter_not β _
  have hle : βp ≤ β := by
    rw [← hβ]
    exact le_self_add
  have hsub : β - βp = β0 := by
    rw [← hβ, add_tsub_cancel_left]
  rw [Finset.sum_eq_single βp]
  · rw [if_pos hle, hsub]
  · intro b hb hne
    split_ifs with hbβ
    · by_contra hc
      apply hne
      ext s
      rw [hβp, Finsupp.filter_apply]
      have hbs : b s ≤ β s := hbβ s
      split_ifs with hs
      · have := h2 b _ hc s hs
        rw [Finsupp.tsub_apply] at this
        omega
      · exact h1 b hb s (le_antisymm (not_lt.1 hs) (hw s))
    · rfl
  · intro hnot
    rw [Finsupp.notMem_support_iff.1 hnot]
    simp

theorem Centre.standard_existsUnique_quotient (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ)
    (g : MvPowerSeries σ k) :
    ∃! h : (σ →₀ ℕ) →₀ MvPowerSeries σ k,
      (∀ b ∈ h.support, (∀ s, w s = 0 → b s = 0) ∧ exponentWeight w b < a) ∧
      (∀ b (α : σ →₀ ℕ), coeff α (h b) ≠ 0 → ∀ s, 0 < w s → α s = 0) ∧
      g - h.sum (fun b c => c * monomial b 1) ∈ (Centre.standard (k := k) w hw).ideal a := by
  classical
  let P : Set (σ →₀ ℕ) := {b | (∀ s, w s = 0 → b s = 0) ∧ exponentWeight w b < a}
  have hPfin : P.Finite :=
    (centreIdeals_finite_plus w hw a).subset fun b hb => ⟨hb.1, hb.2.le⟩
  let H : (σ →₀ ℕ) → MvPowerSeries σ k := fun b α =>
    if ∀ s, 0 < w s → α s = 0 then coeff (α + b) g else 0
  have hH : ∀ b α, coeff α (H b) = if ∀ s, 0 < w s → α s = 0 then coeff (α + b) g else 0 :=
    fun _ _ => rfl
  let h : (σ →₀ ℕ) →₀ MvPowerSeries σ k :=
    Finsupp.onFinset hPfin.toFinset (fun b => if b ∈ P then H b else 0) fun b hb => by
      rw [Set.Finite.mem_toFinset]
      by_contra hn
      exact hb (if_neg hn)
  have happ : ∀ b, h b = if b ∈ P then H b else 0 := fun b => Finsupp.onFinset_apply
  have c1 : ∀ b ∈ h.support, (∀ s, w s = 0 → b s = 0) ∧ exponentWeight w b < a := by
    intro b hb
    rw [Finsupp.mem_support_iff, happ] at hb
    by_contra hn
    exact hb (if_neg hn)
  have c2 : ∀ b (α : σ →₀ ℕ), coeff α (h b) ≠ 0 → ∀ s, 0 < w s → α s = 0 := by
    intro b α hα
    rw [happ] at hα
    split_ifs at hα with hb
    · rw [hH] at hα
      split_ifs at hα with hα'
      · exact hα'
      · exact absurd rfl hα
    · exact absurd (map_zero _) hα
  have c3 : g - (h.sum fun b c => c * monomial b 1) ∈
      (Centre.standard (k := k) w hw).ideal a := by
    rw [centreIdeals_standard_mem_iff]
    intro β hβ
    rw [map_sub, centreIdeals_coeff_sum w hw h (fun b hb => (c1 b hb).1) c2, happ] at hβ
    have hwβ := centreIdeals_exponentWeight_filter w hw β
    by_cases hmem : (β.filter fun s => 0 < w s) ∈ P
    · have hz : ∀ s, 0 < w s → (β.filter fun s => ¬0 < w s) s = 0 := fun s hs => by
        rw [Finsupp.filter_apply, if_neg (not_not.2 hs)]
      have hsum : (β.filter fun s => ¬0 < w s) + (β.filter fun s => 0 < w s) = β := by
        rw [add_comm]
        exact Finsupp.filter_add_filter_not β _
      rw [if_pos hmem, hH, if_pos hz, hsum, sub_self] at hβ
      exact absurd rfl hβ
    · rw [← hwβ]
      by_contra hlt
      apply hmem
      refine ⟨fun s hs => ?_, not_le.1 hlt⟩
      rw [Finsupp.filter_apply, if_neg (by rw [hs]; exact lt_irrefl 0)]
  refine ⟨h, ⟨c1, c2, c3⟩, ?_⟩
  · rintro h' ⟨c1', c2', c3'⟩
    have hdiff : (h.sum fun b c => c * monomial b 1) - (h'.sum fun b c => c * monomial b 1) ∈
        (Centre.standard (k := k) w hw).ideal a := by
      have := Ideal.sub_mem _ c3' c3
      rwa [sub_sub_sub_cancel_left] at this
    rw [centreIdeals_standard_mem_iff] at hdiff
    refine Finsupp.ext fun b => MvPowerSeries.ext fun α => ?_
    by_cases hα : ∀ s, 0 < w s → α s = 0
    · by_cases hb : ∀ s, w s = 0 → b s = 0
      · have hp : (α + b).filter (fun s => 0 < w s) = b := by
          ext s
          rw [Finsupp.filter_apply, Finsupp.add_apply]
          split_ifs with hs
          · rw [hα s hs, zero_add]
          · rw [hb s (le_antisymm (not_lt.1 hs) (hw s))]
        have h0 : (α + b).filter (fun s => ¬0 < w s) = α := by
          ext s
          rw [Finsupp.filter_apply, Finsupp.add_apply]
          by_cases hs : 0 < w s
          · rw [if_neg (not_not.2 hs)]
            exact (hα s hs).symm
          · rw [if_pos hs, hb s (le_antisymm (not_lt.1 hs) (hw s)), add_zero]
        have hc := hdiff (α + b)
        rw [map_sub, centreIdeals_coeff_sum w hw h (fun b hb => (c1 b hb).1) c2,
          centreIdeals_coeff_sum w hw h' (fun b hb => (c1' b hb).1) c2', hp, h0] at hc
        by_contra hne
        have hsupp : b ∈ h.support ∨ b ∈ h'.support := by
          by_contra hn
          rw [not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hn
          exact hne (by rw [hn.1, hn.2])
        have hwt : exponentWeight w (α + b) < a := by
          rw [← centreIdeals_exponentWeight_filter w hw (α + b), hp]
          rcases hsupp with hs | hs
          · exact (c1 b hs).2
          · exact (c1' b hs).2
        exact absurd (hc (sub_ne_zero.2 (Ne.symm hne))) (not_le.2 hwt)
      · obtain ⟨s, hs0, hbs⟩ : ∃ s, w s = 0 ∧ b s ≠ 0 := by
          by_contra hn
          exact hb fun s hs => by
            by_contra hbs
            exact hn ⟨s, hs, hbs⟩
        have e1 : h b = 0 := by
          by_contra hne
          exact hbs ((c1 b (Finsupp.mem_support_iff.2 hne)).1 s hs0)
        have e2 : h' b = 0 := by
          by_contra hne
          exact hbs ((c1' b (Finsupp.mem_support_iff.2 hne)).1 s hs0)
        rw [e1, e2]
    · obtain ⟨s, hs, hαs⟩ : ∃ s, 0 < w s ∧ α s ≠ 0 := by
        by_contra hn
        exact hα fun s hs => by
          by_contra hz
          exact hn ⟨s, hs, hz⟩
      have e1 : coeff α (h b) = 0 := by
        by_contra hne
        exact hαs (c2 b α hne s hs)
      have e2 : coeff α (h' b) = 0 := by
        by_contra hne
        exact hαs (c2' b α hne s hs)
      rw [e1, e2]

end LargeCharacteristic

end
