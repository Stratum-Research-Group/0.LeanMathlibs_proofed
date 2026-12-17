import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.FineHasse
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.LimitLemma.GoodReductionExpansion
import LargeCharacteristic.LimitLemma.GoodReductionLimit
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

def filledWeights (d : ℝ) (i : Fin n) : ℝ :=
  if S.centre.w i = 0 then max d 0 else S.centre.w i

theorem filledWeights_nonneg (d : ℝ) (i : Fin n) : 0 ≤ S.filledWeights d i := by
  unfold filledWeights
  split_ifs
  · exact le_max_right _ _
  · exact S.centre.nonneg i

def filled (d : ℝ) : Setting.{u} p n :=
  { S with centre := ⟨S.centre.Y, S.filledWeights d, S.centre.isParameters,
      S.filledWeights_nonneg d⟩ }

private theorem goodRed_exists_perm {n : ℕ} (be w : Fin n → ℝ)
    (hcard : ∀ t : ℝ, (Finset.univ.filter fun l => t ≤ be l).card ≤
      (Finset.univ.filter fun i => t ≤ w i).card)
    (hsum : ∑ i, w i ≤ ∑ l, be l) : ∃ π : Equiv.Perm (Fin n), ∀ i, be (π i) = w i := by
  classical
  set σb := Tuple.sort be
  set σw := Tuple.sort w
  have hmb : Monotone (be ∘ σb) := Tuple.monotone_sort be
  have hmw : Monotone (w ∘ σw) := Tuple.monotone_sort w
  have hcardj : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n => j ≤ i).card =
      (Finset.univ.filter fun i : Fin n => j < i).card + 1 := by
    intro j
    have e : (Finset.univ.filter fun i : Fin n => j ≤ i) =
        insert j (Finset.univ.filter fun i : Fin n => j < i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact h ▸ le_rfl
        · exact h.le
    rw [e, Finset.card_insert_of_notMem (by simp)]
  have hle : ∀ j, be (σb j) ≤ w (σw j) := by
    intro j
    by_contra hlt
    push Not at hlt
    set t := be (σb j)
    have h1 : (Finset.univ.filter fun i : Fin n => j ≤ i).card ≤
        (Finset.univ.filter fun l => t ≤ be l).card := by
      refine Finset.card_le_card_of_injOn σb (fun i hi => ?_) (σb.injective.injOn)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      exact hmb hi
    have h2 : (Finset.univ.filter fun i => t ≤ w i).card ≤
        (Finset.univ.filter fun i : Fin n => j < i).card := by
      refine Finset.card_le_card_of_injOn σw.symm (fun i hi => ?_) (σw.symm.injective.injOn)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      by_contra hji
      push Not at hji
      have h3 : w (σw (σw.symm i)) ≤ w (σw j) := hmw hji
      simp only [Equiv.apply_symm_apply] at h3
      linarith
    have := hcard t
    have := hcardj j
    omega
  have hsum' : ∑ j, be (σb j) = ∑ j, w (σw j) := by
    apply le_antisymm (Finset.sum_le_sum fun j _ => hle j)
    rw [Equiv.sum_comp σb be, Equiv.sum_comp σw w]
    exact hsum
  have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum'
  refine ⟨σw.symm.trans σb, fun i => ?_⟩
  have := heq (σw.symm i) (Finset.mem_univ _)
  simpa using this

private theorem goodRed_mem_ideal_of_le_value {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {g : MvPowerSeries σ k} {a : ℝ} (h : ENNReal.ofReal a ≤ C.value g) : g ∈ C.ideal a := by
  rw [C.ideal_eq_iInf_lt a, Submodule.mem_iInf]
  intro a'
  rw [Submodule.mem_iInf]
  intro ha'
  rcases lt_or_ge a' 0 with h0 | h0
  · rw [C.ideal_of_nonpos h0.le]
    trivial
  · have hlt : ENNReal.ofReal a' < C.value g :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt ha')).2 ha') h
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hg, hb'⟩ := lt_iSup_iff.1 hb
    have hab : a' ≤ (b : ℝ) := by
      have := (ENNReal.ofReal_lt_iff_lt_toReal h0 ENNReal.coe_ne_top).1 hb'
      simpa using this.le
    exact C.ideal_antitone hab hg

theorem hasGoodReduction_of_defect_eq_zero (hw : ∀ i, 0 < S.centre.w i) {T : Fin n → S.Ser}
    (hT : IsParameters T) (h : S.defect T = 0) : S.HasGoodReduction := by
  have hTne : ∀ i, T i ≠ 0 := by
    intro i hi
    apply hT.linearIndependent.ne_zero i
    rw [hi]
    funext t
    simp [linearPart]
  choose Xc hXred hXnu using fun i => S.exists_lift_nuK_eq_ubar hw (hTne i)
  have hX : S.IsCoordinates Xc := by
    unfold IsCoordinates
    convert hT using 1
    funext i
    exact hXred i
  set be : Fin n → ℝ := fun l => (S.ubar (T l)).toReal with hbedef
  have hbe0 : ∀ l, 0 ≤ be l := fun l => ENNReal.toReal_nonneg
  have hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l) := by
    intro l
    rw [hXnu l, hbedef, ENNReal.ofReal_toReal (S.ubar_ne_top (hTne l))]
  have hcard := fun t => (S.card_be_le_card_w hX be hbe0 hbe t).1
  have hsum : ∑ i, S.centre.w i ≤ ∑ l, be l := by
    unfold defect at h
    linarith
  obtain ⟨π, hπ⟩ := goodRed_exists_perm be S.centre.w hcard hsum
  have hX' : S.IsCoordinates fun i => Xc (π i) :=
    ⟨fun i => hX.mem_maximalIdeal (π i), hX.linearIndependent.comp π π.injective⟩
  have hfacts := fun l => S.recentred_facts hX be hbe0 hbe l
  refine ⟨fun i => Xc (π i), hX', ?_,
    ⟨S.recentred fun i => Xc (π i), S.centre.w, S.isParameters_recentred hX', S.centre.nonneg⟩,
    rfl, rfl, ?_⟩
  · intro i hi
    have h1 := (hfacts (π i)).1 (by rw [hπ]; exact hi)
    unfold recentred at h1
    have h2 : (C (S.ev (Xc (π i))) : S.BB) = 0 := sub_eq_self.1 h1
    simpa using congrArg constantCoeff h2
  · apply Centre.Equiv.symm
    apply Centre.equiv_of_mem_ideal S.centre
    intro s
    apply goodRed_mem_ideal_of_le_value
    have := (hfacts (π s)).2
    rw [hπ] at this
    exact this

private theorem goodRedLim_filled_io (d : ℝ) : (S.filled d).io = S.io :=
  (S.filled d).isExpansion_eq (S.filled d).io_isExpansion
    ⟨fun a => S.io_isExpansion.apply_C a, fun i => S.io_isExpansion.apply_X i,
      S.io_isExpansion.isIntegral_coeff⟩

private theorem goodRedLim_filled_red (d : ℝ) : (S.filled d).red = S.red := rfl

private theorem goodRedLim_filled_Y (d : ℝ) : (S.filled d).centre.Y = S.centre.Y := rfl

private theorem goodRedLim_filled_w (d : ℝ) : (S.filled d).centre.w = S.filledWeights d := rfl

private theorem goodRedLim_filled_pos {d : ℝ} (hd : 0 < d) (i : Fin n) : 0 < (S.filled d).centre.w i := by
  rw [goodRedLim_filled_w, filledWeights]
  split_ifs with h
  · exact lt_max_of_lt_left hd
  · exact lt_of_le_of_ne (S.centre.nonneg i) (Ne.symm h)

private theorem goodRedLim_exponentWeight_filled_le {dd : ℝ} (hdd : 0 < dd) (b : Fin n →₀ ℕ) :
    exponentWeight (S.filledWeights dd) b ≤ exponentWeight S.centre.w b + dd * b.degree := by
  rw [Finsupp.degree_eq_sum, exponentWeight, exponentWeight, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [filledWeights]
  split_ifs with h
  · rw [h, max_eq_left hdd.le]
    nlinarith [(Nat.cast_nonneg (b s) : (0 : ℝ) ≤ b s)]
  · nlinarith [(Nat.cast_nonneg (b s) : (0 : ℝ) ≤ b s)]

private theorem goodRedLim_rank (d : ℕ → ℝ) (T : ℕ → Fin n → S.Ser) (hd : ∀ m, 0 < d m)
    (hd0 : Filter.Tendsto d Filter.atTop (nhds 0)) (hT : ∀ m, IsParameters (T m))
    (hΔ : Filter.Tendsto (fun m => (S.filled (d m)).defect (T m)) Filter.atTop (nhds 0))
    {a : ℝ} (ha : 0 < a) :
    (Finset.univ.filter fun j => a ≤ S.centre.w j).card ≤
      Module.finrank S.k (S.goodRedLim_W a) := by
  classical
  let mB := seriesMaximalIdeal (Fin n) S.K'
  let A : ℕ → Ideal S.Lam := fun M => Ideal.comap S.io (S.centre.ideal a ⊔ mB ^ M)
  have hA : Antitone A := fun M M' h =>
    Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _)
  have hB : ∀ g, (∀ M, g ∈ A M) → g ∈ S.idealL a := by
    intro g hg
    show S.io g ∈ S.centre.ideal a
    refine goodRedLim_mem_of_forall_sup_pow _ fun N => ?_
    rw [← seriesMaximalIdeal_eq]
    exact hg N
  obtain ⟨M0, hM0⟩ := goodRedLim_descend_linear (k := S.k) A hA (S.idealL a) hB
  have hlinA : ∀ g ∈ A M0, S.goodRedLim_lin g ∈ S.goodRedLim_W a := by
    intro g hg
    obtain ⟨h, hh, hτ⟩ := hM0 g hg
    refine ⟨h, hh, ?_⟩
    funext t
    have hx : ((0 : ℕ), Finsupp.single t 1) ∈ goodRedLim_Ix (n := n) 2 :=
      Finset.mk_mem_product (Finset.mem_range.2 (by norm_num))
        (goodRedLim_mem_lowDeg_iff.2 (by simp))
    have := congrFun hτ ⟨_, hx⟩
    simp only [goodRedLim_tau, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simp only [goodRedLim_lin, linearPart, red, coeff_map]
    exact this.symm
  obtain ⟨γ, hγ, hgap⟩ := goodRedLim_gap S.centre.w S.centre.nonneg a ha
  have e1 : ∀ᶠ m in Filter.atTop, d m < a := hd0.eventually (gt_mem_nhds ha)
  have e2 : ∀ᶠ m in Filter.atTop, d m * M0 < γ / 2 := by
    have h1 : Filter.Tendsto (fun m => d m * M0) Filter.atTop (nhds (0 * M0)) := hd0.mul_const _
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ m in Filter.atTop, (S.filled (d m)).defect (T m) < min (γ / 2) a :=
    hΔ.eventually (gt_mem_nhds (lt_min (by linarith) ha))
  obtain ⟨m, hm1, hm2, hm3⟩ := (e1.and (e2.and e3)).exists
  have hdd := hd m
  set dd := d m with hdddef
  have hΔγ : (S.filled dd).defect (T m) < γ / 2 := lt_of_lt_of_le hm3 (min_le_left _ _)
  have hΔa : (S.filled dd).defect (T m) < a := lt_of_lt_of_le hm3 (min_le_right _ _)
  have hw' : ∀ i, 0 < (S.filled dd).centre.w i := S.goodRedLim_filled_pos hdd
  have hTne : ∀ i, T m i ≠ 0 := by
    intro i hi
    apply (hT m).linearIndependent.ne_zero i
    rw [hi]
    funext t
    simp [linearPart]
  choose X hXred hXnu using fun i => (S.filled dd).exists_lift_nuK_eq_ubar hw' (hTne i)
  have hX : (S.filled dd).IsCoordinates X := by
    have h1 : (fun i => (S.filled dd).red (X i)) = T m := funext hXred
    show IsParameters _
    rw [h1]
    exact hT m
  set be : Fin n → ℝ := fun l => ((S.filled dd).ubar (T m l)).toReal with hbedef
  have hbe0 : ∀ l, 0 ≤ be l := fun l => ENNReal.toReal_nonneg
  have hbe : ∀ l, ENNReal.ofReal (be l) ≤ (S.filled dd).nuK (X l) := by
    intro l
    rw [hXnu l, hbedef, ENNReal.ofReal_toReal ((S.filled dd).ubar_ne_top (hTne l))]
  have hcard := fun t => ((S.filled dd).card_be_le_card_w hX be hbe0 hbe t).1
  have hcount := goodRedLim_count be (S.filled dd).centre.w hcard a
    ((S.filled dd).defect (T m)) (le_of_eq rfl)
  have hfilter : (Finset.univ.filter fun j => a ≤ S.centre.w j) =
      (Finset.univ.filter fun j => a ≤ (S.filled dd).centre.w j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [goodRedLim_filled_w, filledWeights]
    split_ifs with h
    · rw [h]
      constructor
      · intro h'
        linarith
      · intro h'
        exact absurd h' (not_le.2 (max_lt hm1 ha))
    · exact Iff.rfl
  obtain ⟨χ, hχ⟩ := (isParameters_iff_isStraightenable _).1 S.centre.isParameters
  let X' : Fin n → S.Lam := X
  have hmem : ∀ i, a - (S.filled dd).defect (T m) ≤ be i →
      S.goodRedLim_lin (X' i) ∈ S.goodRedLim_W a := by
    intro i hi
    apply hlinA
    show S.io (X' i) ∈ S.centre.ideal a ⊔ mB ^ M0
    have hbpos : 0 < be i := by linarith
    have rf := (S.filled dd).recentred_facts hX be hbe0 hbe i
    have hval : ENNReal.ofReal (be i) ≤ (S.filled dd).centre.value (S.io (X' i)) := by
      have h1 := rf.2
      rw [rf.1 hbpos] at h1
      have h2 : (S.filled dd).io (X i) = S.io (X' i) :=
        congrFun (congrArg DFunLike.coe (S.goodRedLim_filled_io dd)) (X' i)
      rw [h2] at h1
      exact h1
    let Cd : Centre (Fin n) S.K' :=
      ⟨S.centre.Y, S.filledWeights dd, S.centre.isParameters, S.filledWeights_nonneg dd⟩
    have hval' : ENNReal.ofReal (be i) ≤ Cd.value (S.io (X' i)) := hval
    rw [Centre.value_eq_iInf Cd (φ := χ) (fun s => hχ s)] at hval'
    have hcoef : ∀ b, coeff b (χ (S.io (X' i))) ≠ 0 →
        be i ≤ exponentWeight (S.filledWeights dd) b := by
      intro b hb
      have h1 := hval'.trans (iInf₂_le b hb)
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ =>
        mul_nonneg (Nat.cast_nonneg _) (hw' s).le)).1 h1
    set F := χ (S.io (X' i)) with hFdef
    let F1 : S.BB := fun e => if a ≤ exponentWeight S.centre.w e then coeff e F else 0
    have hF1c : ∀ e, coeff e F1 = if a ≤ exponentWeight S.centre.w e then coeff e F else 0 :=
      fun _ => rfl
    have hF1 : χ.symm F1 ∈ S.centre.ideal a := by
      rw [Centre.mem_ideal_iff S.centre (φ := χ) hχ]
      intro b hb
      rw [AlgEquiv.apply_symm_apply, hF1c] at hb
      by_contra h'
      exact hb (if_neg h')
    have hF2 : F - F1 ∈ mB ^ M0 := by
      rw [← le_seriesOrder_iff_mem_pow]
      apply MvPowerSeries.nat_le_order
      intro b hb
      rw [map_sub, hF1c]
      split_ifs with hab
      · exact sub_self _
      · rw [sub_zero]
        by_contra hne
        have h1 := hcoef b hne
        have h2 := hgap b (not_le.1 hab)
        have h3 := S.goodRedLim_exponentWeight_filled_le hdd b
        have h4 : (b.degree : ℝ) ≤ M0 := by exact_mod_cast hb.le
        have h5 : dd * b.degree ≤ dd * M0 := mul_le_mul_of_nonneg_left h4 hdd.le
        linarith
    have hχF2 : χ.symm (F - F1) ∈ mB ^ M0 := FormalInverseFunction.algEquiv_mem_pow χ.symm hF2
    have e : S.io (X' i) = χ.symm F1 + χ.symm (F - F1) := by
      rw [← map_add, add_sub_cancel, hFdef, AlgEquiv.symm_apply_apply]
    rw [e]
    exact Submodule.mem_sup.2 ⟨_, hF1, _, hχF2, rfl⟩
  let ι := {i // a - (S.filled dd).defect (T m) ≤ be i}
  have hlinX : ∀ i, S.goodRedLim_lin (X' i) = linearPart (T m i) := fun i => by
    show linearPart (S.red (X' i)) = _
    rw [← hXred i]
    rfl
  let f : ι → S.goodRedLim_W a := fun i => ⟨linearPart (T m i.1), by
    rw [← hlinX]
    exact hmem i.1 i.2⟩
  have hf : LinearIndependent S.k f := by
    apply LinearIndependent.of_comp (S.goodRedLim_W a).subtype
    exact (hT m).linearIndependent.comp Subtype.val Subtype.val_injective
  have h1 := hf.fintype_card_le_finrank
  rw [Fintype.card_subtype] at h1
  rw [hfilter]
  exact hcount.trans h1

theorem hasGoodReduction_of_tendsto (d : ℕ → ℝ) (T : ℕ → Fin n → S.Ser)
    (hd : ∀ m, 0 < d m) (hd0 : Filter.Tendsto d Filter.atTop (nhds 0))
    (hT : ∀ m, IsParameters (T m))
    (hΔ : Filter.Tendsto (fun m => (S.filled (d m)).defect (T m)) Filter.atTop (nhds 0)) :
    S.HasGoodReduction :=
  S.goodRedLim_of_rank fun _ hi => S.goodRedLim_rank d T hd hd0 hT hΔ hi

private theorem goodRed_exponentWeight_filter (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin n →₀ ℕ) :
    exponentWeight w (b.filter fun i => 0 < w i) = exponentWeight w b := by
  unfold exponentWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.filter_apply]
  split_ifs with h
  · rfl
  · have : w i = 0 := le_antisymm (not_lt.1 h) (hw i)
    simp [this]

private theorem goodRed_io_monomial {Xc : Fin n → S.Lam}
    (hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) (e : Fin n →₀ ℕ)
    (he : ∀ i, e i ≠ 0 → 0 < S.centre.w i) :
    S.io (∏ i, Xc i ^ e i) = familyMonomial (S.recentred Xc) e := by
  rw [map_prod, familyMonomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  by_cases hi : e i = 0
  · rw [hi, pow_zero, pow_zero]
  · rw [recentred, hev i (he i hi), map_zero, sub_zero]

private theorem goodRed_span_le_idealL {Xc : Fin n → S.Lam}
    (hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw : C'.w = S.centre.w) (hE : S.centre.Equiv C') (a : ℝ) :
    Ideal.span {g | ∃ e : Fin n →₀ ℕ, (∀ i, e i ≠ 0 → 0 < S.centre.w i) ∧
      a ≤ exponentWeight S.centre.w e ∧ g = ∏ i, Xc i ^ e i} ≤ S.idealL a := by
  rw [Ideal.span_le]
  rintro _ ⟨e, he, hae, rfl⟩
  show S.io _ ∈ S.centre.ideal a
  rw [goodRed_io_monomial S hev e he, hE a, ← hY]
  exact C'.familyMonomial_mem_ideal (by rw [hw]; exact hae)

private theorem goodRed_Fbar_of_idealL {Xc : Fin n → S.Lam}
    (hL : ∀ a, S.idealL a = Ideal.span {g | ∃ e : Fin n →₀ ℕ, (∀ i, e i ≠ 0 → 0 < S.centre.w i) ∧
      a ≤ exponentWeight S.centre.w e ∧ g = ∏ i, Xc i ^ e i})
    (V : Centre (Fin n) S.k) (hVY : V.Y = fun i => S.red (Xc i)) (hVw : V.w = S.centre.w)
    (a : ℝ) : S.Fbar a = V.ideal a := by
  classical
  rw [Fbar, hL a, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨e, _, hae, rfl⟩, rfl⟩
    apply Ideal.subset_span
    refine ⟨e, by rw [hVw]; exact hae, ?_⟩
    simp [familyMonomial, hVY, map_prod, map_pow]
  · rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    set e := b.filter fun i => 0 < S.centre.w i with hedef
    have hle : e ≤ b := fun i => by
      rw [hedef, Finsupp.filter_apply]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hsplit : familyMonomial V.Y b = familyMonomial V.Y e * familyMonomial V.Y (b - e) := by
      rw [← familyMonomial_add, add_tsub_cancel_of_le hle]
    rw [SetLike.mem_coe, hsplit]
    apply Ideal.mul_mem_right
    apply Ideal.subset_span
    refine ⟨∏ i, Xc i ^ e i, ⟨e, fun i hi => ?_, ?_, rfl⟩, ?_⟩
    · rw [hedef, Finsupp.filter_apply] at hi
      by_contra h
      exact hi (if_neg h)
    · rw [goodRed_exponentWeight_filter S.centre.w S.centre.nonneg b, ← hVw]
      exact hb
    · simp [familyMonomial, hVY, map_prod, map_pow]

private theorem goodRed_finite_low (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) :
    {b : Fin n →₀ ℕ | (∀ i, b i ≠ 0 → 0 < w i) ∧ exponentWeight w b < a}.Finite := by
  classical
  refine ((Fintype.piFinset fun i => Finset.range (⌊a / w i⌋₊ + 1)).finite_toSet.image
    (fun f => Finsupp.equivFunOnFinite.symm f)).subset ?_
  rintro b ⟨hb0, hba⟩
  refine ⟨⇑b, ?_, Finsupp.equivFunOnFinite_symm_coe b⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_cases hbi : b i = 0
  · rw [hbi]
    exact Nat.zero_le _
  · have hwi := hb0 i hbi
    apply Nat.le_floor
    rw [le_div_iff₀ hwi]
    have : (b i : ℝ) * w i ≤ exponentWeight w b :=
      Finset.single_le_sum (f := fun j => (b j : ℝ) * w j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)) (Finset.mem_univ i)
    linarith

private theorem goodRed_idealL_le_span {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw : C'.w = S.centre.w) (hE : S.centre.Equiv C') (a : ℝ) :
    S.idealL a ≤ Ideal.span {g | ∃ e : Fin n →₀ ℕ, (∀ i, e i ≠ 0 → 0 < S.centre.w i) ∧
      a ≤ exponentWeight S.centre.w e ∧ g = ∏ i, Xc i ^ e i} := by
  classical
  have : IsLocalRing S.goodRedExp_T := S.goodRedExp_dvr.toIsLocalRing
  intro g hg
  obtain ⟨φ, hφ⟩ := S.exists_algEquiv_of_isCoordinates hX
  obtain ⟨χ, hχ⟩ := (isParameters_iff_isStraightenable _).1 (S.isParameters_recentred hX)
  have hχs : ∀ i, χ.symm (X i) = S.recentred Xc i := fun i => by
    rw [AlgEquiv.symm_apply_eq, hχ]
  have hc := fun i => S.goodRedExp_ev_isIntegral (Xc i)
  have hcn := S.goodRedExp_ev_nonunit hX
  have hio := S.goodRedExp_io_eq hX hc hcn φ hφ χ hχs
  let S' := S.goodRedExp_moved (fun i => S.ev (Xc i)) hc hcn
  let Pl : Fin n → Prop := fun i => 0 < S.centre.w i
  have : IsLocalRing S'.goodRedExp_T := S.goodRedExp_dvr.toIsLocalRing
  have hres : ∀ f, S'.io (goodRedExp_restrict Pl f) = goodRedExp_restrict Pl (S'.io f) :=
    S'.goodRedExp_io_restrict Pl fun i hi => hev i hi
  let Plow : Set (Fin n →₀ ℕ) :=
    {b | (∀ i, b i ≠ 0 → 0 < S.centre.w i) ∧ exponentWeight S.centre.w b < a}
  have hfin : Plow.Finite := goodRed_finite_low S.centre.w S.centre.nonneg a
  let h := φ.symm g
  let H : (Fin n →₀ ℕ) → S.Lam := fun b d =>
    if ∀ i, Pl i → d i = 0 then coeff (d + b) h else 0
  have hH : ∀ b d, coeff d (H b) = if ∀ i, Pl i → d i = 0 then coeff (d + b) h else 0 :=
    fun _ _ => rfl
  let Low : S.Lam := ∑ b ∈ hfin.toFinset, monomial b 1 * H b
  have hcoeffLow : ∀ e, coeff e Low =
      if exponentWeight S.centre.w (e.filter Pl) < a then coeff e h else 0 := by
    intro e
    simp only [Low, map_sum, coeff_monomial_mul, one_mul, hH]
    have hfe : e.filter Pl ≤ e := fun i => by
      rw [Finsupp.filter_apply]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hkept : ∀ i, Pl i → (e - e.filter Pl) i = 0 := fun i hi => by
      rw [Finsupp.tsub_apply, Finsupp.filter_apply, if_pos hi, tsub_self]
    have hsupp : ∀ i, (e.filter Pl) i ≠ 0 → 0 < S.centre.w i := fun i hi => by
      rw [Finsupp.filter_apply] at hi
      by_contra h'
      exact hi (if_neg h')
    by_cases hlt : exponentWeight S.centre.w (e.filter Pl) < a
    · rw [if_pos hlt, Finset.sum_eq_single (e.filter Pl)]
      · rw [if_pos hfe, if_pos hkept, tsub_add_cancel_of_le hfe]
      · intro b hb hne
        rw [Set.Finite.mem_toFinset] at hb
        split_ifs with h1 h2
        · exfalso
          apply hne
          ext i
          rw [Finsupp.filter_apply]
          by_cases hi : Pl i
          · rw [if_pos hi]
            have := h2 i hi
            rw [Finsupp.tsub_apply] at this
            have := h1 i
            omega
          · rw [if_neg hi]
            by_contra hbi
            exact hi (hb.1 i hbi)
        · rfl
        · rfl
      · intro hnot
        exact absurd ((Set.Finite.mem_toFinset hfin).2 ⟨hsupp, hlt⟩) hnot
    · rw [if_neg hlt]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Set.Finite.mem_toFinset] at hb
      split_ifs with h1 h2
      · exfalso
        apply hlt
        have hbe : b = e.filter Pl := by
          ext i
          rw [Finsupp.filter_apply]
          by_cases hi : Pl i
          · rw [if_pos hi]
            have := h2 i hi
            rw [Finsupp.tsub_apply] at this
            have := h1 i
            omega
          · rw [if_neg hi]
            by_contra hbi
            exact hi (hb.1 i hbi)
        rw [← hbe]
        exact hb.2
      · rfl
      · rfl
  have hHigh : h - Low ∈ Ideal.span ((fun d => (monomial d (1 : PowerSeries S.k) : S.Lam)) ''
      {e | a ≤ exponentWeight S.centre.w (e.filter Pl)}) := by
    refine goodRedExp_mem_span_monomial _ fun e he => ?_
    by_contra hlt
    apply he
    rw [map_sub, hcoeffLow, if_pos (not_le.1 hlt), sub_self]
  set J := Ideal.span {g | ∃ e : Fin n →₀ ℕ, (∀ i, e i ≠ 0 → 0 < S.centre.w i) ∧
      a ≤ exponentWeight S.centre.w e ∧ g = ∏ i, Xc i ^ e i} with hJ
  have hφmon : ∀ d : Fin n →₀ ℕ, φ (monomial d (1 : PowerSeries S.k)) = ∏ i, Xc i ^ d i := by
    intro d
    rw [goodRedExp_monomial_eq_prod, map_prod]
    simp only [map_pow, hφ]
  have hφHigh : φ (h - Low) ∈ J := by
    have hle : Ideal.span ((fun d => (monomial d (1 : PowerSeries S.k) : S.Lam)) ''
        {e | a ≤ exponentWeight S.centre.w (e.filter Pl)}) ≤
          J.comap (φ : S.Lam →+* S.Lam) := by
      rw [Ideal.span_le]
      rintro _ ⟨d, hd, rfl⟩
      show φ (monomial d 1) ∈ J
      have hfd : d.filter Pl ≤ d := fun i => by
        rw [Finsupp.filter_apply]
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      have hsplit : (monomial d (1 : PowerSeries S.k) : S.Lam) =
          monomial (d.filter Pl) 1 * monomial (d - d.filter Pl) 1 := by
        rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hfd]
      rw [hsplit, map_mul, hφmon]
      refine J.mul_mem_right _ (Ideal.subset_span ⟨d.filter Pl, fun i hi => ?_, hd, rfl⟩)
      rw [Finsupp.filter_apply] at hi
      by_contra h'
      exact hi (if_neg h')
    exact hle hHigh
  have hg' : g = φ Low + φ (h - Low) := by
    rw [← map_add, add_sub_cancel]
    exact (AlgEquiv.apply_symm_apply φ g).symm
  have hJL : J ≤ S.idealL a := goodRed_span_le_idealL S hev C' hY hw hE a
  have hLowL : S.io (φ Low) ∈ S.centre.ideal a := by
    have h1 : φ Low = g - φ (h - Low) := by
      rw [eq_sub_iff_add_eq, ← hg']
    have h2 : φ Low ∈ S.idealL a := by
      rw [h1]
      exact Ideal.sub_mem _ hg (hJL hφHigh)
    exact h2
  have hstd : S'.io Low ∈ (Centre.standard S.centre.w S.centre.nonneg).ideal a := by
    have h1 : S.io (φ Low) ∈ C'.ideal a := by
      rw [← hE a]
      exact hLowL
    have hχY : ∀ s, χ (C'.Y s) = X s := fun s => by
      rw [hY]
      exact hχ s
    rw [Centre.mem_ideal_iff C' hχY] at h1
    rw [Centre.mem_ideal_iff (Centre.standard S.centre.w S.centre.nonneg) (φ := AlgEquiv.refl)
      (fun _ => rfl)]
    intro b hb
    have h3 : χ (S.io (φ Low)) = S'.io Low := by
      rw [hio, AlgEquiv.apply_symm_apply]
    have := h1 b (by rw [h3]; exact hb)
    rw [hw] at this
    exact this
  have hS'X : ∀ i, S'.io (X i) = C (S.ev (Xc i)) + X i := S'.io_isExpansion.apply_X
  have hmon : ∀ b ∈ Plow, S'.io (monomial b (1 : PowerSeries S.k)) = monomial b 1 := by
    intro b hb
    rw [goodRedExp_monomial_eq_prod, goodRedExp_monomial_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hS'X]
    by_cases hbi : b i = 0
    · rw [hbi, pow_zero, pow_zero]
    · rw [hev i (hb.1 i hbi), map_zero, zero_add]
  have hZ : ∀ b, goodRedExp_restrict Pl (S'.io (H b)) = S'.io (H b) := by
    intro b
    have h1 : goodRedExp_restrict Pl (H b) = H b := by
      ext d
      rw [goodRedExp_coeff_restrict, hH]
      split_ifs <;> rfl
    rw [← hres, h1]
  have hS'Low : S'.io Low = ∑ b ∈ hfin.toFinset, S'.io (H b) * monomial b 1 := by
    simp only [Low, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hmon b ((Set.Finite.mem_toFinset hfin).1 hb), mul_comm]
  let fam : (Fin n →₀ ℕ) →₀ S.BB := Finsupp.onFinset hfin.toFinset
    (fun b => if b ∈ Plow then S'.io (H b) else 0) (fun b hb => by
      rw [Set.Finite.mem_toFinset]
      by_contra h'
      exact hb (if_neg h'))
  have hfam : ∀ b, fam b = if b ∈ Plow then S'.io (H b) else 0 := fun b => Finsupp.onFinset_apply
  have hfam_sum : fam.sum (fun b c => c * monomial b 1) = S'.io Low := by
    rw [Finsupp.onFinset_sum _ (fun b => zero_mul _), hS'Low]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [if_pos ((Set.Finite.mem_toFinset hfin).1 hb)]
  obtain ⟨h0, -, huniq⟩ := Centre.standard_existsUnique_quotient (k := S.K') S.centre.w
    S.centre.nonneg a (S'.io Low)
  have e1 := huniq fam ⟨fun b hb => ?_, fun b α hα => ?_, by
    rw [hfam_sum, sub_self]
    exact Ideal.zero_mem _⟩
  rotate_left
  · rw [Finsupp.mem_support_iff, hfam] at hb
    have hbP : b ∈ Plow := by
      by_contra h'
      exact hb (if_neg h')
    refine ⟨fun s hs => ?_, hbP.2⟩
    by_contra hbs
    have := hbP.1 s hbs
    rw [hs] at this
    exact lt_irrefl 0 this
  · rw [hfam] at hα
    split_ifs at hα with hbP
    · rw [← hZ, goodRedExp_coeff_restrict] at hα
      split_ifs at hα with hk
      · exact hk
      · exact absurd rfl hα
    · simp at hα
  have e2 := huniq 0 ⟨by simp, by simp, by
    rw [Finsupp.sum_zero_index, sub_zero]
    exact hstd⟩
  have hfam0 : fam = 0 := e1.trans e2.symm
  have hH0 : ∀ b ∈ Plow, H b = 0 := by
    intro b hb
    have := congrArg (fun F : (Fin n →₀ ℕ) →₀ S.BB => F b) hfam0
    simp only [hfam, if_pos hb, Finsupp.coe_zero, Pi.zero_apply] at this
    exact S'.io_injective (this.trans (map_zero _).symm)
  have hLow0 : Low = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [hH0 b ((Set.Finite.mem_toFinset hfin).1 hb), mul_zero]
  rw [hg', hLow0, map_zero, zero_add, sub_zero]
  rw [hLow0, sub_zero] at hφHigh
  exact hφHigh

theorem idealL_eq_of_goodReduction {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw : C'.w = S.centre.w) (hE : S.centre.Equiv C') (a : ℝ) :
    S.idealL a = Ideal.span {g | ∃ e : Fin n →₀ ℕ, (∀ i, e i ≠ 0 → 0 < S.centre.w i) ∧
      a ≤ exponentWeight S.centre.w e ∧ g = ∏ i, Xc i ^ e i} := by
  refine le_antisymm ?_ (goodRed_span_le_idealL S hev C' hY hw hE a)
  exact goodRed_idealL_le_span S hX hev C' hY hw hE a

theorem Fbar_eq_of_goodReduction {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw : C'.w = S.centre.w) (hE : S.centre.Equiv C')
    (V : Centre (Fin n) S.k) (hVY : V.Y = fun i => S.red (Xc i)) (hVw : V.w = S.centre.w)
    (a : ℝ) : S.Fbar a = V.ideal a :=
  goodRed_Fbar_of_idealL S (fun a => S.idealL_eq_of_goodReduction hX hev C' hY hw hE a) V hVY hVw a

section DimOne

variable (S : Setting.{u} p 1)

private theorem dimOne_io_C (a : PowerSeries S.k) :
    S.io (C a) = C (algebraMap (PowerSeries S.k) S.K' a) := S.io_isExpansion.apply_C a

private theorem dimOne_io_X : S.io (X 0) = C (S.xi 0) + X 0 := S.io_isExpansion.apply_X 0

private theorem dimOne_io_eval₂ (r : Polynomial (PowerSeries S.k)) :
    S.io (Polynomial.eval₂ MvPowerSeries.C (X 0) r) =
      Polynomial.eval₂ ((MvPowerSeries.C).comp (algebraMap (PowerSeries S.k) S.K'))
        (C (S.xi 0) + X 0) r := by
  rw [Polynomial.hom_eval₂, dimOne_io_X]
  congr 1
  exact RingHom.ext fun a => by simp [dimOne_io_C]

private theorem dimOne_constantCoeff_io_eval₂ (r : Polynomial (PowerSeries S.k)) :
    constantCoeff (S.io (Polynomial.eval₂ MvPowerSeries.C (X 0) r)) =
      Polynomial.aeval (S.xi 0) r := by
  rw [dimOne_io_eval₂, Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 1
  simp

private theorem dimOne_minpoly_eq :
    minpoly (LaurentSeries S.k) (S.xi 0) =
      (minpoly (PowerSeries S.k) (S.xi 0)).map
        (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) :=
  minpoly.isIntegrallyClosed_eq_field_fractions' (K := LaurentSeries S.k) (S.xi_isIntegral 0)

private theorem dimOne_io_minpoly :
    ∃ U : S.BB, IsUnit U ∧
      S.io (Polynomial.eval₂ MvPowerSeries.C (X 0) (minpoly (PowerSeries S.k) (S.xi 0))) =
        X 0 * U := by
  set G := minpoly (PowerSeries S.k) (S.xi 0) with hGdef
  set P := G.map (algebraMap (PowerSeries S.k) S.K') with hPdef
  have hP0 : (Polynomial.taylor (S.xi 0) P).coeff 0 = 0 := by
    rw [Polynomial.taylor_coeff_zero, hPdef, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  obtain ⟨F, hF⟩ := Polynomial.X_dvd_iff.2 hP0
  have hF0 : F.coeff 0 ≠ 0 := by
    have h1 : (Polynomial.taylor (S.xi 0) P).coeff 1 = F.coeff 0 := by
      rw [hF, Polynomial.coeff_X_mul]
    rw [← h1, Polynomial.taylor_coeff_one, hPdef, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    have hsep : (minpoly (LaurentSeries S.k) (S.xi 0)).Separable :=
      Algebra.IsSeparable.isSeparable (LaurentSeries S.k) (S.xi 0)
    have := hsep.aeval_derivative_ne_zero (minpoly.aeval (LaurentSeries S.k) (S.xi 0))
    rwa [dimOne_minpoly_eq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at this
  refine ⟨Polynomial.eval₂ MvPowerSeries.C (X 0) F, ?_, ?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, Polynomial.hom_eval₂, constantCoeff_X,
      Polynomial.eval₂_at_zero]
    simpa using hF0
  · rw [dimOne_io_eval₂]
    have e : Polynomial.eval₂ ((MvPowerSeries.C (σ := Fin 1)).comp
        (algebraMap (PowerSeries S.k) S.K')) (C (S.xi 0) + X 0 : S.BB) G =
        Polynomial.eval₂ (MvPowerSeries.C (σ := Fin 1)) (X 0 : S.BB)
          (Polynomial.taylor (S.xi 0) P) := by
      rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, hPdef, Polynomial.eval₂_map]
      simp [add_comm]
    refine e.trans ?_
    rw [hF, Polynomial.eval₂_mul, Polynomial.eval₂_X]

end DimOne

section DimOneIdeal

private theorem dimOne_param_eq {K : Type*} [Field K] {Y : Fin 1 → MvPowerSeries (Fin 1) K}
    (hY : IsParameters Y) : ∃ V, IsUnit V ∧ Y 0 = X 0 * V := by
  have hc : constantCoeff (Y 0) = 0 := mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal 0)
  have hdvd : (X 0 : MvPowerSeries (Fin 1) K) ∣ Y 0 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    have : m = 0 := Finsupp.ext fun i => by
      fin_cases i
      simpa using hm
    subst this
    simpa using hc
  obtain ⟨V, hV⟩ := hdvd
  refine ⟨V, ?_, hV⟩
  have hne : linearPart (Y 0) ≠ 0 := hY.linearIndependent.ne_zero 0
  have hlin : linearPart (Y 0) 0 = constantCoeff V := by
    rw [linearPart, hV, X_def, coeff_monomial_mul, if_pos le_rfl, one_mul, tsub_self,
      coeff_zero_eq_constantCoeff_apply]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← hlin]
  intro h0
  apply hne
  funext t
  fin_cases t
  simpa using h0

private theorem dimOne_X_ne_zero {K : Type*} [Field K] : (X 0 : MvPowerSeries (Fin 1) K) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single (0 : Fin 1) 1)) h
  simp at this

private theorem dimOne_centre_ideal {K : Type*} [Field K] (C₀ : Centre (Fin 1) K) (hw : 0 < C₀.w 0)
    (a : ℝ) : C₀.ideal a = Ideal.span {(X 0 : MvPowerSeries (Fin 1) K) ^ ⌈a / C₀.w 0⌉₊} := by
  obtain ⟨V, hV, hYV⟩ := dimOne_param_eq C₀.isParameters
  set N := ⌈a / C₀.w 0⌉₊ with hN
  have hYN : Ideal.span {C₀.Y 0 ^ N} = Ideal.span {(X 0 : MvPowerSeries (Fin 1) K) ^ N} := by
    rw [hYV, mul_pow]
    exact Ideal.span_singleton_mul_right_unit (hV.pow N) _
  rw [← hYN, Centre.ideal]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    simp only [familyMonomial, Fin.prod_univ_one]
    have hbN : N ≤ b 0 := by
      apply Nat.ceil_le.2
      rw [div_le_iff₀ hw]
      simpa [exponentWeight, Fin.sum_univ_one] using hb
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ hbN
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.subset_span
    refine ⟨Finsupp.single 0 N, ?_, ?_⟩
    · have h := Nat.le_ceil (a / C₀.w 0)
      rw [div_le_iff₀ hw] at h
      simpa [exponentWeight, Fin.sum_univ_one] using h
    · simp [familyMonomial]

end DimOneIdeal

section DimOneDiv

variable (S : Setting.{u} p 1)

private def dimOneEquivGen (R : Type*) [CommRing R] : MvPowerSeries (Fin 1) R ≃+* MvPowerSeries Unit R :=
  (MvPowerSeries.renameEquiv R (Equiv.ofUnique (Fin 1) Unit)).toRingEquiv

private theorem dimOneEquivGen_C {R : Type*} [CommRing R] (a : R) :
    dimOneEquivGen R (C a) = C a := by
  simp [dimOneEquivGen]

private theorem dimOneEquivGen_X {R : Type*} [CommRing R] :
    dimOneEquivGen R (X 0) = X () := by
  simp [dimOneEquivGen]

private theorem dimOneEquivGen_eval₂ {R : Type*} [CommRing R] (r : Polynomial R) :
    (dimOneEquivGen R (Polynomial.eval₂ MvPowerSeries.C (X 0) r) : PowerSeries R) =
      (r : PowerSeries R) := by
  rw [← Polynomial.eval₂_C_X_eq_coe]
  show (dimOneEquivGen R).toRingHom (Polynomial.eval₂ MvPowerSeries.C (X 0) r) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun a => dimOneEquivGen_C a
  · exact dimOneEquivGen_X

private abbrev dimOneEquiv : MvPowerSeries (Fin 1) (PowerSeries S.k) ≃+* MvPowerSeries Unit (PowerSeries S.k) :=
  dimOneEquivGen (PowerSeries S.k)

private theorem dimOne_equiv_eval₂ (r : Polynomial (PowerSeries S.k)) :
    (dimOneEquiv S (Polynomial.eval₂ MvPowerSeries.C (X 0) r) : PowerSeries (PowerSeries S.k)) =
      (r : PowerSeries (PowerSeries S.k)) :=
  dimOneEquivGen_eval₂ r

private theorem dimOne_dvd_of_dvd {U : S.BB} (hU : IsUnit U)
    (hio : S.io (Polynomial.eval₂ MvPowerSeries.C (X 0) (minpoly (PowerSeries S.k) (S.xi 0))) =
      X 0 * U)
    (N : ℕ) : ∀ g : S.Lam, (X 0 : S.BB) ^ N ∣ S.io g →
      Polynomial.eval₂ MvPowerSeries.C (X 0) (minpoly (PowerSeries S.k) (S.xi 0)) ^ N ∣ g := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries S.k)) (PowerSeries S.k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  set G := minpoly (PowerSeries S.k) (S.xi 0) with hGdef
  have hGm : G.Monic := minpoly.monic (S.xi_isIntegral 0)
  have hcoeff : PowerSeries.coeff G.natDegree
      ((G : PowerSeries (PowerSeries S.k)).map (IsLocalRing.residue (PowerSeries S.k))) ≠ 0 := by
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hGm.coeff_natDegree, map_one]
    exact one_ne_zero
  have hGne : (G : PowerSeries (PowerSeries S.k)).map (IsLocalRing.residue (PowerSeries S.k)) ≠ 0 := by
    intro h
    rw [h] at hcoeff
    simp at hcoeff
  have hord : ((G : PowerSeries (PowerSeries S.k)).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries S.k)))).order.toNat ≤
        G.natDegree :=
    ENat.toNat_le_of_le_natCast (PowerSeries.order_le _ hcoeff)
  induction N with
  | zero => intro g _; simp
  | succ N ih =>
    intro g hg
    obtain ⟨q, r, hdiv⟩ := PowerSeries.exists_isWeierstrassDivision
      (dimOneEquiv S g : PowerSeries (PowerSeries S.k)) hGne
    have hg' : g = Polynomial.eval₂ MvPowerSeries.C (X 0) G * (dimOneEquiv S).symm q +
        Polynomial.eval₂ MvPowerSeries.C (X 0) r := by
      apply (dimOneEquiv S).injective
      rw [map_add, map_mul, RingEquiv.apply_symm_apply, dimOne_equiv_eval₂, dimOne_equiv_eval₂]
      exact hdiv.eq_mul_add
    have hr0 : Polynomial.aeval (S.xi 0) r = 0 := by
      have h1 : constantCoeff (S.io g) = 0 := by
        obtain ⟨c, hc⟩ := hg
        rw [hc, pow_succ', mul_assoc, map_mul, constantCoeff_X, zero_mul]
      rw [hg', map_add, map_mul, hio, map_add, map_mul, map_mul, constantCoeff_X, zero_mul,
        zero_mul, zero_add, dimOne_constantCoeff_io_eval₂] at h1
      exact h1
    have hr : r = 0 := by
      by_contra hne
      have hdvd : minpoly (LaurentSeries S.k) (S.xi 0) ∣
          r.map (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) :=
        minpoly.dvd _ _ (by rw [Polynomial.aeval_map_algebraMap]; exact hr0)
      rw [dimOne_minpoly_eq] at hdvd
      have hmapne : r.map (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).2 hne
      have h1 := Polynomial.natDegree_le_of_dvd hdvd hmapne
      rw [hGm.natDegree_map] at h1
      have h2 := Polynomial.natDegree_map_le (f := algebraMap (PowerSeries S.k)
        (LaurentSeries S.k)) (p := r)
      have h3 := (Polynomial.natDegree_lt_iff_degree_lt hne).2 hdiv.degree_lt
      omega
    rw [hr, Polynomial.eval₂_zero, add_zero] at hg'
    rw [hg', map_mul, hio, pow_succ', mul_assoc] at hg
    have h4 := (mul_dvd_mul_iff_left (dimOne_X_ne_zero (K := S.K'))).1 hg
    have h5 := ih _ (hU.dvd_mul_left.1 h4)
    rw [hg', pow_succ']
    exact mul_dvd_mul_left _ h5

end DimOneDiv

section DimOneMain

private theorem dimOne_idealL_eq (S : Setting.{u} p 1) (hw : 0 < S.centre.w 0) (a : ℝ) :
    S.idealL a = Ideal.span {(Polynomial.eval₂ MvPowerSeries.C (X 0)
      (minpoly (PowerSeries S.k) (S.xi 0))) ^ ⌈a / S.centre.w 0⌉₊} := by
  obtain ⟨U, hU, hio⟩ := dimOne_io_minpoly S
  ext g
  rw [idealL, Ideal.mem_comap, dimOne_centre_ideal S.centre hw a, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · exact dimOne_dvd_of_dvd S hU hio _ g
  · rintro ⟨h, rfl⟩
    rw [map_mul, map_pow, hio, mul_pow, mul_assoc]
    exact dvd_mul_right _ _

private theorem dimOne_eq_X_pow_mul_unit {K : Type*} [Field K] {f : MvPowerSeries (Fin 1) K}
    (hf : f ≠ 0) (h0 : constantCoeff f = 0) :
    ∃ r : ℕ, ∃ u : MvPowerSeries (Fin 1) K, IsUnit u ∧ 1 ≤ r ∧ f = X 0 ^ r * u := by
  set F : PowerSeries K := dimOneEquivGen K f with hFdef
  have hF : F ≠ 0 := by
    intro h
    apply hf
    apply (dimOneEquivGen K).injective
    rw [map_zero]
    exact h
  have hu : IsUnit ((dimOneEquivGen K).symm (PowerSeries.divXPowOrder F)) :=
    (PowerSeries.isUnit_divided_by_X_pow_order hF).map (dimOneEquivGen K).symm
  have heq : f = X 0 ^ F.order.toNat * (dimOneEquivGen K).symm (PowerSeries.divXPowOrder F) := by
    apply (dimOneEquivGen K).injective
    rw [map_mul, map_pow, RingEquiv.apply_symm_apply, dimOneEquivGen_X]
    exact PowerSeries.X_pow_order_mul_divXPowOrder.symm
  refine ⟨F.order.toNat, _, hu, ?_, heq⟩
  rcases Nat.eq_zero_or_pos F.order.toNat with h | h
  · exfalso
    rw [h, pow_zero, one_mul] at heq
    rw [heq] at h0
    have := (MvPowerSeries.isUnit_iff_constantCoeff.1 hu)
    rw [h0] at this
    exact not_isUnit_zero this
  · exact h

private theorem dimOne_psi (g : Gauge 1) (v : Fin 1 → ℝ) : g.psi v = g.c 0 * v 0 := by
  unfold Gauge.psi
  have hfun : (fun ι : Fin 1 ↪ Fin 1 => ∑ s, g.c (ι s) * v s) = fun _ => g.c 0 * v 0 := by
    funext ι
    rw [Fin.sum_univ_one, Subsingleton.elim (ι 0) 0]
  rw [hfun]
  have : Nonempty (Fin 1 ↪ Fin 1) := ⟨Function.Embedding.refl _⟩
  exact ciSup_const

end DimOneMain

private theorem dimOne_limitConclusion (g : Gauge 1) (S : Setting.{u} p 1)
    (hw : ∀ i, 0 < S.centre.w i) : LimitConclusion g S := by
  have hw0 : 0 < S.centre.w 0 := hw 0
  obtain ⟨U, hU, hio⟩ := dimOne_io_minpoly S
  set gx : S.Lam := Polynomial.eval₂ MvPowerSeries.C (X 0) (minpoly (PowerSeries S.k) (S.xi 0))
    with hgx
  have hc0 : constantCoeff (S.red gx) = 0 := by
    by_contra hne
    have h1 : IsUnit (constantCoeff gx) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h
      apply hne
      rw [red, MvPowerSeries.constantCoeff_map]
      exact h
    have h2 : IsUnit (S.io gx) := (MvPowerSeries.isUnit_iff_constantCoeff.2 h1).map S.io
    rw [hio, MvPowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_X, zero_mul] at h2
    exact not_isUnit_zero h2
  have hredgx : S.red gx = Polynomial.eval₂ MvPowerSeries.C (X 0)
      ((minpoly (PowerSeries S.k) (S.xi 0)).map (PowerSeries.constantCoeff (R := S.k))) := by
    rw [Polynomial.eval₂_map, hgx]
    show (S.red : S.Lam →+* S.Ser) _ = _
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun a => by simp [red]
    · simp [red]
  have hne : S.red gx ≠ 0 := by
    intro h
    have h1 := congrArg (dimOneEquivGen S.k) h
    rw [hredgx, map_zero] at h1
    have h2 := dimOneEquivGen_eval₂ ((minpoly (PowerSeries S.k) (S.xi 0)).map
      (PowerSeries.constantCoeff (R := S.k)))
    rw [h1] at h2
    have h3 : ((minpoly (PowerSeries S.k) (S.xi 0)).map
        (PowerSeries.constantCoeff (R := S.k))) = 0 :=
      Polynomial.coe_eq_zero_iff.1 h2.symm
    exact ((minpoly.monic (S.xi_isIntegral 0)).map _).ne_zero h3
  obtain ⟨r, u, hu, hr1, hred⟩ := dimOne_eq_X_pow_mul_unit hne hc0
  set w := S.centre.w 0 with hwdef
  have hFbar : ∀ a, S.Fbar a = Ideal.span {(X 0 : S.Ser) ^ (r * ⌈a / w⌉₊)} := by
    intro a
    rw [Fbar, dimOne_idealL_eq S hw0, Ideal.map_span, Set.image_singleton, map_pow, hred,
      mul_pow, ← pow_mul]
    exact Ideal.span_singleton_mul_right_unit (hu.pow _) _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  let V : Centre (Fin 1) S.k :=
    Centre.standard (fun _ => w / r) (fun _ => div_nonneg hw0.le hrpos.le)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro a _
    rw [hFbar a, Ideal.span_le, Set.singleton_subset_iff]
    have hwt : a ≤ exponentWeight V.w (Finsupp.single 0 (r * ⌈a / w⌉₊)) := by
      have h := Nat.le_ceil (a / w)
      rw [div_le_iff₀ hw0] at h
      have e : exponentWeight V.w (Finsupp.single 0 (r * ⌈a / w⌉₊)) = ⌈a / w⌉₊ * w := by
        simp only [exponentWeight, Fin.sum_univ_one, Finsupp.single_eq_same, V,
          Centre.standard]
        push_cast
        field_simp
      rw [e]
      exact h
    have hmem := V.familyMonomial_mem_ideal hwt
    simpa [V, Centre.standard, familyMonomial] using hmem
  · intro i
    have hmax : S.maxWeight = w := by
      rw [maxWeight, ciSup_unique]
      rfl
    rw [hmax]
    show w / r ≤ w
    exact div_le_self hw0.le (by exact_mod_cast hr1)
  · rw [dimOne_psi, dimOne_psi, gaugeKappa_one]
    show g.c 0 * (w / r) ≤ g.c 0 * w - 1 / 2 * g.c (Fin.last 0) * S.defect V.Y
    have hc := g.pos 0
    have hlast : g.c (Fin.last 0) = g.c 0 := rfl
    rw [hlast]
    have hdef : S.defect V.Y = w - (S.ubar (X 0)).toReal := by
      simp [defect, V, Centre.standard, hwdef]
    have hdw : S.defect V.Y ≤ w := by
      rw [hdef]
      linarith [ENNReal.toReal_nonneg (a := S.ubar (X 0))]
    rcases Nat.lt_or_ge 1 r with h2 | h1
    · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast h2
      have h3 : w / r ≤ w / 2 := div_le_div_of_nonneg_left hw0.le (by norm_num) hr2
      nlinarith
    · have hr : r = 1 := le_antisymm h1 hr1
      have hX : (X 0 : S.Ser) ∈ S.Fbar w := by
        rw [hFbar, hr, div_self hw0.ne', Nat.ceil_one, one_mul, pow_one]
        exact Ideal.subset_span rfl
      have hle : ENNReal.ofReal w ≤ S.ubar (X 0) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hw0.le]
        exact le_iSup₂ (f := fun (a : ℝ≥0) (_ : (X 0 : S.Ser) ∈ S.Fbar a) => (a : ℝ≥0∞))
          ⟨w, hw0.le⟩ hX
      have htop := S.ubar_ne_top (dimOne_X_ne_zero (K := S.k))
      have hwu : w ≤ (S.ubar (X 0)).toReal := (ENNReal.ofReal_le_iff_le_toReal htop).1 hle
      have hd0 : S.defect V.Y ≤ 0 := by
        rw [hdef]
        linarith
      have hrr : (r : ℝ) = 1 := by exact_mod_cast hr
      rw [hrr, div_one]
      nlinarith

theorem idealL_eq_span_pow_minpoly (S : Setting.{u} p 1) (hw : 0 < S.centre.w 0) :
    ∃ G : Polynomial (PowerSeries S.k), G.Monic ∧
      G.map (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) =
        minpoly (LaurentSeries S.k) (S.xi 0) ∧
      ∀ a : ℝ, 0 ≤ a → S.idealL a =
        Ideal.span {(Polynomial.eval₂ (MvPowerSeries.C) (X 0) G) ^ ⌈a / S.centre.w 0⌉₊} :=
  ⟨minpoly (PowerSeries S.k) (S.xi 0), minpoly.monic (S.xi_isIntegral 0),
    (dimOne_minpoly_eq S).symm, fun a _ => dimOne_idealL_eq S hw a⟩

end Setting

theorem limitConclusion_one {p : ℕ} (g : Gauge 1) (S : Setting.{u} p 1)
    (hw : ∀ i, 0 < S.centre.w i) : LimitConclusion g S :=
  Setting.dimOne_limitConclusion g S hw

end LimitLemma

end LargeCharacteristic

end
