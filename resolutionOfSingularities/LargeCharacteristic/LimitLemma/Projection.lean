import LargeCharacteristic.LimitLemma.GenericChange
import LargeCharacteristic.LimitLemma.TailSetting
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem exists_projectedData {p n : ℕ} [Fact p.Prime] (g : Gauge (n + 2))
    (hG : ConditionG (n + 2) g.c p) (S₀ : Setting.{u} p (n + 2)) (hw : ∀ i, 0 < S₀.centre.w i)
    (ih : ∀ S' : Setting.{u} p (n + 1), (∀ i, 0 < S'.centre.w i) →
      LimitConclusion (tailGauge g) S') :
    ∃ (S : Setting.{u} p (n + 2)) (_ : S₀.GenericChangeData S), Nonempty (ProjectedData g S) := by
  obtain ⟨imax, himax⟩ := Finite.exists_max S₀.centre.w
  obtain ⟨S, D, hD⟩ := exists_genericChangeData S₀ hw (Equiv.swap 0 imax)
  have hwS : ∀ i, 0 < S.centre.w i := Setting.BaseChange.weights_pos ⟨D.toBaseChangeData⟩ hw
  have hwe : ∀ i, S.centre.w i = S₀.centre.w (Equiv.swap 0 imax i) := fun i => by
    rw [D.weights_eq, hD]; rfl
  have h0 : S.centre.w 0 = S.maxWeight := by
    apply le_antisymm (le_ciSup (Finite.bddAbove_range _) 0)
    refine ciSup_le fun j => ?_
    rw [hwe j, hwe 0, Equiv.swap_apply_left]
    exact himax _
  obtain ⟨ctilde, a, hct, ha, hC⟩ := exists_split_of_genericChangeData D hw h0
  obtain ⟨be1, cu, hbe1, hbe1R, hcu, hucu, hmax⟩ := exists_max_ubar_of_genericChangeData D hw
  have hwT : ∀ i, 0 < (S.tailSetting a ha).centre.w i := fun i => hwS i.succ
  exact ⟨S, D, nonempty_projectedData_of_split g hG hwS h0 ctilde hct a ha hC be1 cu hbe1 hbe1R
    hcu hucu hmax (ih _ hwT)⟩

theorem psi_eq_of_forall_le_zero {m : ℕ} (g : Gauge (m + 2)) {ω : Fin (m + 2) → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (h0 : ∀ i, ω i ≤ ω 0) :
    g.psi ω = g.c 0 * ω 0 + (tailGauge g).psi (Fin.tail ω) := by
  classical
  haveI : Nonempty (Fin (m + 2) ↪ Fin (m + 2)) := ⟨Function.Embedding.refl _⟩
  haveI : Nonempty (Fin (m + 1) ↪ Fin (m + 1)) := ⟨Function.Embedding.refl _⟩
  apply le_antisymm
  · refine ciSup_le fun ι => ?_
    obtain ⟨t, ht⟩ : ∃ t, ι t = 0 := Finite.injective_iff_surjective.1 ι.injective 0
    set ι2 : Fin (m + 2) ↪ Fin (m + 2) := (Equiv.swap 0 t).toEmbedding.trans ι with hι2
    have hι20 : ι2 0 = 0 := by simp [hι2, ht]
    have e1 : ∑ s, g.c (ι2 s) * ω s = ∑ s, g.c (ι s) * ω (Equiv.swap 0 t s) := by
      rw [← Equiv.sum_comp (Equiv.swap 0 t) (fun s => g.c (ι s) * ω (Equiv.swap 0 t s))]
      simp [hι2]
    have h1 : ∑ s, g.c (ι s) * ω s ≤ ∑ s, g.c (ι2 s) * ω s := by
      rw [e1]
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · have hd : ∑ s, g.c (ι s) * ω (Equiv.swap 0 t s) - ∑ s, g.c (ι s) * ω s =
            (g.c 0 - g.c (ι 0)) * (ω 0 - ω t) := by
          rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add 0 t (Ne.symm ht0)]
          · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, ht]
            ring
          · rintro x ⟨hx0, hxt⟩
            simp [Equiv.swap_apply_of_ne_of_ne hx0 hxt]
        have hc : g.c (ι 0) ≤ g.c 0 := g.strictAnti.antitone (Fin.zero_le _)
        have hw : ω t ≤ ω 0 := h0 t
        nlinarith
    have hne : ∀ i : Fin (m + 1), ι2 i.succ ≠ 0 := fun i h =>
      Fin.succ_ne_zero i (ι2.injective (h.trans hι20.symm))
    let ι' : Fin (m + 1) ↪ Fin (m + 1) :=
      ⟨fun i => (ι2 i.succ).pred (hne i), fun i j hij => by
        have := (Fin.pred_inj (ha := hne i) (hb := hne j)).1 hij
        exact Fin.succ_injective _ (ι2.injective this)⟩
    have h2 : ∑ s, g.c (ι2 s) * ω s =
        g.c 0 * ω 0 + ∑ i, (tailGauge g).c (ι' i) * Fin.tail ω i := by
      rw [Fin.sum_univ_succ, hι20]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      show g.c (ι2 i.succ) * ω i.succ = g.c ((ι2 i.succ).pred (hne i)).succ * ω i.succ
      rw [Fin.succ_pred]
    have h3 := (tailGauge g).sum_le_psi (Fin.tail ω) ι'
    linarith
  · have key : (tailGauge g).psi (Fin.tail ω) ≤ g.psi ω - g.c 0 * ω 0 := by
      refine ciSup_le fun ι' => ?_
      let ι : Fin (m + 2) ↪ Fin (m + 2) :=
        ⟨Fin.cons 0 fun i => (ι' i).succ, Fin.cons_injective_iff.2
          ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi, (Fin.succ_injective _).comp ι'.injective⟩⟩
      have h := g.sum_le_psi ω ι
      rw [Fin.sum_univ_succ] at h
      simp only [ι, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ] at h
      simp only [tailGauge, Fin.tail]
      linarith
    linarith

private theorem projection_ideal_le_of_weights_le {σ k : Type*} [Fintype σ] [Field k]
    {C C' : Centre σ k} (hY : C.Y = C'.Y) (hw : ∀ s, C.w s ≤ C'.w s) (a : ℝ) :
    C.ideal a ≤ C'.ideal a := by
  unfold Centre.ideal
  apply Ideal.span_mono
  rintro _ ⟨e, he, rfl⟩
  refine ⟨e, he.trans ?_, by rw [hY]⟩
  unfold exponentWeight
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hw s) (Nat.cast_nonneg _)

private theorem projection_mem_ideal_of_le_value {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {g : MvPowerSeries σ k} {a : ℝ} (h : ENNReal.ofReal a ≤ C.value g) :
    g ∈ C.ideal a := by
  rw [C.ideal_eq_iInf_lt a]
  simp only [Submodule.mem_iInf]
  intro a' ha'
  rcases lt_or_ge a' 0 with h0 | h0
  · rw [C.ideal_of_nonpos h0.le]
    trivial
  · have hlt : ENNReal.ofReal a' < C.value g :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 ha') h
    obtain ⟨b, hb, hab⟩ : ∃ b : ℝ≥0, g ∈ C.ideal b ∧ ENNReal.ofReal a' < b := by
      simpa [Centre.value, lt_iSup_iff] using hlt
    refine C.ideal_antitone ?_ hb
    rw [← ENNReal.ofReal_coe_nnreal] at hab
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 hab).le

private theorem projection_pow_mem_ideal {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {u : MvPowerSeries σ k} {t : ℝ} (hu : u ∈ C.ideal t) (j : ℕ) : u ^ j ∈ C.ideal (j * t) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
    trivial
  | succ j ih =>
    have := C.ideal_mul_le _ _ (Ideal.mul_mem_mul ih hu)
    rw [pow_succ]
    convert this using 2
    push_cast
    ring

def evalFirst {R : Type*} [CommRing R] {m : ℕ} (c : MvPowerSeries (Fin m) R)
    (g : MvPowerSeries (Fin (m + 1)) R) : MvPowerSeries (Fin m) R :=
  MvPowerSeries.subst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) R) g

theorem seriesOrder_le_evalFirst {k : Type*} [Field k] {m : ℕ} {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0) (g : MvPowerSeries (Fin (m + 1)) k) :
    seriesOrder g ≤ seriesOrder (evalFirst c g) := by
  have ha : MvPowerSeries.HasSubst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simpa using hc
      · simp
  have h1 : (1 : ℕ∞) ≤ ⨅ i, ((Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) i).order := by
    refine le_iInf fun i => ?_
    rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hc
    · simp
  have h2 := MvPowerSeries.le_order_subst ha g
  calc seriesOrder g = 1 * g.order := (one_mul _).symm
    _ ≤ (⨅ i, ((Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) i).order) * g.order := by
        gcongr
    _ ≤ _ := h2

theorem mem_ideal_of_tailEmb_mem {R : Type*} [Field R] {m : ℕ} (Ct : Centre (Fin m) R)
    (C' : Centre (Fin (m + 1)) R) {c : MvPowerSeries (Fin m) R} (hc : constantCoeff c = 0)
    (hY : C'.Y = Fin.cons (X 0 - tailEmb R m c) (fun i => tailEmb R m (Ct.Y i)))
    (hw : ∀ i, C'.w i.succ = Ct.w i) (t : ℝ) {h : MvPowerSeries (Fin m) R}
    (hh : tailEmb R m h ∈ C'.ideal t) : h ∈ Ct.ideal t := by
  classical
  have ha : MvPowerSeries.HasSubst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simpa using hc
      · simp
  set π := MvPowerSeries.substAlgHom (R := R) ha with hπdef
  have hπX : ∀ s, π (X s) = (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) R) s := fun s => by
    rw [hπdef, MvPowerSeries.substAlgHom_X]
  have hπemb : ∀ f, π (tailEmb R m f) = f := by
    intro f
    rw [hπdef, MvPowerSeries.substAlgHom_apply]
    unfold tailEmb
    rw [MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp Fin.succ) ha]
    have : (fun s => MvPowerSeries.subst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) R)
        ((X ∘ Fin.succ : Fin m → MvPowerSeries (Fin (m + 1)) R) s)) = X := by
      funext s
      simp [MvPowerSeries.subst_X ha]
    rw [this, MvPowerSeries.subst_self]
    rfl
  have hπY0 : π (C'.Y 0) = 0 := by
    rw [hY, Fin.cons_zero, map_sub, hπX, hπemb]
    simp
  have hπYs : ∀ i, π (C'.Y i.succ) = Ct.Y i := fun i => by
    rw [hY, Fin.cons_succ, hπemb]
  have hmap : Ideal.map π (C'.ideal t) ≤ Ct.ideal t := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    have hprod : π (familyMonomial C'.Y β) =
        π (C'.Y 0) ^ β 0 * ∏ i : Fin m, Ct.Y i ^ β i.succ := by
      rw [familyMonomial, Fin.prod_univ_succ, map_mul, map_pow, map_prod]
      simp only [map_pow, hπYs]
    by_cases hβ0 : β 0 = 0
    · rw [hprod, hβ0, pow_zero, one_mul]
      refine Ideal.subset_span ⟨Finsupp.tail β, ?_, ?_⟩
      · refine hβ.trans (le_of_eq ?_)
        simp [exponentWeight, Fin.sum_univ_succ, hβ0, hw, Finsupp.tail_apply]
      · simp [familyMonomial, Finsupp.tail_apply]
    · rw [hprod, hπY0, zero_pow hβ0, zero_mul]
      exact Ideal.zero_mem _
  have := hmap (Ideal.mem_map_of_mem π hh)
  rwa [hπemb] at this

private theorem taylor_cons_sub {m : ℕ} (l j : ℕ) (e : Fin m →₀ ℕ) :
    Finsupp.cons l e - Finsupp.single 0 j = Finsupp.cons (l - j) e := by
  ext s
  refine Fin.cases ?_ (fun i => ?_) s
  · simp
  · simp

private theorem taylor_coeff_X_pow_mul_tailEmb {k : Type*} [CommRing k] {m : ℕ} (j l : ℕ)
    (e : Fin m →₀ ℕ) (h : MvPowerSeries (Fin m) k) :
    coeff (Finsupp.cons l e) ((X 0 : MvPowerSeries (Fin (m + 1)) k) ^ j * tailEmb k m h) =
      if l = j then coeff e h else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases hjl : j ≤ l
  · rw [if_pos (Finsupp.single_le_iff.2 (by simpa using hjl)), one_mul, taylor_cons_sub]
    by_cases hlj : l = j
    · subst hlj
      have hemb : Finsupp.cons (l - l) e = Finsupp.embDomain (Fin.succEmb m) e := by
        ext s
        refine Fin.cases ?_ (fun i => ?_) s
        · rw [Finsupp.embDomain_notin_range]
          · simp
          · rintro ⟨i, hi⟩
            exact Fin.succ_ne_zero i hi
        · rw [show i.succ = Fin.succEmb m i from rfl, Finsupp.embDomain_apply]
          simp
      rw [if_pos rfl, hemb]
      exact MvPowerSeries.coeff_embDomain_rename (Fin.succEmb m) h e
    · rw [if_neg hlj]
      apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨d, hd⟩
      have h0 := congrArg (fun x : Fin (m + 1) →₀ ℕ => x 0) hd
      simp only [Finsupp.cons_zero] at h0
      rw [Finsupp.mapDomain_notin_range] at h0
      · omega
      · rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi
  · rw [if_neg (fun h => hjl (by simpa using Finsupp.single_le_iff.1 h)), if_neg (by omega)]

private theorem taylor_coeff_prod {k : Type*} [Field k] {m : ℕ} (c : MvPowerSeries (Fin m) k)
    (j : ℕ) (e : Fin m →₀ ℕ) (d : Fin (m + 1) →₀ ℕ) :
    coeff (Finsupp.cons j e) (d.prod fun s n =>
      (Fin.cons (X 0 + tailEmb k m c) (fun i => X i.succ) :
        Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k) s ^ n) =
    if j ≤ d 0 then ((d 0).choose j : k) * coeff e (c ^ (d 0 - j) * ∏ i : Fin m, X i ^ d i.succ)
    else 0 := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hM : ∏ i : Fin m, (X i.succ : MvPowerSeries (Fin (m + 1)) k) ^ d i.succ =
      tailEmb k m (∏ i : Fin m, X i ^ d i.succ) := by
    simp [tailEmb, map_prod, map_pow, MvPowerSeries.rename_X]
  rw [hM, add_pow, Finset.sum_mul, map_sum]
  have hterm : ∀ l ∈ Finset.range (d 0 + 1),
      coeff (Finsupp.cons j e) ((X 0) ^ l * (tailEmb k m c) ^ (d 0 - l) *
        ((d 0).choose l : MvPowerSeries (Fin (m + 1)) k) * tailEmb k m (∏ i : Fin m, X i ^ d i.succ)) =
      if j = l then ((d 0).choose j : k) * coeff e (c ^ (d 0 - j) * ∏ i : Fin m, X i ^ d i.succ)
      else 0 := by
    intro l _
    have hcast : ((d 0).choose l : MvPowerSeries (Fin (m + 1)) k) =
        tailEmb k m (C ((d 0).choose l : k)) := by
      rw [tailEmb, MvPowerSeries.rename_C, map_natCast]
    have hre : (X 0 : MvPowerSeries (Fin (m + 1)) k) ^ l * (tailEmb k m c) ^ (d 0 - l) *
        ((d 0).choose l : MvPowerSeries (Fin (m + 1)) k) * tailEmb k m (∏ i : Fin m, X i ^ d i.succ) =
        X 0 ^ l * tailEmb k m (c ^ (d 0 - l) * (∏ i : Fin m, X i ^ d i.succ) *
          C ((d 0).choose l : k)) := by
      rw [hcast]
      simp only [map_mul, map_pow]
      ring
    rw [hre, taylor_coeff_X_pow_mul_tailEmb, coeff_mul_C]
    by_cases hjl : l = j
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg (Ne.symm hjl), if_neg (Ne.symm hjl)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff]

private theorem taylor_coeff_translate {k : Type*} [Field k] {m : ℕ} {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0) (f : MvPowerSeries (Fin (m + 1)) k) (j : ℕ) (e : Fin m →₀ ℕ) :
    coeff (Finsupp.cons j e) (MvPowerSeries.subst
      (Fin.cons (X 0 + tailEmb k m c) (fun i => X i.succ) :
        Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k) f) =
    coeff e (evalFirst c (hasseDeriv (Finsupp.single 0 j) f)) := by
  classical
  have ha : MvPowerSeries.HasSubst (Fin.cons (X 0 + tailEmb k m c) (fun i => X i.succ) :
      Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simp [tailEmb, MvPowerSeries.constantCoeff_rename, hc]
      · simp
  have hb : MvPowerSeries.HasSubst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simpa using hc
      · simp
  rw [MvPowerSeries.coeff_subst ha, evalFirst, MvPowerSeries.coeff_subst hb]
  simp_rw [taylor_coeff_prod c j e]
  have hprodb : ∀ β : Fin (m + 1) →₀ ℕ, (β.prod fun s n =>
      (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) s ^ n) =
      c ^ β 0 * ∏ i : Fin m, X i ^ β i.succ := by
    intro β
    rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Fin.prod_univ_succ]
    simp
  have hch : ∀ β : Fin (m + 1) →₀ ℕ, (∏ s ∈ (Finsupp.single (0 : Fin (m + 1)) j).support,
      ((β s + Finsupp.single (0 : Fin (m + 1)) j s).choose (Finsupp.single (0 : Fin (m + 1)) j s) : k)) =
      ((β 0 + j).choose j : k) := by
    intro β
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [Finsupp.support_single_ne_zero _ hj, Finset.prod_singleton]
      simp
  simp_rw [hprodb, coeff_hasseDeriv, hch]
  set F : (Fin (m + 1) →₀ ℕ) → k := fun d => coeff d f • (if j ≤ d 0 then
    ((d 0).choose j : k) * coeff e (c ^ (d 0 - j) * ∏ i : Fin m, X i ^ d i.succ) else 0) with hF
  have hsupp : Function.support F ⊆ Set.range (fun β : Fin (m + 1) →₀ ℕ => β + Finsupp.single 0 j) := by
    intro d hd
    by_cases h : j ≤ d 0
    · refine ⟨d - Finsupp.single 0 j, ?_⟩
      ext s
      refine Fin.cases ?_ (fun i => ?_) s
      · simp [Nat.sub_add_cancel h]
      · simp
    · exact absurd (by simp [hF, h]) hd
  have key : ∑ᶠ d, F d = ∑ᶠ β, F (β + Finsupp.single 0 j) := by
    rw [← finsum_mem_univ, ← finsum_mem_range (add_left_injective (Finsupp.single 0 j))]
    apply finsum_mem_inter_support_eq
    ext d
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and]
    exact ⟨fun hd => ⟨hsupp hd, hd⟩, fun h => h.2⟩
  rw [key]
  refine finsum_congr fun β => ?_
  simp only [hF, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, smul_eq_mul,
    le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
  have hz : ∀ x : Fin m, ((0 : Fin (m + 1)) = x.succ) ↔ False :=
    fun x => ⟨fun h => Fin.succ_ne_zero x h.symm, False.elim⟩
  simp only [Finsupp.single_apply, hz, if_false, pow_zero, mul_one]
  ring

theorem taylorFirst {k : Type*} [Field k] {m : ℕ} {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0) (f : MvPowerSeries (Fin (m + 1)) k) (N : ℕ) :
    ∃ r, f = ∑ j ∈ Finset.range N, (X 0 - tailEmb k m c) ^ j *
        tailEmb k m (evalFirst c (hasseDeriv (Finsupp.single 0 j) f)) +
      (X 0 - tailEmb k m c) ^ N * r := by
  classical
  set a : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k :=
    Fin.cons (X 0 + tailEmb k m c) (fun i => X i.succ) with ha_def
  set a' : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k :=
    Fin.cons (X 0 - tailEmb k m c) (fun i => X i.succ) with ha'_def
  have hcr : constantCoeff (tailEmb k m c) = 0 := by
    simp [tailEmb, MvPowerSeries.constantCoeff_rename, hc]
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simp [ha_def, hcr]
      · simp [ha_def]
  have ha' : MvPowerSeries.HasSubst a' :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      refine Fin.cases ?_ (fun i => ?_) s
      · simp [ha'_def, hcr]
      · simp [ha'_def]
  set ψ := MvPowerSeries.substAlgHom (R := k) ha' with hψ
  have hψX : ∀ s, ψ (X s) = a' s := fun s => by rw [hψ, MvPowerSeries.substAlgHom_X]
  have hψemb : ∀ h : MvPowerSeries (Fin m) k, ψ (tailEmb k m h) = tailEmb k m h := by
    intro h
    rw [hψ, MvPowerSeries.substAlgHom_apply]
    unfold tailEmb
    rw [MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp Fin.succ) ha']
    congr 1
    funext i
    show MvPowerSeries.subst a' (X i.succ) = X i.succ
    rw [MvPowerSeries.subst_X ha']
    simp [ha'_def]
  set G := MvPowerSeries.subst a f with hG
  have hinv : ψ G = f := by
    rw [hψ, MvPowerSeries.substAlgHom_apply, hG, MvPowerSeries.subst_comp_subst_apply ha ha']
    have : (fun s => MvPowerSeries.subst a' (a s)) = X := by
      funext s
      refine Fin.cases ?_ (fun i => ?_) s
      · have h1 : MvPowerSeries.subst a' (tailEmb k m c) = tailEmb k m c := by
          have := hψemb c
          rwa [hψ, MvPowerSeries.substAlgHom_apply] at this
        simp only [ha_def, Fin.cons_zero]
        rw [MvPowerSeries.subst_add ha', MvPowerSeries.subst_X ha', h1]
        simp [ha'_def]
      · show MvPowerSeries.subst a' (a i.succ) = X i.succ
        simp only [ha_def, Fin.cons_succ]
        rw [MvPowerSeries.subst_X ha']
        simp [ha'_def]
    rw [this, MvPowerSeries.subst_self]
    rfl
  let GN : MvPowerSeries (Fin (m + 1)) k := fun d => coeff (d + Finsupp.single 0 N) G
  have hdec : G = ∑ j ∈ Finset.range N, (X 0) ^ j *
      tailEmb k m (evalFirst c (hasseDeriv (Finsupp.single 0 j) f)) + (X 0) ^ N * GN := by
    ext d
    rw [← Finsupp.cons_tail d]
    rw [map_add, map_sum]
    simp_rw [taylor_coeff_X_pow_mul_tailEmb]
    rw [Finset.sum_ite_eq, hG, taylor_coeff_translate hc, X_pow_eq, coeff_monomial_mul]
    by_cases hl : d 0 < N
    · rw [if_pos (Finset.mem_range.2 (by simpa using hl)),
        if_neg (fun h => by have := Finsupp.single_le_iff.1 h; simp at this; omega), add_zero]
    · rw [if_neg (fun h => hl (by simpa using Finset.mem_range.1 h)),
        if_pos (Finsupp.single_le_iff.2 (by simp; omega)), zero_add, one_mul, taylor_cons_sub]
      show _ = coeff (Finsupp.cons (Finsupp.cons (d 0) (Finsupp.tail d) 0 - N) (Finsupp.tail d) +
        Finsupp.single 0 N) (MvPowerSeries.subst a f)
      have : Finsupp.cons (Finsupp.cons (d 0) (Finsupp.tail d) 0 - N) (Finsupp.tail d) +
          Finsupp.single 0 N = Finsupp.cons (d 0) (Finsupp.tail d) := by
        ext s
        refine Fin.cases ?_ (fun i => ?_) s
        · simp
          omega
        · simp [Finsupp.tail_apply]
      rw [this, taylor_coeff_translate hc]
  refine ⟨ψ GN, ?_⟩
  conv_lhs => rw [← hinv, hdec]
  simp only [map_add, map_sum, map_mul, map_pow, hψX, hψemb, ha'_def, Fin.cons_zero]

theorem mem_ideal_of_evalFirst {k : Type*} [Field k] {m : ℕ} {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0) (V : Centre (Fin (m + 1)) k) (W : Centre (Fin m) k)
    (hY : V.Y = Fin.cons (X 0 - tailEmb k m c) (fun i => tailEmb k m (W.Y i)))
    (hw : ∀ i, V.w i.succ = W.w i) (a : ℝ) (g : MvPowerSeries (Fin (m + 1)) k)
    (h : ∀ j : ℕ, evalFirst c (hasseDeriv (Finsupp.single 0 j) g) ∈ W.ideal (a - j * V.w 0)) :
    g ∈ V.ideal a := by
  classical
  rw [← krull_iInf_sup_pow (V.ideal a)]
  refine (Submodule.mem_iInf _).2 fun N => ?_
  obtain ⟨r, hr⟩ := taylorFirst hc g N
  have hu : X 0 - tailEmb k m c ∈ V.ideal (V.w 0) := by
    have := V.Y_mem_ideal 0
    rwa [hY, Fin.cons_zero] at this
  have hum : X 0 - tailEmb k m c ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (m + 1)) k) := by
    rw [← seriesMaximalIdeal_eq]
    have := V.isParameters.mem_maximalIdeal 0
    rwa [hY, Fin.cons_zero] at this
  rw [hr]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.sum_mem _ fun j _ => ?_))
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hum N)))
  have hD : tailEmb k m (evalFirst c (hasseDeriv (Finsupp.single 0 j) g)) ∈
      V.ideal (a - j * V.w 0) := by
    refine tailEmb_map_ideal_le W V (fun i => ?_) hw _ (Ideal.mem_map_of_mem _ ?_)
    · rw [hY, Fin.cons_succ]
    · exact h j
  have := V.ideal_mul_le _ _ (Ideal.mul_mem_mul (projection_pow_mem_ideal V hu j) hD)
  convert this using 2
  ring

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

private theorem projection_embA_mem_ideal (Z : ℝ≥0) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) {a : ℝ} {h : MvPowerSeries (Fin (n + 1)) S.k}
    (hh : h ∈ (P.vZ Z).ideal a) : S.embA h ∈ (P.centreV Z c hc).ideal a := by
  have key : Ideal.map S.embA ((P.vZ Z).ideal a) ≤ (P.centreV Z c hc).ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨Finsupp.cons 0 e, ?_, ?_⟩
    · simpa [exponentWeight, Fin.sum_univ_succ, centreV, splitCentre, vZ] using he
    · simp [familyMonomial, Fin.prod_univ_succ, centreV, splitCentre, vZ, map_prod, map_pow]
  exact key (Ideal.mem_map_of_mem _ hh)

theorem io_tailEmb (g : P.tail.Lam) :
    S.io (tailEmb (PowerSeries S.k) (n + 1) g) = tailEmb S.K' (n + 1) (P.tail.io g) := by
  exact S.io_tailEmb P.a P.a_isParameters g

theorem ubar_tail_le (h : MvPowerSeries (Fin (n + 1)) S.k) :
    P.tail.ubar h ≤ S.ubar (S.embA h) := by
  exact S.ubar_tailSetting_le P.ctilde P.a P.a_isParameters P.centre_equiv h

theorem vZ_value_ge (Z : ℝ≥0) (h : MvPowerSeries (Fin (n + 1)) S.k) :
    (P.vZ 0).value h + (Z : ℝ≥0∞) * ((seriesOrder h : ℕ∞) : ℝ≥0∞) ≤ (P.vZ Z).value h := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  rw [(P.vZ Z).value_eq_iInf (φ := φ) hφ h, (P.vZ 0).value_eq_iInf (φ := φ) hφ h]
  refine le_iInf₂ fun e he => ?_
  have hh : h ≠ 0 := by
    rintro rfl
    simp at he
  have hmap : Ideal.map φ (seriesMaximalIdeal (Fin (n + 1)) S.k) ≤
      seriesMaximalIdeal (Fin (n + 1)) S.k := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, seriesMaximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [seriesMaximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hg
    exact hg (by simpa using hu.map φ.symm)
  have hord : seriesOrder h ≤ (e.degree : ℕ∞) := by
    have h1 : (φ h).order ≤ e.degree := MvPowerSeries.order_le he
    have hne : seriesOrder h ≠ ⊤ := by simpa [seriesOrder] using hh
    set d := (seriesOrder h).toNat with hd
    have hd' : (d : ℕ∞) = seriesOrder h := ENat.coe_toNat hne
    have hmem : h ∈ seriesMaximalIdeal (Fin (n + 1)) S.k ^ d :=
      (le_seriesOrder_iff_mem_pow h d).1 hd'.le
    have hmem' : φ h ∈ seriesMaximalIdeal (Fin (n + 1)) S.k ^ d := by
      have : φ h ∈ Ideal.map φ (seriesMaximalIdeal (Fin (n + 1)) S.k ^ d) :=
        Ideal.mem_map_of_mem _ hmem
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono hmap d this
    have h2 := (le_seriesOrder_iff_mem_pow (φ h) d).2 hmem'
    rw [← hd']
    exact h2.trans h1
  have hw : exponentWeight (P.vZ Z).w e =
      exponentWeight (P.vZ 0).w e + (Z : ℝ) * (e.degree : ℝ) := by
    simp only [exponentWeight, vZ, NNReal.coe_zero, add_zero, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hw0 : 0 ≤ exponentWeight (P.vZ 0).w e :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ((P.vZ 0).nonneg i)
  rw [hw, ENNReal.ofReal_add hw0 (by positivity)]
  refine add_le_add (iInf₂_le e he) ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg Z), ENNReal.ofReal_coe_nnreal]
  gcongr
  rw [ENNReal.ofReal_natCast]
  exact_mod_cast hord

theorem dominates_centreV_mono {Z Z' : ℝ≥0} (hZ : Z ≤ Z') (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) (h : S.Dominates (P.centreV Z c hc)) :
    S.Dominates (P.centreV Z' c hc) := by
  intro a ha
  refine (h a ha).trans (projection_ideal_le_of_weights_le (C := P.centreV Z c hc)
    (C' := P.centreV Z' c hc) rfl (fun s => ?_) a)
  refine Fin.cases ?_ (fun i => ?_) s
  · simp [centreV, splitCentre]
  · simp only [centreV, splitCentre, Fin.cons_succ]
    have : (Z : ℝ) ≤ Z' := by exact_mod_cast hZ
    linarith

theorem dominates_centreVCap {Z : ℝ≥0} (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) (h : S.Dominates (P.centreV Z c hc)) :
    S.Dominates (P.centreVCap Z c hc) := by
  refine S.dominates_min_maxWeight h _ rfl ?_
  funext s
  refine Fin.cases ?_ (fun i => ?_) s
  · simp [centreV, centreVCap, splitCentre]
  · simp [centreV, centreVCap, splitCentre]

private theorem projection_X0_dvd {R : Type*} [CommRing R] {m : ℕ}
    (h : MvPowerSeries (Fin (m + 1)) R) :
    (X 0 : MvPowerSeries (Fin (m + 1)) R) ∣
      h - rename Fin.succ (killCompl (Fin.succEmb m) h) := by
  classical
  let q : MvPowerSeries (Fin (m + 1)) R := fun d => coeff (d + Finsupp.single 0 1)
    (h - rename Fin.succ (killCompl (Fin.succEmb m) h))
  refine ⟨q, ?_⟩
  ext d
  rw [X, coeff_monomial_mul]
  by_cases hd : 1 ≤ d 0
  · rw [if_pos (Finsupp.single_le_iff.2 hd), one_mul]
    show _ = coeff (d - Finsupp.single 0 1 + Finsupp.single 0 1)
      (h - rename Fin.succ (killCompl (Fin.succEmb m) h))
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hd)]
  · rw [if_neg (fun h' => hd (Finsupp.single_le_iff.1 h'))]
    have hd0 : d 0 = 0 := by omega
    have hemb : d = Finsupp.embDomain (Fin.succEmb m) (Finsupp.tail d) := by
      ext s
      refine Fin.cases ?_ (fun i => ?_) s
      · rw [Finsupp.embDomain_notin_range, hd0]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi
      · rw [show i.succ = Fin.succEmb m i from rfl, Finsupp.embDomain_apply_self, Finsupp.tail_apply]
        rfl
    rw [map_sub, hemb, show (rename Fin.succ : MvPowerSeries (Fin m) R →ₐ[R] _) =
      rename (Fin.succEmb m) from rfl, coeff_embDomain_rename, coeff_killCompl, sub_self]

theorem exists_lift_cu_root (hw : ∀ i, 0 < S.centre.w i) :
    ∃ ct : P.tail.Lam, P.tail.red ct = P.cu ∧
      ENNReal.ofReal P.be1 ≤ S.nuK (X 0 - tailEmb (PowerSeries S.k) (n + 1) ct) := by
  classical
  have hne : (X 0 - S.embA P.cu : S.Ser) ≠ 0 := by
    intro h0
    have := firstVariableSplit_coeff_X_sub (k := S.k) P.cu
    rw [show (X 0 - rename Fin.succ P.cu : MvPowerSeries (Fin (n + 2)) S.k) = X 0 - S.embA P.cu
      from rfl, h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨G, hGred, hGnu⟩ := S.exists_lift_nuK_eq_ubar hw hne
  rw [P.ubar_x_sub_cu] at hGnu
  set Xc : Fin (n + 2) → S.Lam := Fin.cons G (fun i => X i.succ) with hXc
  have hX : S.IsCoordinates Xc := by
    show IsParameters (fun i => S.red (Xc i))
    have : (fun i => S.red (Xc i)) = (Fin.cons (X 0 - tailEmb S.k (n + 1) P.cu)
        (fun i => tailEmb S.k (n + 1) ((X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.k) i)) :
          Fin (n + 2) → S.Ser) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [hXc, Fin.cons_zero, hGred]
      · simp [hXc, Setting.red, tailEmb, MvPowerSeries.map_X, MvPowerSeries.rename_X]
    rw [this]
    exact isParameters_cons_sub isParameters_X P.constantCoeff_cu
  obtain ⟨φ, hφ⟩ := S.exists_algEquiv_of_isCoordinates hX
  have hfix : ∀ a : P.tail.Lam, φ (tailEmb (PowerSeries S.k) (n + 1) a) =
      tailEmb (PowerSeries S.k) (n + 1) a := by
    intro a
    have := AdicSubst.ringHom_eq_of_isNilpotent
      (φ.toRingHom.comp (tailEmb (PowerSeries S.k) (n + 1)).toRingHom)
      (tailEmb (PowerSeries S.k) (n + 1)).toRingHom
      (fun c => by
        show φ (tailEmb (PowerSeries S.k) (n + 1) (C c)) = tailEmb (PowerSeries S.k) (n + 1) (C c)
        rw [show tailEmb (PowerSeries S.k) (n + 1) (C c) = C c from MvPowerSeries.rename_C _ c]
        exact φ.commutes c)
      (fun i => by
        show φ (tailEmb (PowerSeries S.k) (n + 1) (X i)) = tailEmb (PowerSeries S.k) (n + 1) (X i)
        rw [show tailEmb (PowerSeries S.k) (n + 1) (X i) = X i.succ from MvPowerSeries.rename_X _ i,
          hφ]
        rfl)
      (fun i => by
        show IsNilpotent (constantCoeff (φ (tailEmb (PowerSeries S.k) (n + 1) (X i))))
        rw [show tailEmb (PowerSeries S.k) (n + 1) (X i) = X i.succ from MvPowerSeries.rename_X _ i,
          hφ]
        simp [hXc])
    exact RingHom.congr_fun this a
  set h := φ.symm (X 0) with hh
  set ct : P.tail.Lam := killCompl (Fin.succEmb (n + 1)) h with hct
  obtain ⟨q, hq⟩ := projection_X0_dvd h
  have hmain : X 0 - tailEmb (PowerSeries S.k) (n + 1) ct = G * φ q := by
    have h1 : h = tailEmb (PowerSeries S.k) (n + 1) ct + X 0 * q := by
      rw [← hq]
      simp [tailEmb, hct]
    have h2 := congrArg φ h1
    rw [hh, AlgEquiv.apply_symm_apply, map_add, map_mul, hfix, hφ 0] at h2
    simp only [hXc, Fin.cons_zero] at h2
    linear_combination h2
  refine ⟨ct, ?_, ?_⟩
  · set r := S.red (φ q) with hr
    have hred : X 0 - S.embA (P.tail.red ct) = (X 0 - S.embA P.cu) * r := by
      have := congrArg S.red hmain
      rw [map_sub, map_mul, hGred] at this
      rw [hr, ← this]
      congr 1
      · simp [Setting.red, MvPowerSeries.map_X]
      · exact MvPowerSeries.rename_map Fin.succ (PowerSeries.constantCoeff (R := S.k)) ct
    have hcu : X 0 - S.embA P.cu ∈ seriesMaximalIdeal (Fin (n + 2)) S.k := by
      rw [mem_seriesMaximalIdeal]
      simp [Setting.embA, tailEmb, MvPowerSeries.constantCoeff_rename, P.constantCoeff_cu]
    have hr0 : constantCoeff r = 1 := by
      have hl := congrArg (fun F => linearPart F 0) hred
      rw [mul_comm, firstVariableSplit_linearPart_mul r hcu] at hl
      have e1 := firstVariableSplit_coeff_X_sub (k := S.k) (P.tail.red ct)
      have e2 := firstVariableSplit_coeff_X_sub (k := S.k) P.cu
      simp only [linearPart, Pi.smul_apply, smul_eq_mul] at hl
      rw [show (X 0 - S.embA (P.tail.red ct) : S.Ser) = X 0 - rename Fin.succ (P.tail.red ct)
          from rfl, e1, show (X 0 - S.embA P.cu : S.Ser) = X 0 - rename Fin.succ P.cu from rfl,
          e2, mul_one] at hl
      exact hl.symm
    have hrunit : IsUnit r := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hr0]
      exact isUnit_one
    have hb : MvPowerSeries.HasSubst
        (Fin.cons (P.tail.red ct) X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) S.k) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
        refine Fin.cases ?_ (fun i => ?_) s
        · have := congrArg constantCoeff (show P.tail.red ct = P.tail.red ct from rfl)
          simp only [Fin.cons_zero]
          have hct0 := hred
          have := congrArg (fun F => constantCoeff F) hred
          simp only [map_sub, map_mul, constantCoeff_X, Setting.embA, tailEmb,
            MvPowerSeries.constantCoeff_rename, P.constantCoeff_cu, sub_zero, zero_mul,
            zero_sub, neg_eq_zero] at this
          exact this
        · simp
    set π := MvPowerSeries.substAlgHom (R := S.k) hb with hπ
    have hπX0 : π (X 0) = P.tail.red ct := by rw [hπ, MvPowerSeries.substAlgHom_X]; rfl
    have hπemb : ∀ a, π (S.embA a) = a := by
      intro a
      rw [hπ, MvPowerSeries.substAlgHom_apply]
      show MvPowerSeries.subst _ (rename Fin.succ a) = a
      rw [MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp Fin.succ) hb]
      have : (fun s => MvPowerSeries.subst
          (Fin.cons (P.tail.red ct) X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) S.k)
          ((X ∘ Fin.succ : Fin (n + 1) → MvPowerSeries (Fin (n + 2)) S.k) s)) = X := by
        funext s
        show MvPowerSeries.subst _ (X s.succ) = X s
        rw [MvPowerSeries.subst_X hb]
        rfl
      rw [this, MvPowerSeries.subst_self]
      rfl
    have h3 := congrArg π hred
    rw [map_sub, hπX0, hπemb, sub_self, map_mul, map_sub, hπX0, hπemb] at h3
    have hu : IsUnit (π r) := hrunit.map π
    have := (mul_eq_zero.1 h3.symm).resolve_right hu.ne_zero
    exact sub_eq_zero.1 this
  · rw [hmain]
    show ENNReal.ofReal P.be1 ≤ S.centre.value (S.io (G * φ q))
    rw [map_mul, S.centre.value_mul]
    have : S.nuK G = S.centre.value (S.io G) := rfl
    rw [← this, hGnu]
    exact le_self_add

private theorem projection_monomial_eq_prod {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (γ : σ →₀ ℕ) :
    (monomial γ (1 : R) : MvPowerSeries σ R) = ∏ s, X s ^ γ s := by
  have key : ∀ t : Finset σ, (∏ s ∈ t, (X s : MvPowerSeries σ R) ^ γ s) =
      monomial (∑ s ∈ t, Finsupp.single s (γ s)) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial,
        mul_one]
  rw [key, Finsupp.univ_sum_single]

private theorem taylor_coeff_shift_monomial {R : Type*} [CommRing R] {m : ℕ} (N j : ℕ)
    (e γ : Fin (m + 1) →₀ ℕ) (hγ : γ 0 = 0) :
    coeff (Finsupp.cons j e) (((X 0 : MvPowerSeries (Fin (m + 2)) R) + tailEmb R (m + 1) (X 0)) ^ N *
      tailEmb R (m + 1) (monomial γ 1)) =
    if j ≤ N ∧ e = γ + Finsupp.single 0 (N - j) then (N.choose j : R) else 0 := by
  classical
  rw [add_pow, Finset.sum_mul, map_sum]
  have hterm : ∀ l ∈ Finset.range (N + 1),
      coeff (Finsupp.cons j e) ((X 0 : MvPowerSeries (Fin (m + 2)) R) ^ l *
        tailEmb R (m + 1) (X 0) ^ (N - l) * (N.choose l : MvPowerSeries (Fin (m + 2)) R) *
        tailEmb R (m + 1) (monomial γ 1)) =
      if j = l then (N.choose j : R) * coeff e (monomial (γ + Finsupp.single 0 (N - j)) (1 : R))
      else 0 := by
    intro l _
    have hre : (X 0 : MvPowerSeries (Fin (m + 2)) R) ^ l * tailEmb R (m + 1) (X 0) ^ (N - l) *
        (N.choose l : MvPowerSeries (Fin (m + 2)) R) * tailEmb R (m + 1) (monomial γ 1) =
        X 0 ^ l * tailEmb R (m + 1) (monomial (γ + Finsupp.single 0 (N - l)) 1 *
          C (N.choose l : R)) := by
      have hcast : (N.choose l : MvPowerSeries (Fin (m + 2)) R) =
          tailEmb R (m + 1) (C (N.choose l : R)) := by
        rw [tailEmb, MvPowerSeries.rename_C, map_natCast]
      have hmon : (monomial (γ + Finsupp.single 0 (N - l)) (1 : R) : MvPowerSeries (Fin (m + 1)) R) =
          X 0 ^ (N - l) * monomial γ 1 := by
        rw [X_pow_eq, monomial_mul_monomial, mul_one]
        exact congrArg (fun x => (monomial x (1 : R) : MvPowerSeries (Fin (m + 1)) R)) (add_comm _ _)
      rw [hcast, hmon]
      simp only [map_mul, map_pow]
      ring
    rw [hre, taylor_coeff_X_pow_mul_tailEmb, coeff_mul_C]
    by_cases hjl : l = j
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg (Ne.symm hjl), if_neg (Ne.symm hjl)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, coeff_monomial]
  by_cases hjN : j ≤ N
  · rw [if_pos (Finset.mem_range.2 (by omega))]
    by_cases he : e = γ + Finsupp.single 0 (N - j)
    · rw [if_pos he, if_pos ⟨hjN, he⟩, mul_one]
    · rw [if_neg he, if_neg (fun h => he h.2), mul_zero]
  · rw [if_neg (fun h => hjN (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 h)),
      if_neg (fun h => hjN h.1)]

private theorem taylor_coeff_shift {R : Type*} [CommRing R] {m : ℕ}
    (f : MvPowerSeries (Fin (m + 1)) R) (j : ℕ) (e : Fin (m + 1) →₀ ℕ) :
    coeff (Finsupp.cons j e) (MvPowerSeries.subst
      (fun s : Fin (m + 1) => (X s.succ + if s = 0 then X 0 else 0 : MvPowerSeries (Fin (m + 2)) R))
      f) = coeff e (hasseDerivRing (Finsupp.single 0 j) f) := by
  classical
  have ha : MvPowerSeries.HasSubst
      (fun s : Fin (m + 1) => (X s.succ + if s = 0 then X 0 else 0 : MvPowerSeries (Fin (m + 2)) R)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      by_cases hs : s = 0 <;> simp [hs]
  rw [MvPowerSeries.coeff_subst ha]
  have hprod : ∀ d : Fin (m + 1) →₀ ℕ, (d.prod fun s n =>
      (X s.succ + if s = 0 then X 0 else 0 : MvPowerSeries (Fin (m + 2)) R) ^ n) =
      ((X 0 : MvPowerSeries (Fin (m + 2)) R) + tailEmb R (m + 1) (X 0)) ^ d 0 *
        tailEmb R (m + 1) (monomial (Finsupp.erase 0 d) 1) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Fin.prod_univ_succ,
      projection_monomial_eq_prod, map_prod, Fin.prod_univ_succ]
    simp only [map_pow, tailEmb, MvPowerSeries.rename_X, Finsupp.erase_same, pow_zero, map_one,
      one_mul, Fin.succ_ne_zero, if_false, add_zero, ite_true]
    congr 1
    · ring
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finsupp.erase_ne (Fin.succ_ne_zero i)]
  simp_rw [hprod]
  have hsh : ∀ d : Fin (m + 1) →₀ ℕ, coeff (Finsupp.cons j e)
      (((X 0 : MvPowerSeries (Fin (m + 2)) R) + tailEmb R (m + 1) (X 0)) ^ d 0 *
        tailEmb R (m + 1) (monomial (Finsupp.erase 0 d) 1)) =
      if j ≤ d 0 ∧ e = Finsupp.erase 0 d + Finsupp.single 0 (d 0 - j) then ((d 0).choose j : R)
      else 0 := fun d => taylor_coeff_shift_monomial (d 0) j e (Finsupp.erase 0 d) (by simp)
  simp_rw [hsh]
  set d₀ : Fin (m + 1) →₀ ℕ := e + Finsupp.single 0 j with hd₀
  rw [finsum_eq_single _ d₀]
  · have hc : j ≤ d₀ 0 ∧ e = Finsupp.erase 0 d₀ + Finsupp.single 0 (d₀ 0 - j) := by
      refine ⟨by simp [hd₀], ?_⟩
      ext s
      by_cases hs : s = 0
      · subst hs
        simp [hd₀]
      · simp [hd₀, Finsupp.erase_ne hs, Finsupp.single_apply, Ne.symm hs]
    rw [if_pos hc, smul_eq_mul]
    show _ = (∏ s, (((e s + Finsupp.single 0 j s).choose (Finsupp.single 0 j s) : ℕ) : R)) *
      coeff d₀ f
    rw [Fin.prod_univ_succ]
    simp only [hd₀, Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply]
    have : ∀ i : Fin m, (Finsupp.single (0 : Fin (m + 1)) j) i.succ = 0 := fun i => by
      simp [Finsupp.single_apply, (Fin.succ_ne_zero i).symm]
    simp only [this, add_zero, Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one,
      mul_one]
    ring
  · intro d hd
    rw [smul_eq_mul]
    by_cases hc : j ≤ d 0 ∧ e = Finsupp.erase 0 d + Finsupp.single 0 (d 0 - j)
    · exfalso
      apply hd
      have h0 : e 0 = d 0 - j := by
        have := congrArg (fun x : Fin (m + 1) →₀ ℕ => x 0) hc.2
        simpa using this
      ext s
      rw [hd₀, Finsupp.coe_add, Pi.add_apply]
      by_cases hs : s = 0
      · subst hs
        rw [Finsupp.single_eq_same, h0]
        omega
      · have := congrArg (fun x : Fin (m + 1) →₀ ℕ => x s) hc.2
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.erase_ne hs, Finsupp.single_apply,
          Ne.symm hs, if_false, add_zero] at this
        rw [Finsupp.single_apply, if_neg (Ne.symm hs), add_zero, this]
    · rw [if_neg hc, mul_zero]

theorem exists_lift_cu (hw : ∀ i, 0 < S.centre.w i) :
    ∃ (ct : P.tail.Lam) (E : S.Lam →+* P.tail.Lam), P.tail.red ct = P.cu ∧
      ENNReal.ofReal P.be1 ≤ S.nuK (X 0 - tailEmb (PowerSeries S.k) (n + 1) ct) ∧
      (∀ f, P.tail.red (E f) = evalFirst P.cu (S.red f)) ∧
      ∀ (f : S.Lam) (N : ℕ), ∃ r, tailEmb (PowerSeries S.k) (n + 1) (E f) =
        ∑ j ∈ Finset.range N, (tailEmb (PowerSeries S.k) (n + 1) ct - X 0) ^ j *
          hasseDerivRing (Finsupp.single 0 j) f +
        (tailEmb (PowerSeries S.k) (n + 1) ct - X 0) ^ N * r := by
  classical
  obtain ⟨ct, hctred, hctnu⟩ := P.exists_lift_cu_root hw
  have hct0 : PowerSeries.constantCoeff (constantCoeff ct) = 0 := by
    have := congrArg constantCoeff hctred
    rw [P.constantCoeff_cu] at this
    simpa [Setting.red, MvPowerSeries.constantCoeff_map] using this
  set I : Ideal (PowerSeries S.k) := Ideal.span {PowerSeries.X} with hI
  have hctI : constantCoeff ct ∈ I := by
    rw [hI, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    exact hct0
  obtain ⟨E, hEC, hEX⟩ := AdicSubst.exists_ringHom (A := PowerSeries S.k) I
    (Fin.cons ct X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) (PowerSeries S.k))
    (fun i => ⟨1, by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hctI
      · simp⟩)
  refine ⟨ct, E, hctred, hctnu, ?_, ?_⟩
  ·
    have hb : MvPowerSeries.HasSubst
        (Fin.cons P.cu X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) S.k) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
        refine Fin.cases ?_ (fun i => ?_) s
        · simpa using P.constantCoeff_cu
        · simp
    have key := AdicSubst.ringHom_eq_of_isNilpotent (P.tail.red.comp E)
      ((MvPowerSeries.substAlgHom (R := S.k) hb).toRingHom.comp S.red)
      (fun r => by
        show P.tail.red (E (C r)) = MvPowerSeries.substAlgHom hb (S.red (C r))
        rw [hEC, show algebraMap (PowerSeries S.k) (PowerSeries S.k) r = r from rfl]
        show MvPowerSeries.map _ (C r) = MvPowerSeries.substAlgHom hb (MvPowerSeries.map _ (C r))
        rw [MvPowerSeries.map_C, MvPowerSeries.map_C]
        exact ((MvPowerSeries.substAlgHom hb).commutes _).symm)
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [RingHom.comp_apply, hEX, Fin.cons_zero, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, hctred]
          rw [show S.red (X 0) = X 0 from MvPowerSeries.map_X _ 0, MvPowerSeries.substAlgHom_X]
          rfl
        · simp only [RingHom.comp_apply, hEX, Fin.cons_succ, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          rw [show S.red (X i.succ) = X i.succ from MvPowerSeries.map_X _ _,
            MvPowerSeries.substAlgHom_X]
          simp [Setting.red, MvPowerSeries.map_X])
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [RingHom.comp_apply, hEX, Fin.cons_zero, hctred, P.constantCoeff_cu]
          exact IsNilpotent.zero
        · simp [hEX, Setting.red, MvPowerSeries.map_X])
    intro f
    have := RingHom.congr_fun key f
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.substAlgHom_apply] at this
    exact this
  ·
    intro f N
    set θ : Fin (n + 2) → MvPowerSeries (Fin (n + 3)) (PowerSeries S.k) :=
      fun s => X s.succ + if s = 0 then X 0 else 0 with hθ
    have hθs : MvPowerSeries.HasSubst θ :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
        by_cases hs : s = 0 <;> simp [hθ, hs]
    set Θ := MvPowerSeries.substAlgHom (R := PowerSeries S.k) hθs with hΘ
    obtain ⟨ρ, hρC, hρX⟩ := AdicSubst.exists_ringHom (A := PowerSeries S.k) I
      (Fin.cons (tailEmb (PowerSeries S.k) (n + 1) ct - X 0) X :
        Fin (n + 3) → MvPowerSeries (Fin (n + 2)) (PowerSeries S.k))
      (fun i => ⟨1, by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [tailEmb, MvPowerSeries.constantCoeff_rename] using hctI
        · simp⟩)
    have hρι : ∀ h : S.Lam, ρ (tailEmb (PowerSeries S.k) (n + 2) h) = h := by
      intro h
      have key := AdicSubst.ringHom_eq_of_isNilpotent
        (ρ.comp (tailEmb (PowerSeries S.k) (n + 2)).toRingHom) (RingHom.id _)
        (fun r => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
            MvPowerSeries.rename_C, hρC, RingHom.id_apply]
          rfl)
        (fun s => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
            MvPowerSeries.rename_X, hρX, Fin.cons_succ, RingHom.id_apply])
        (fun s => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
            MvPowerSeries.rename_X, hρX, Fin.cons_succ, constantCoeff_X]
          exact IsNilpotent.zero)
      exact RingHom.congr_fun key h
    have hρΘ : ∀ g : S.Lam, ρ (Θ g) = tailEmb (PowerSeries S.k) (n + 1) (E g) := by
      intro g
      have key := AdicSubst.ringHom_eq_of_isHausdorff I (ρ.comp Θ.toRingHom)
        ((tailEmb (PowerSeries S.k) (n + 1)).toRingHom.comp E)
        (fun r => by
          show ρ (Θ (C r)) = tailEmb (PowerSeries S.k) (n + 1) (E (C r))
          rw [hEC, hΘ, show (C r : S.Lam) = algebraMap (PowerSeries S.k) S.Lam r from rfl,
            AlgHom.commutes, show algebraMap (PowerSeries S.k)
              (MvPowerSeries (Fin (n + 3)) (PowerSeries S.k)) r = C r from rfl, hρC, tailEmb,
            MvPowerSeries.rename_C])
        (fun s => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΘ,
            MvPowerSeries.substAlgHom_X, hθ, hEX]
          refine Fin.cases ?_ (fun i => ?_) s
          · simp only [if_true, map_add, hρX, Fin.cons_succ, Fin.cons_zero]
            ring
          · simp only [Fin.succ_ne_zero, if_false, add_zero, hρX, Fin.cons_succ, tailEmb,
              MvPowerSeries.rename_X])
        (fun s => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΘ,
            MvPowerSeries.substAlgHom_X, hθ]
          refine ⟨1, ?_⟩
          refine Fin.cases ?_ (fun i => ?_) s
          · simp only [if_true, map_add, hρX, Fin.cons_succ, Fin.cons_zero, pow_one]
            simpa [tailEmb, MvPowerSeries.constantCoeff_rename] using hctI
          · simp [Fin.succ_ne_zero, hρX])
      exact RingHom.congr_fun key g
    let GN : MvPowerSeries (Fin (n + 3)) (PowerSeries S.k) :=
      fun d => coeff (d + Finsupp.single 0 N) (Θ f)
    have hdec : Θ f = ∑ j ∈ Finset.range N, (X 0) ^ j *
        tailEmb (PowerSeries S.k) (n + 2) (hasseDerivRing (Finsupp.single 0 j) f) +
        (X 0) ^ N * GN := by
      refine MvPowerSeries.ext fun d => ?_
      rw [← Finsupp.cons_tail d]
      rw [map_add, map_sum]
      simp_rw [taylor_coeff_X_pow_mul_tailEmb]
      rw [Finset.sum_ite_eq, hΘ, MvPowerSeries.substAlgHom_apply, taylor_coeff_shift, X_pow_eq,
        coeff_monomial_mul]
      by_cases hl : d 0 < N
      · rw [if_pos (Finset.mem_range.2 (by simpa using hl)),
          if_neg (fun h => by have := Finsupp.single_le_iff.1 h; simp at this; omega), add_zero]
      · rw [if_neg (fun h => hl (by simpa using Finset.mem_range.1 h)),
          if_pos (Finsupp.single_le_iff.2 (by simp; omega)), zero_add, one_mul, taylor_cons_sub]
        show _ = coeff (Finsupp.cons (Finsupp.cons (d 0) (Finsupp.tail d) 0 - N) (Finsupp.tail d) +
          Finsupp.single 0 N) (Θ f)
        have : Finsupp.cons (Finsupp.cons (d 0) (Finsupp.tail d) 0 - N) (Finsupp.tail d) +
            Finsupp.single 0 N = Finsupp.cons (d 0) (Finsupp.tail d) := by
          ext s
          refine Fin.cases ?_ (fun i => ?_) s
          · simp
            omega
          · simp [Finsupp.tail_apply]
        rw [this, hΘ, MvPowerSeries.substAlgHom_apply, taylor_coeff_shift]
    refine ⟨ρ GN, ?_⟩
    rw [← hρΘ, hdec]
    simp only [map_add, map_sum, map_mul, map_pow, hρι, hρX, Fin.cons_zero]

theorem ubar_tail_evalFirst_ge (hw : ∀ i, 0 < S.centre.w i) {a : ℝ} (ha : 0 ≤ a) {Q : S.Ser}
    (hQ : ENNReal.ofReal a ≤ S.ubar Q) :
    ENNReal.ofReal (a * P.be1 / S.maxWeight) ≤ P.tail.ubar (evalFirst P.cu Q) := by
  classical
  have hR : 0 < S.maxWeight := P.w_zero ▸ hw 0
  set t := a * P.be1 / S.maxWeight with ht
  have hbe1 := P.be1_nonneg
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨ct, E, hctred, hctnu, hEred, hEtay⟩ := P.exists_lift_cu hw
  obtain ⟨Q', hQ'red, hQ'nu⟩ : ∃ Q' : S.Lam, S.red Q' = Q ∧ ENNReal.ofReal a ≤ S.nuK Q' := by
    by_cases hQ0 : Q = 0
    · refine ⟨0, by rw [hQ0, map_zero], ?_⟩
      simp [Setting.nuK]
    · obtain ⟨Q', h1, h2⟩ := S.exists_lift_nuK_eq_ubar hw hQ0
      exact ⟨Q', h1, h2 ▸ hQ⟩

  have memL : ∀ {x : S.Lam} {s : ℝ}, ENNReal.ofReal s ≤ S.nuK x → x ∈ S.idealL s :=
    fun h => projection_mem_ideal_of_le_value S.centre h
  have mulL : ∀ {x y : S.Lam} {s s' : ℝ}, x ∈ S.idealL s → y ∈ S.idealL s' →
      x * y ∈ S.idealL (s + s') := by
    intro x y s s' hx hy
    show S.io (x * y) ∈ S.centre.ideal (s + s')
    rw [map_mul]
    exact S.centre.ideal_mul_le _ _ (Ideal.mul_mem_mul hx hy)
  have powL : ∀ {x : S.Lam} {s : ℝ}, x ∈ S.idealL s → ∀ j : ℕ, x ^ j ∈ S.idealL (j * s) := by
    intro x s hx j
    show S.io (x ^ j) ∈ S.centre.ideal (j * s)
    rw [map_pow]
    exact projection_pow_mem_ideal S.centre hx j
  have hX : S.IsCoordinates X := by
    show IsParameters (fun i => S.red (X i))
    simp only [Setting.red, MvPowerSeries.map_X]
    exact isParameters_X
  set u : S.Lam := tailEmb (PowerSeries S.k) (n + 1) ct - X 0 with hu
  have hu1 : u ∈ S.idealL P.be1 := by
    have h := memL hctnu
    have : u = -(X 0 - tailEmb (PowerSeries S.k) (n + 1) ct) := by rw [hu]; ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 h
  have hum : u ∈ IsLocalRing.maximalIdeal S.Lam := by
    have hc0 : PowerSeries.constantCoeff (constantCoeff ct) = 0 := by
      have := congrArg constantCoeff hctred
      rw [P.constantCoeff_cu] at this
      simpa [Setting.red, MvPowerSeries.constantCoeff_map] using this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff]
    simp [hu, tailEmb, MvPowerSeries.constantCoeff_rename, hc0]
  have hmemL : tailEmb (PowerSeries S.k) (n + 1) (E Q') ∈ S.idealL t := by
    rw [← krull_iInf_sup_pow (S.idealL t)]
    refine (Submodule.mem_iInf _).2 fun N => ?_
    obtain ⟨r, hr⟩ := hEtay Q' N
    rw [hr]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.sum_mem _ fun j _ => ?_))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hum N)))
    set s := max (a - j * S.maxWeight) 0 with hs
    have hd : hasseDerivRing (Finsupp.single 0 j) Q' ∈ S.idealL s := by
      rcases le_or_gt (a - j * S.maxWeight) 0 with h0 | h0
      · rw [hs, max_eq_right h0]
        show S.io _ ∈ S.centre.ideal 0
        rw [S.centre.ideal_of_nonpos le_rfl]
        trivial
      · rw [hs, max_eq_left h0.le]
        refine memL ?_
        have h1 := S.nuK_le_nuK_hasseDeriv hX AlgEquiv.refl (fun i => rfl)
          (Finsupp.single 0 j) Q'
        simp only [AlgEquiv.refl_symm, AlgEquiv.coe_refl, id, Finsupp.degree_single] at h1
        have h2 := hQ'nu.trans h1
        rw [ENNReal.ofReal_sub _ (by positivity), mul_comm]
        exact tsub_le_iff_right.2 h2
    have hprod := mulL (powL hu1 j) hd
    refine S.centre.ideal_antitone ?_ hprod
    rcases le_or_gt (a - j * S.maxWeight) 0 with h0 | h0
    · rw [hs, max_eq_right h0, add_zero, ht, div_le_iff₀ hR]
      nlinarith
    · rw [hs, max_eq_left h0.le, ht, div_le_iff₀ hR]
      nlinarith [P.be1_le]
  obtain ⟨C', hC'Y, hC'w, hE⟩ := P.centre_equiv
  have hEQ : E Q' ∈ P.tail.idealL t := by
    have h1 : S.io (tailEmb (PowerSeries S.k) (n + 1) (E Q')) ∈ C'.ideal t := by
      rw [← hE t]
      exact hmemL
    rw [P.io_tailEmb] at h1
    refine mem_ideal_of_tailEmb_mem P.tail.centre C'
      (c := P.ctilde - C (S.xi 0)) (by simp [P.constantCoeff_ctilde]) ?_ (fun i => by rw [hC'w])
      t h1
    rw [hC'Y]
    congr 1
    simp only [tailEmb, map_sub, MvPowerSeries.rename_C]
    ring
  have hF : P.tail.red (E Q') ∈ P.tail.Fbar t := Ideal.mem_map_of_mem _ hEQ
  rw [hEred, hQ'red] at hF
  have := le_iSup₂ (f := fun (s : ℝ≥0) (_ : evalFirst P.cu Q ∈ P.tail.Fbar s) => (s : ℝ≥0∞))
    ⟨t, ht0⟩ hF
  rwa [ENNReal.ofReal_eq_coe_nnreal ht0]

private theorem projection_ubar_le_value {m : ℕ} {T : Setting.{u} p m} {V : Centre (Fin m) T.k}
    (hV : T.Dominates V) (h : T.Ser) : T.ubar h ≤ V.value h :=
  iSup₂_le fun a ha => V.le_value (hV a a.2 ha)

theorem dominates_centreV_eta (hw : ∀ i, 0 < S.centre.w i) :
    S.Dominates (P.centreV P.eta.toNNReal P.cu P.constantCoeff_cu) := by
  intro a ha Q hQ
  have hR : 0 < S.maxWeight := P.w_zero ▸ hw 0
  have heta0 : 0 ≤ P.eta := by unfold eta; linarith [P.be1_le]
  have heta : ((P.eta.toNNReal : ℝ≥0) : ℝ) = P.eta := Real.coe_toNNReal _ heta0
  refine mem_ideal_of_evalFirst P.constantCoeff_cu _ (P.vZ P.eta.toNNReal) rfl (fun i => rfl) a Q
    (fun j => ?_)
  show _ ∈ (P.vZ P.eta.toNNReal).ideal (a - j * S.maxWeight)
  set a' := a - j * S.maxWeight with ha'
  rcases le_or_gt a' 0 with h0 | h0
  · rw [Centre.ideal_of_nonpos _ h0]
    trivial
  set Dq := hasseDeriv (Finsupp.single (0 : Fin (n + 2)) j) Q with hDq
  have hQu : ENNReal.ofReal a ≤ S.ubar Q := by
    have := le_iSup₂ (f := fun (t : ℝ≥0) (_ : Q ∈ S.Fbar t) => (t : ℝ≥0∞)) ⟨a, ha⟩ hQ
    rwa [ENNReal.ofReal_eq_coe_nnreal ha]
  have hDu : ENNReal.ofReal a' ≤ S.ubar Dq := by
    have h1 := S.ubar_le_ubar_hasseDeriv (T := X) isParameters_X AlgEquiv.refl (fun i => rfl)
      (Finsupp.single 0 j) Q
    simp only [AlgEquiv.refl_symm, AlgEquiv.coe_refl, id, Finsupp.degree_single] at h1
    have h2 : ENNReal.ofReal a ≤ S.ubar Dq + ENNReal.ofReal (S.maxWeight * j) := hQu.trans h1
    rw [ha', ENNReal.ofReal_sub _ (by positivity), mul_comm]
    exact tsub_le_iff_right.2 h2
  have hord : ENNReal.ofReal (a' / S.maxWeight) ≤ ((seriesOrder Dq : ℕ∞) : ℝ≥0∞) := by
    by_cases hD0 : Dq = 0
    · simp [hD0, seriesOrder]
    · have h3 := S.ubar_le_maxWeight_mul_order hD0
      have h4 : a' ≤ S.maxWeight * (seriesOrder Dq).toNat :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hDu.trans h3)
      have hne : seriesOrder Dq ≠ ⊤ := by simpa [seriesOrder] using hD0
      have h5 : a' / S.maxWeight ≤ (seriesOrder Dq).toNat := by
        rw [div_le_iff₀ hR]
        linarith
      calc ENNReal.ofReal (a' / S.maxWeight) ≤ ENNReal.ofReal ((seriesOrder Dq).toNat) :=
            ENNReal.ofReal_le_ofReal h5
        _ = ((seriesOrder Dq : ℕ∞) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_natCast]
            conv_rhs => rw [← ENat.coe_toNat hne]
            rfl
  set D := evalFirst P.cu Dq with hD
  have hordD : ENNReal.ofReal (a' / S.maxWeight) ≤ ((seriesOrder D : ℕ∞) : ℝ≥0∞) :=
    hord.trans (by exact_mod_cast seriesOrder_le_evalFirst P.constantCoeff_cu Dq)
  have hN1 := P.ubar_tail_evalFirst_ge hw h0.le hDu
  have hv0 : P.vZ 0 = ⟨P.Xp, P.b, P.Xp_isParameters, fun i => (P.b_pos i).le⟩ := by
    unfold vZ
    congr 1
    funext i
    simp
  have hvb : ENNReal.ofReal (a' * P.be1 / S.maxWeight) ≤ (P.vZ 0).value D := by
    rw [hv0]
    exact hN1.trans (projection_ubar_le_value P.dominates_tail D)
  have hge := P.vZ_value_ge P.eta.toNNReal D
  refine projection_mem_ideal_of_le_value _ (le_trans ?_ hge)
  have hsplit : a' = a' * P.be1 / S.maxWeight + P.eta * (a' / S.maxWeight) := by
    unfold eta
    field_simp
    ring
  have hb1 : 0 ≤ a' * P.be1 / S.maxWeight := by
    have := P.be1_nonneg
    positivity
  have hb2 : 0 ≤ a' / S.maxWeight := by positivity
  rw [hsplit, ENNReal.ofReal_add hb1 (mul_nonneg heta0 hb2), ENNReal.ofReal_mul heta0]
  refine add_le_add hvb ?_
  calc ENNReal.ofReal P.eta * ENNReal.ofReal (a' / S.maxWeight)
      = (P.eta.toNNReal : ℝ≥0∞) * ENNReal.ofReal (a' / S.maxWeight) := rfl
    _ ≤ _ := by gcongr

theorem centreV_equiv_of_le {Z : ℝ≥0} {c₀ c₁ : MvPowerSeries (Fin (n + 1)) S.k}
    (h₀ : constantCoeff c₀ = 0) (h₁ : constantCoeff c₁ = 0)
    (h : ENNReal.ofReal S.maxWeight ≤ (P.vZ Z).value (c₁ - c₀)) :
    (P.centreV Z c₁ h₁).Equiv (P.centreV Z c₀ h₀) := by
  refine Centre.equiv_of_mem_ideal (C := P.centreV Z c₀ h₀) (P.centreV Z c₁ h₁).isParameters ?_
  intro s
  refine Fin.cases ?_ (fun i => ?_) s
  · have h1 : S.embA (c₁ - c₀) ∈ (P.centreV Z c₀ h₀).ideal S.maxWeight :=
      P.projection_embA_mem_ideal Z c₀ h₀ (projection_mem_ideal_of_le_value _ h)
    have h2 := (P.centreV Z c₀ h₀).Y_mem_ideal 0
    have h3 := Ideal.sub_mem _ h2 h1
    convert h3 using 1
    simp [centreV, splitCentre, map_sub]
  · exact (P.centreV Z c₀ h₀).Y_mem_ideal i.succ

end ProjectedData

end LimitLemma

end LargeCharacteristic

end
