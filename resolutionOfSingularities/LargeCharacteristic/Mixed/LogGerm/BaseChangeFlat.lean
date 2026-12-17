import LargeCharacteristic.LocalInvariant.BaseChangeCore

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Criterion

private theorem logBaseChangeSteps_mem_smul_top {S : Type*} [CommRing S] {k : ℕ} (J : Ideal S)
    (v : Fin k → S) (hv : ∀ i, v i ∈ J) : v ∈ J • (⊤ : Submodule S (Fin k → S)) := by
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : (Pi.single i (v i) : Fin k → S) = v i • (Pi.single i 1 : Fin k → S) := by
    ext j
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  rw [h]
  exact Submodule.smul_mem_smul (hv i) trivial

private theorem logBaseChangeSteps_map_mem_span {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k L : ℕ} (g : Fin L → Fin k → R) {r : Fin k → R}
    (hr : r ∈ Submodule.span R (Set.range g)) :
    (fun i => φ (r i)) ∈ Submodule.span S (Set.range fun l i => φ (g l i)) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hr
  have h : (fun i => φ ((∑ l, d l • g l) i)) = ∑ l, φ (d l) • (fun i => φ (g l i)) := by
    ext i
    simp [Finset.sum_apply, map_sum, map_mul]
  rw [h]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem logBaseChangeSteps_flat_of_lift {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : R →+* S) (I : Ideal R) (hI : I.map φ ≤ Ideal.jacobson ⊥)
    (hlift : ∀ (m k : ℕ) (f : Fin k → R) (s : Fin k → S),
      ∑ i, φ (f i) * s i ∈ (I ^ m).map φ →
      ∃ (L : ℕ) (a : Fin k → Fin L → R) (y : Fin L → S), (∀ j, ∑ i, f i * a i j ∈ I ^ m) ∧
        ∀ i, s i - ∑ j, φ (a i j) * y j ∈ (I ^ m).map φ) :
    φ.Flat := by
  let _ : Algebra R S := φ.toAlgebra
  show Module.Flat R S
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro k f s hs
  have hs' : ∑ i, φ (f i) * s i = 0 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    rfl

  let Syz : Submodule R (Fin k → R) := LinearMap.ker (Fintype.linearCombination R f)
  have hSyz : ∀ r : Fin k → R, r ∈ Syz ↔ ∑ i, f i * r i = 0 := by
    intro r
    simp only [Syz, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul]
    simp_rw [mul_comm (r _)]
  obtain ⟨L, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian Syz)
  let NS : Submodule S (Fin k → S) := Submodule.span S (Set.range fun l i => φ (g l i))
  let J : Ideal S := I.map φ

  have step1 : ∀ n : ℕ, s ∈ NS ⊔ J ^ n • (⊤ : Submodule S (Fin k → S)) := by
    intro n
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Submodule.span R (Set.range f))
    obtain ⟨L', a, y, ha, hsa⟩ := hlift (n + c) k f s (by rw [hs']; exact Ideal.zero_mem _)
    have hAR : ∀ j, ∑ i, f i * a i j ∈ I ^ n • Submodule.span R (Set.range f) := by
      intro j
      have h1 : ∑ i, f i * a i j ∈ I ^ (n + c) • (⊤ : Submodule R R) ⊓
          Submodule.span R (Set.range f) := by
        refine ⟨?_, ?_⟩
        · rw [smul_eq_mul, Ideal.mul_top]; exact ha j
        · exact Submodule.sum_mem _ fun i _ =>
            Ideal.mul_mem_right _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hc (n + c) (by omega), Nat.add_sub_cancel] at h1
      exact Submodule.smul_mono le_rfl inf_le_right h1
    choose t ht htsum using fun j => (Submodule.mem_ideal_smul_span_iff_exists_sum (I ^ n) f _).mp
      (hAR j)
    let b : Fin L' → Fin k → R := fun j i => a i j - t j i
    have hb : ∀ j, b j ∈ Submodule.span R (Set.range g) := by
      intro j
      rw [hg, hSyz]
      have := htsum j
      rw [Finsupp.sum_fintype _ _ (fun i => zero_smul R (f i))] at this
      simp only [b, mul_sub, Finset.sum_sub_distrib, ← this, smul_eq_mul]
      simp_rw [mul_comm (f _) (t _ _)]
      exact sub_self _
    let w : Fin k → S := ∑ j, y j • fun i => φ (b j i)
    have hw : w ∈ NS := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (logBaseChangeSteps_map_mem_span φ g (hb j))
    have hJn : (I ^ n).map φ = J ^ n := Ideal.map_pow _ _ _
    have hv : ∀ i, (s - w) i ∈ J ^ n := by
      intro i
      have hvi : (s - w) i = (s i - ∑ j, φ (a i j) * y j) + ∑ j, φ (t j i) * y j := by
        simp only [w, b, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub]
        simp_rw [mul_comm (y _), sub_mul]
        rw [Finset.sum_sub_distrib]
        ring
      rw [hvi, ← hJn]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega)) (hsa i)
      · exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ht j i))
    have : s = w + (s - w) := by abel
    rw [this]
    exact Submodule.add_mem_sup hw (logBaseChangeSteps_mem_smul_top _ _ hv)

  have step2 : s ∈ NS := by
    have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := (Fin k → S) ⧸ NS) J (by simpa only [J, Ideal.jacobson_bot] using hI)
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot S, ← hK, Submodule.mem_iInf]
    intro n
    obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp (step1 n)
    have h1 : Submodule.Quotient.mk (p := NS) (w + v) = NS.mkQ v := by
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero NS).mpr hw, zero_add]; rfl
    rw [h1]
    have h2 : NS.mkQ v ∈ (J ^ n • (⊤ : Submodule S (Fin k → S))).map NS.mkQ :=
      Submodule.mem_map_of_mem hv
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono le_rfl le_top h2

  obtain ⟨cS, hcS⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp step2
  refine ⟨L, fun i l => g l i, cS, fun i => ?_, fun l => ?_⟩
  · rw [← hcS]
    simp only [Finset.sum_apply, Algebra.smul_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]; rfl
  · have := (hSyz (g l)).mp (by rw [← hg]; exact Submodule.subset_span ⟨l, rfl⟩)
    exact this

end Criterion

section FlatMap

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂]

theorem logBaseChangeSteps_flat [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) : θ.Flat := by
  have hθι : ∀ r, θ (ι₁ r) = ι₂ (ρ r) := fun r => congrArg (fun h : O₁ →+* D₂ => h r) hθ
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hpow : ∀ m : ℕ, ((maximalIdeal D₁) ^ m).map θ =
      ((maximalIdeal O₁) ^ m).map (ι₂.comp ρ) := by
    intro m
    rw [← hm₁, ← Ideal.map_pow, Ideal.map_map, hθ]
  have hι₁pow : ∀ m : ℕ, ∀ r ∈ (maximalIdeal O₁) ^ m, ι₁ r ∈ (maximalIdeal D₁) ^ m := by
    intro m r hr
    rw [← hι₁.comap_pow m] at hr
    exact hr
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  refine logBaseChangeSteps_flat_of_lift θ (maximalIdeal D₁) ?_ ?_
  · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have h1 := hpow 1
    rw [pow_one, pow_one] at h1
    rw [h1, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.comp_apply, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal r).mp hr (isUnit_of_map_unit ρ r (isUnit_of_map_unit ι₂ _ hu))
  · intro m k f s hfs
    rw [hpow] at hfs
    have hsurj : ∀ i, ∃ r : O₁, ι₁ r - f i ∈ (maximalIdeal D₁) ^ m := by
      intro i
      obtain ⟨r, hr⟩ := hι₁.surjective_mod_pow m (Ideal.Quotient.mk _ (f i))
      exact ⟨r, Ideal.Quotient.eq.mp hr⟩
    choose f' hf' using hsurj
    let ψ := ι₂.comp ρ
    have hmem : ∑ i, ψ (f' i) * s i ∈ ((maximalIdeal O₁) ^ m).map ψ := by
      have h2 : ∑ i, ψ (f' i) * s i = ∑ i, θ (f i) * s i + ∑ i, θ (ι₁ (f' i) - f i) * s i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub, hθι]
        simp only [ψ, RingHom.comp_apply]
        ring
      rw [h2]
      refine Ideal.add_mem _ hfs (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_)
      rw [← hpow]
      exact Ideal.mem_map_of_mem θ (hf' i)
    have hmem' : ∑ i, ψ (f' i) * s i ∈ Ideal.span (ψ '' (((maximalIdeal O₁) ^ m : Ideal O₁) : Set O₁)) :=
      hmem
    obtain ⟨n, t, gq, hgq⟩ := Submodule.mem_span_set'.mp hmem'
    choose q hq hqψ using fun l => (gq l).2
    let F : Fin (k + n) → O₁ := Fin.append f' fun l => -q l
    let Xv : Fin (k + n) → D₂ := Fin.append s t
    let _ : Algebra O₁ D₂ := ψ.toAlgebra
    have hfl : Module.Flat O₁ D₂ := hflat
    have hsm : ∀ (r : O₁) (z : D₂), r • z = ψ r * z := fun r z => by
      rw [Algebra.smul_def]; rfl
    have hrel : ∑ i, F i • Xv i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [F, Xv, Fin.append_left, Fin.append_right, hsm, map_neg, neg_mul,
        Finset.sum_neg_distrib, hqψ]
      rw [← hgq]
      simp only [smul_eq_mul, mul_comm (t _)]
      exact add_neg_cancel _
    obtain ⟨L, A, z, hX, hA⟩ := Module.Flat.iff_forall_isTrivialRelation.mp hfl hrel
    refine ⟨L, fun i j => ι₁ (A (Fin.castAdd n i) j), z, fun j => ?_, fun i => ?_⟩
    · have hAj := hA j
      rw [Fin.sum_univ_add] at hAj
      simp only [F, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib] at hAj
      have hO : ∑ i, f' i * A (Fin.castAdd n i) j ∈ (maximalIdeal O₁) ^ m := by
        rw [add_neg_eq_zero.mp hAj]
        exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hq l)
      have h3 : ∑ i, f i * ι₁ (A (Fin.castAdd n i) j) =
          ι₁ (∑ i, f' i * A (Fin.castAdd n i) j) -
            ∑ i, (ι₁ (f' i) - f i) * ι₁ (A (Fin.castAdd n i) j) := by
        simp only [map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, sub_sub_cancel]
      rw [h3]
      exact Ideal.sub_mem _ (hι₁pow m _ hO)
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hf' i))
    · have hXi := hX (Fin.castAdd n i)
      simp only [Xv, Fin.append_left, hsm] at hXi
      have h4 : s i - ∑ j, θ (ι₁ (A (Fin.castAdd n i) j)) * z j = 0 := by
        rw [hXi, sub_eq_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hθι]
        rfl
      rw [h4]
      exact Ideal.zero_mem _

end FlatMap

private theorem logFlatCrit_lift_of_flat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (I : Ideal R) (h : ∀ m : ℕ, (Ideal.quotientMap ((I ^ m).map φ) φ Ideal.le_comap_map).Flat)
    (m k : ℕ) (f : Fin k → R) (s : Fin k → S) (hfs : ∑ i, φ (f i) * s i ∈ (I ^ m).map φ) :
    ∃ (L : ℕ) (a : Fin k → Fin L → R) (y : Fin L → S), (∀ j, ∑ i, f i * a i j ∈ I ^ m) ∧
      ∀ i, s i - ∑ j, φ (a i j) * y j ∈ (I ^ m).map φ := by
  let ψ := Ideal.quotientMap ((I ^ m).map φ) φ Ideal.le_comap_map
  let _ : Algebra (R ⧸ I ^ m) (S ⧸ (I ^ m).map φ) := ψ.toAlgebra
  have hfl : Module.Flat (R ⧸ I ^ m) (S ⧸ (I ^ m).map φ) := h m
  have hψ : ∀ (r : R) (z : S ⧸ (I ^ m).map φ), (Ideal.Quotient.mk (I ^ m) r) • z =
      Ideal.Quotient.mk ((I ^ m).map φ) (φ r) * z := by
    intro r z
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rfl
  have hrel : ∑ i, (Ideal.Quotient.mk (I ^ m) (f i)) • (Ideal.Quotient.mk ((I ^ m).map φ) (s i))
      = 0 := by
    simp_rw [hψ, ← map_mul, ← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfs
  obtain ⟨L, ab, yb, hx, hrel0⟩ := Module.Flat.iff_forall_isTrivialRelation.mp hfl hrel
  choose a ha using fun i j => Ideal.Quotient.mk_surjective (I := I ^ m) (ab i j)
  choose y hy using fun j => Ideal.Quotient.mk_surjective (I := (I ^ m).map φ) (yb j)
  refine ⟨L, a, y, fun j => ?_, fun i => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp_rw [map_mul, ha]
    exact hrel0 j
  · have h1 : Ideal.Quotient.mk ((I ^ m).map φ) (s i) =
        ∑ j, Ideal.Quotient.mk ((I ^ m).map φ) (φ (a i j) * y j) := by
      rw [show Ideal.Quotient.mk ((I ^ m).map φ) (s i) = _ from hx i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ha i j, hψ, map_mul, hy j]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, h1, sub_self]

private theorem logFlat_of_quotients_aux {D₁ D₂ : Type*} [CommRing D₁] [CommRing D₂] [IsLocalRing D₁]
    [IsLocalRing D₂] [IsNoetherianRing D₁] [IsNoetherianRing D₂] (φ : D₁ →+* D₂)
    [IsLocalHom φ]
    (h : ∀ j : ℕ, (Ideal.quotientMap ((IsLocalRing.maximalIdeal D₁ ^ j).map φ) φ
      Ideal.le_comap_map).Flat) :
    φ.Flat := by
  refine logBaseChangeSteps_flat_of_lift φ (IsLocalRing.maximalIdeal D₁) ?_
    (logFlatCrit_lift_of_flat φ _ h)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => (IsLocalRing.mem_maximalIdeal x).mp hx (isUnit_of_map_unit φ x hu)

section Series

open MvPowerSeries

private theorem logSeriesFlat_le_order {B σ : Type*} [CommRing B] {m : ℕ} {g : MvPowerSeries σ B}
    (hg : g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ B)) ^ m) : (m : ℕ∞) ≤ g.order := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      have h1 : (1 : ℕ∞) ≤ b.order := by
        have hb0 : b ∈ RingHom.ker (constantCoeff (σ := σ) (R := B)) := by
          refine (Ideal.span_le.mpr ?_) hb
          rintro _ ⟨i, rfl⟩
          exact constantCoeff_X i
        refine nat_le_order fun d hd => ?_
        have : d = 0 := by
          rw [← Finsupp.degree_eq_zero_iff]; omega
        subst this
        rw [RingHom.mem_ker] at hb0
        rw [coeff_zero_eq_constantCoeff_apply]
        exact hb0
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ a.order + b.order := add_le_add (ih ha) h1
        _ ≤ (a * b).order := le_order_mul
    · intro x y hx hy
      exact le_trans (le_min hx hy) min_order_le_add

private theorem logSeriesFlat_coeff_eq_zero {B σ : Type*} [CommRing B] {m : ℕ} {g : MvPowerSeries σ B}
    (hg : g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ B)) ^ m) {d : σ →₀ ℕ}
    (hd : d.degree < m) : coeff d g = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) (logSeriesFlat_le_order hg))

open scoped Classical in

private def logSeriesFlatSel {σ : Type*} (d : σ →₀ ℕ) : Option σ :=
  if h : ∃ i, d i ≠ 0 then some h.choose else none

private theorem logSeriesFlatSel_spec {σ : Type*} {d : σ →₀ ℕ} {i : σ} (h : logSeriesFlatSel d = some i) :
    d i ≠ 0 := by
  unfold logSeriesFlatSel at h
  split_ifs at h with h'
  · cases h; exact h'.choose_spec

private theorem logSeriesFlat_mem_pow {B σ : Type*} [CommRing B] [Fintype σ] {m : ℕ}
    {g : MvPowerSeries σ B} (hg : ∀ d : σ →₀ ℕ, d.degree < m → coeff d g = 0) :
    g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ B)) ^ m := by
  classical
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    let gi : σ → MvPowerSeries σ B := fun i c =>
      if logSeriesFlatSel (c + Finsupp.single i 1) = some i then
        coeff (c + Finsupp.single i 1) g else 0
    have hgi : ∀ i, gi i ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ B)) ^ m := by
      intro i
      refine ih fun c hc => ?_
      show (if logSeriesFlatSel (c + Finsupp.single i 1) = some i then
        coeff (c + Finsupp.single i 1) g else 0) = 0
      split_ifs
      · refine hg _ ?_
        rw [map_add, Finsupp.degree_single]; omega
      · rfl
    have hsum : g = ∑ i, X i * gi i := by
      ext d
      rw [map_sum]
      have hterm : ∀ i, coeff d (X i * gi i) =
          if logSeriesFlatSel d = some i then coeff d g else 0 := by
        intro i
        rw [X, coeff_monomial_mul, one_mul]
        split_ifs with h1 h2 h2
        · show (if logSeriesFlatSel (d - Finsupp.single i 1 + Finsupp.single i 1) = some i then
            coeff (d - Finsupp.single i 1 + Finsupp.single i 1) g else 0) = _
          rw [tsub_add_cancel_of_le h1, if_pos h2]
        · show (if logSeriesFlatSel (d - Finsupp.single i 1 + Finsupp.single i 1) = some i then
            coeff (d - Finsupp.single i 1 + Finsupp.single i 1) g else 0) = _
          rw [tsub_add_cancel_of_le h1, if_neg h2]
        · exfalso
          apply h1
          rw [Finsupp.single_le_iff]
          exact Nat.one_le_iff_ne_zero.mpr (logSeriesFlatSel_spec h2)
        · rfl
      simp_rw [hterm]
      by_cases hd : ∃ i, d i ≠ 0
      · have hs : logSeriesFlatSel d = some hd.choose := by
          unfold logSeriesFlatSel; rw [dif_pos hd]
        rw [hs]
        simp
      · have hd0 : d = 0 := by
          ext i; by_contra h; exact hd ⟨i, h⟩
        have hs : logSeriesFlatSel d = none := by
          unfold logSeriesFlatSel; rw [dif_neg hd]
        rw [hs]
        simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
        exact hg d (by rw [hd0, map_zero]; omega)
    rw [hsum, pow_succ']
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (hgi i)

end Series

section SeriesMain

open MvPowerSeries

private theorem logMvPowerSeries_map_flat_aux {κ A : Type*} [Field κ] [CommRing A] [IsNoetherianRing A]
    {σ : Type*} [Fintype σ] (φ : κ →+* A) : (MvPowerSeries.map (σ := σ) φ).Flat := by
  classical
  let Φ := MvPowerSeries.map (σ := σ) φ
  let I : Ideal (MvPowerSeries σ κ) := Ideal.span (Set.range X)
  let XA : Ideal (MvPowerSeries σ A) := Ideal.span (Set.range X)
  have hIA : I.map Φ = XA := by
    simp only [I, XA, Ideal.map_span, ← Set.range_comp]
    congr 2
    ext i
    simp [Φ, map_X]
  have hIm : ∀ m, (I ^ m).map Φ = XA ^ m := fun m => by rw [Ideal.map_pow, hIA]
  refine logBaseChangeSteps_flat_of_lift Φ I ?_ ?_
  · rw [hIA]
    intro g hg
    rw [Ideal.mem_jacobson_bot]
    intro z
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have h0 : constantCoeff g = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact logSeriesFlat_coeff_eq_zero (m := 1) (by rwa [pow_one]) (by simp)
    simp [h0]
  · intro m k f s hfs
    rw [hIm] at hfs
    let _ : Algebra κ A := φ.toAlgebra
    have hsm : ∀ (c : κ) (z : A), c • z = φ c * z := fun c z => by
      rw [Algebra.smul_def]; rfl
    let T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_lt m).toFinset
    have hT : ∀ d, d ∈ T ↔ d.degree < m := fun d => by simp [T]
    let cf : Fin k × T → A := fun p => coeff (p.2 : σ →₀ ℕ) (s p.1)
    let V : Submodule κ A := Submodule.span κ (Set.range cf)
    have : Module.Finite κ V := FiniteDimensional.span_of_finite κ (Set.finite_range cf)
    let bb := Module.finBasis κ V
    let L := Module.finrank κ V
    let bv : Fin L → A := fun j => (bb j : A)
    have hbv : LinearIndependent κ bv :=
      bb.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    let lam : Fin k × T → Fin L → κ := fun p => bb.repr ⟨cf p, Submodule.subset_span ⟨p, rfl⟩⟩
    have hlam : ∀ p, ∑ j, lam p j • bv j = cf p := by
      intro p
      have h2 := congrArg Subtype.val (bb.sum_repr ⟨cf p, Submodule.subset_span ⟨p, rfl⟩⟩)
      rw [Submodule.coe_sum] at h2
      exact h2
    let a : Fin k → Fin L → MvPowerSeries σ κ := fun i j d =>
      if h : d ∈ T then lam (i, ⟨d, h⟩) j else 0
    let y : Fin L → MvPowerSeries σ A := fun j => C (bv j)
    have hcoeffa : ∀ i j d, coeff d (a i j) = if h : d ∈ T then lam (i, ⟨d, h⟩) j else 0 :=
      fun _ _ _ => rfl
    have hr : ∀ i, s i - ∑ j, Φ (a i j) * y j ∈ XA ^ m := by
      intro i
      refine logSeriesFlat_mem_pow fun d hd => ?_
      have hdT : d ∈ T := (hT d).mpr hd
      rw [map_sub, map_sum]
      simp only [y, coeff_mul_C, Φ, coeff_map, hcoeffa, dif_pos hdT]
      rw [sub_eq_zero]
      simp_rw [← hsm]
      rw [hlam]
    refine ⟨L, a, y, fun j => ?_, fun i => by rw [hIm]; exact hr i⟩
    refine logSeriesFlat_mem_pow fun d hd => ?_
    have hzero : ∑ l, coeff d (∑ i, f i * a i l) • bv l = 0 := by
      have hkey : ∑ l, Φ (∑ i, f i * a i l) * y l =
          ∑ i, Φ (f i) * s i - ∑ i, Φ (f i) * (s i - ∑ l, Φ (a i l) * y l) := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_sub_cancel, Finset.mul_sum, map_sum,
          map_mul, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have h1 : coeff d (∑ i, Φ (f i) * s i) = 0 := logSeriesFlat_coeff_eq_zero hfs hd
      have h2 : coeff d (∑ i, Φ (f i) * (s i - ∑ l, Φ (a i l) * y l)) = 0 :=
        logSeriesFlat_coeff_eq_zero (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hr i)) hd
      have h3 := congrArg (coeff d) hkey
      rw [map_sub, h1, h2, sub_zero, map_sum] at h3
      simp only [y, coeff_mul_C, Φ, coeff_map] at h3
      simp_rw [hsm]
      exact h3
    exact Fintype.linearIndependent_iff.mp hbv _ hzero j

end SeriesMain

theorem logFlat_of_quotients {D₁ D₂ : Type*} [CommRing D₁] [CommRing D₂] [IsLocalRing D₁]
    [IsLocalRing D₂] [IsNoetherianRing D₁] [IsNoetherianRing D₂] (φ : D₁ →+* D₂)
    [IsLocalHom φ]
    (h : ∀ j : ℕ, (Ideal.quotientMap ((maximalIdeal D₁ ^ j).map φ) φ Ideal.le_comap_map).Flat) :
    φ.Flat :=
  logFlat_of_quotients_aux φ h

theorem logMvPowerSeries_map_flat {κ A : Type*} [Field κ] [CommRing A] [IsNoetherianRing A]
    {σ : Type*} [Fintype σ] (φ : κ →+* A) : (MvPowerSeries.map (σ := σ) φ).Flat :=
  logMvPowerSeries_map_flat_aux φ

end LargeCharacteristic.Mixed

end
