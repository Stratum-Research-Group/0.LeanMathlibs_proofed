import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.SeriesDescent
import LargeCharacteristic.LimitLemma.SepBaseChangeFbar

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ}

theorem exists_sepBaseChange [Fact p.Prime] (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i)
    (k₁ : Type u) [Field k₁] [CharP k₁ p] [IsSepClosed k₁] (j : S.k →+* k₁) (hj : IsPSeparable p j) :
    ∃ (S₁ : Setting.{u} p n) (e : k₁ ≃+* S₁.k) (ι : S.K' →+* S₁.K') (D : S.BaseChangeData S₁),
      D.j = e.toRingHom.comp j ∧ D.φ = AlgEquiv.refl ∧ D.perm = Equiv.refl _ ∧
      (∀ a : PowerSeries S.k, ι (algebraMap _ _ a) =
        algebraMap _ _ (PowerSeries.map (e.toRingHom.comp j) a)) ∧
      Module.finrank (LaurentSeries S₁.k) S₁.K' = Module.finrank (LaurentSeries S.k) S.K' ∧
      (∀ g : S.Lam, S₁.io (MvPowerSeries.map (PowerSeries.map (e.toRingHom.comp j)) g) =
        MvPowerSeries.map ι (S.io g)) ∧
      S₁.xi = ι ∘ S.xi ∧ (∀ i, S₁.centre.Y i = MvPowerSeries.map ι (S.centre.Y i)) ∧
      S₁.centre.w = S.centre.w := by
  have : Fact (Irreducible (SepBaseChange.minp₁ S j)) := ⟨SepBaseChange.irreducible_minp₁ S j hj⟩
  have hjj : (RingEquiv.refl k₁).toRingHom.comp j = j := RingHom.ext fun _ => rfl
  refine ⟨SepBaseChange.newSetting S j hj, RingEquiv.refl k₁, SepBaseChange.iota S j,
    { j := (RingEquiv.refl k₁).toRingHom.comp j
      φ := AlgEquiv.refl
      perm := Equiv.refl _
      isPSeparable := by rw [hjj]; exact hj
      weights_eq := rfl
      Fbar_eq := fun a => ?_ }, rfl, rfl, rfl, ?_, SepBaseChange.finrank_adjoinRoot S j, ?_, rfl,
    fun i => rfl, rfl⟩
  · rw [hjj, SepBaseChange.Fbar_newSetting_eq S j hj hw a]
    exact (Ideal.map_id _).symm
  · intro a
    exact SepBaseChange.iota_algebraMap S j a
  · intro g
    exact SepBaseChange.io_newSetting S j hj g

end Setting

theorem map_linear_mem_of_mem_map {σ : Type*} [Fintype σ] {k k₁ : Type*} [Field k] [Field k₁]
    [Algebra k k₁] (ℓ : k₁ →ₗ[k] k) (J : Ideal (MvPowerSeries σ k)) {h : MvPowerSeries σ k₁}
    (hh : h ∈ Ideal.map (MvPowerSeries.map (algebraMap k k₁)) J) :
    (fun e => ℓ (coeff e h) : MvPowerSeries σ k) ∈ J := by
  classical
  let L : MvPowerSeries σ k₁ → MvPowerSeries σ k := fun g e => ℓ (coeff e g)
  have hLc : ∀ (g : MvPowerSeries σ k₁) (e : σ →₀ ℕ), coeff e (L g) = ℓ (coeff e g) :=
    fun _ _ => rfl
  have hL0 : L 0 = 0 := by
    ext e
    rw [hLc]
    simp
  have hLadd : ∀ f g, L (f + g) = L f + L g := by
    intro f g
    ext e
    rw [map_add, hLc, hLc, hLc, map_add, map_add]
  have hLmul : ∀ (a : MvPowerSeries σ k₁) (j : MvPowerSeries σ k),
      L (a * MvPowerSeries.map (algebraMap k k₁) j) = L a * j := by
    intro a j
    ext e
    rw [hLc, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, hLc, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  suffices key : ∀ a : MvPowerSeries σ k₁, L (a * h) ∈ J by
    have h1 := key 1
    rw [one_mul] at h1
    exact h1
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    intro a
    rw [hLmul]
    exact J.mul_mem_left _ hj
  | zero =>
    intro a
    rw [mul_zero, hL0]
    exact J.zero_mem
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add, hLadd]
    exact J.add_mem (hx a) (hy a)
  | smul c x _ hx =>
    intro a
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem baseChange_Fbar_anti {a b : ℝ} (hab : a ≤ b) : S.Fbar b ≤ S.Fbar a :=
  Ideal.map_mono (Ideal.comap_mono (S.centre.ideal_antitone hab))

theorem baseChange_le_ubar_of_mem {g : S.Ser} {a : ℝ} (ha : 0 ≤ a)
    (hg : g ∈ S.Fbar a) : ENNReal.ofReal a ≤ S.ubar g := by
  have h := le_iSup₂ (f := fun (b : ℝ≥0) (_ : g ∈ S.Fbar b) => (b : ℝ≥0∞)) ⟨a, ha⟩ hg
  rwa [ENNReal.ofReal_eq_coe_nnreal ha]

theorem baseChange_mem_Fbar_of_lt {g : S.Ser} {c : ℝ}
    (h : ENNReal.ofReal c < S.ubar g) : g ∈ S.Fbar c := by
  unfold ubar at h
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 h
  obtain ⟨hga, hca⟩ := lt_iSup_iff.1 ha
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hca
  exact S.baseChange_Fbar_anti hca.1.le hga

theorem dominates_update_min {V : Centre (Fin n) S.k} (hV : S.Dominates V)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ l, φ (V.Y l) = X l) (i : Fin n) (r : ℝ) (hr : 0 ≤ r)
    (hder : ∀ (h : S.Ser) (s : ℕ), S.ubar h ≤
      S.ubar (φ.symm (hasseDeriv (Finsupp.single i s) (φ h))) + ENNReal.ofReal (s * r))
    (V' : Centre (Fin n) S.k) (hY : V'.Y = V.Y) (hw' : V'.w = Function.update V.w i (min (V.w i) r)) :
    S.Dominates V' := by
  classical
  intro a ha h hh
  have hVa := hV a ha hh
  have hφ' : ∀ l, φ (V'.Y l) = X l := fun l => by rw [hY]; exact hφ l
  rw [V.mem_ideal_iff hφ] at hVa
  rw [V'.mem_ideal_iff hφ', hw']
  intro b hb
  set s := b i with hs
  set b' : Fin n →₀ ℕ := b.erase i with hb'
  have hbb : b' + Finsupp.single i s = b := by
    ext t
    by_cases ht : t = i
    · subst ht
      simp [hb', hs]
    · simp [hb', Finsupp.erase_ne ht, Ne.symm ht]
  set g' := φ.symm (hasseDeriv (Finsupp.single i s) (φ h)) with hg'
  have hcoef : coeff b' (φ g') = coeff b (φ h) := by
    rw [hg', AlgEquiv.apply_symm_apply, coeff_hasseDeriv, hbb, Finset.prod_eq_one, one_mul]
    intro t ht
    have ht' := Finsupp.support_single_subset ht
    rw [Finset.mem_singleton] at ht'
    subst ht'
    simp [hb']
  have hb'ne : coeff b' (φ g') ≠ 0 := hcoef ▸ hb
  have hsr : 0 ≤ (s : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr
  have hlow : a - s * r ≤ exponentWeight V.w b' := by
    by_contra hcon
    push Not at hcon
    have hwnn : 0 ≤ exponentWeight V.w b' :=
      Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (V.nonneg t)
    set d := exponentWeight V.w b' with hd
    have hc0 : 0 ≤ (d + (a - s * r)) / 2 := by linarith
    have hlt : ENNReal.ofReal ((d + (a - s * r)) / 2) < S.ubar g' := by
      by_contra hle
      push Not at hle
      have h1 := (S.baseChange_le_ubar_of_mem ha hh).trans (hder h s)
      have h2 : ENNReal.ofReal a ≤ ENNReal.ofReal ((d + (a - s * r)) / 2 + s * r) := by
        rw [ENNReal.ofReal_add hc0 hsr]
        exact h1.trans (by gcongr)
      have h3 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
      linarith
    have hmem := hV _ hc0 (S.baseChange_mem_Fbar_of_lt hlt)
    rw [V.mem_ideal_iff hφ] at hmem
    have h4 := hmem b' hb'ne
    linarith
  have hfull := hVa b hb
  have hsingle : ∀ (v : Fin n → ℝ), exponentWeight v (Finsupp.single i s) = s * v i := by
    intro v
    simp [exponentWeight, Finsupp.single_apply]
  have hupd : exponentWeight (Function.update V.w i (min (V.w i) r)) b' =
      exponentWeight V.w b' := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = i
    · subst ht
      simp [hb']
    · rw [Function.update_of_ne ht]
  have e1 : exponentWeight V.w b = s * V.w i + exponentWeight V.w b' := by
    rw [← hbb, exponentWeight_add, hsingle, add_comm]
  have e2 : exponentWeight (Function.update V.w i (min (V.w i) r)) b =
      s * min (V.w i) r + exponentWeight V.w b' := by
    rw [← hbb, exponentWeight_add, hsingle, hupd, add_comm, Function.update_self]
  rw [e2, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), ← min_add_add_right]
  exact le_min (by linarith) (by linarith)

theorem dominates_min_maxWeight {V : Centre (Fin n) S.k} (hV : S.Dominates V)
    (V' : Centre (Fin n) S.k) (hY : V'.Y = V.Y) (hw' : V'.w = fun i => min (V.w i) S.maxWeight) :
    S.Dominates V' := by
  classical
  have hR : 0 ≤ S.maxWeight := Real.iSup_nonneg fun i => S.centre.nonneg i
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  have hder : ∀ (i : Fin n) (h : S.Ser) (s : ℕ), S.ubar h ≤
      S.ubar (φ.symm (hasseDeriv (Finsupp.single i s) (φ h))) +
        ENNReal.ofReal (s * S.maxWeight) := by
    intro i h s
    have h1 := S.ubar_le_ubar_hasseDeriv (T := V.Y) V.isParameters φ.symm
      (fun l => (AlgEquiv.symm_apply_eq φ).2 (hφ l).symm) (Finsupp.single i s) h
    rw [AlgEquiv.symm_symm, Finsupp.degree_single, mul_comm] at h1
    exact h1
  have key : ∀ s : Finset (Fin n), ∀ W : Centre (Fin n) S.k, W.Y = V.Y →
      W.w = (fun i => if i ∈ s then min (V.w i) S.maxWeight else V.w i) → S.Dominates W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hWY hWw
      have hWV : W = V := by
        cases W
        cases V
        simp only at hWY hWw
        subst hWY
        simp only [Finset.notMem_empty, if_false] at hWw
        subst hWw
        rfl
      rw [hWV]
      exact hV
    | insert i s hi ih =>
      intro W hWY hWw
      let Ws : Centre (Fin n) S.k :=
        ⟨V.Y, fun t => if t ∈ s then min (V.w t) S.maxWeight else V.w t, V.isParameters,
          fun t => by
            split_ifs
            · exact le_min (V.nonneg t) hR
            · exact V.nonneg t⟩
      have hWs : S.Dominates Ws := ih Ws rfl rfl
      refine S.dominates_update_min hWs φ hφ i S.maxWeight hR (hder i) W hWY ?_
      rw [hWw]
      funext t
      by_cases ht : t = i
      · subst ht
        simp [Ws, hi]
      · simp [Ws, ht]
  exact key Finset.univ V' hY (by rw [hw']; funext i; simp)

theorem BaseChange.descend [Fact p.Prime] {S₀ S : Setting.{u} p n} (h : S₀.BaseChange S)
    (hw : ∀ i, 0 < S₀.centre.w i) {V : Centre (Fin n) S.k} (hV : S.Dominates V)
    (lb : Fin n → ℝ) (hlb : ∀ i, ENNReal.ofReal (lb i) ≤ S.ubar (V.Y i)) :
    ∃ V₀ : Centre (Fin n) S₀.k, V₀.w = V.w ∧ S₀.Dominates V₀ ∧
      ∀ i, ENNReal.ofReal (lb i) ≤ S₀.ubar (V₀.Y i) := by
  classical
  obtain ⟨D⟩ := h
  let _ : Algebra S₀.k S.k := D.j.toAlgebra
  have hwS : ∀ i, 0 < S.centre.w i := fun i => by
    rw [D.weights_eq]
    exact hw _
  have hωpos : ∀ i, 0 < V.w i := fun i => Dominates.pos S hwS hV i

  set c : Fin n → ℝ := fun i => max (lb i) 0 with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => le_max_right _ _
  have hcl : ∀ i, ENNReal.ofReal (c i) = ENNReal.ofReal (lb i) := by
    intro i
    rcases le_total (lb i) 0 with h1 | h1
    · rw [hc]
      dsimp only
      rw [max_eq_right h1, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h1]
    · rw [hc]
      dsimp only
      rw [max_eq_left h1]
  have hYc : ∀ i, V.Y i ∈ S.Fbar (c i) := by
    intro i
    by_cases h0 : V.Y i = 0
    · rw [h0]
      exact Submodule.zero_mem _
    obtain ⟨h', hred, hnu⟩ := S.exists_lift_nuK_eq_ubar hwS h0
    have hle : ENNReal.ofReal (c i) ≤ S.nuK h' := by
      rw [hnu, hcl i]
      exact hlb i
    have hmem : S.io h' ∈ S.centre.ideal (c i) := SeriesDescent.mem_ideal_of_le_value S.centre hle
    rw [← hred]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 hmem)

  have hJ : ∀ (a : ℝ) (g : S.Ser), g ∈ Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a) ↔
      D.φ g ∈ S.Fbar a := by
    intro a g
    rw [D.Fbar_eq a]
    conv_lhs => rw [← Ideal.comap_map_of_bijective D.φ D.φ.bijective
      (I := Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a))]
    rfl
  have hcsum : ∀ i, c i ≤ ∑ j, c j := fun i =>
    Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_univ i)
  obtain ⟨N₀, hN₀⟩ := S₀.exists_pow_le_Fbar hw (∑ i, c i)
  obtain ⟨N₁, hN₁⟩ := S.exists_pow_le_Fbar hwS (∑ i, c i)
  set N := N₀ + N₁ with hN
  have hNc0 : ∀ i, seriesMaximalIdeal (Fin n) S₀.k ^ N ≤ S₀.Fbar (c i) := fun i =>
    (Ideal.pow_le_pow_right (by omega)).trans (hN₀.trans (S₀.baseChange_Fbar_anti (hcsum i)))
  have hNc1 : ∀ i, seriesMaximalIdeal (Fin n) S.k ^ N ≤
      Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar (c i)) := by
    intro i x hx
    rw [hJ]
    have h1 := FormalInverseFunction.algEquiv_mem_pow D.φ hx
    exact (S.baseChange_Fbar_anti (hcsum i)) (hN₁ (Ideal.pow_le_pow_right (by omega) h1))

  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ i, μ ≤ V.w i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min V.w
      exact ⟨V.w i₀, hωpos i₀, hi₀⟩
  set Rs : ℝ := ∑ i, V.w i with hRs
  have hRsi : ∀ i, V.w i ≤ Rs := fun i =>
    Finset.single_le_sum (fun j _ => V.nonneg j) (Finset.mem_univ i)
  set M : ℕ := N + ⌈Rs / μ⌉₊ + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hMN : N ≤ M := by omega
  have hMμ : ∀ i, V.w i ≤ M * μ := by
    intro i
    have h1 : Rs / μ ≤ ⌈Rs / μ⌉₊ := Nat.le_ceil _
    have h2 : (⌈Rs / μ⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈Rs / μ⌉₊ ≤ M)
    calc V.w i ≤ Rs := hRsi i
      _ = Rs / μ * μ := by field_simp
      _ ≤ M * μ := by gcongr; linarith

  set V1 := SeriesDescent.centreMap D.φ.symm V with hV1
  have hdom1 : ∀ a, 0 ≤ a → ∀ g, g ∈ Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a) →
      g ∈ V1.ideal a := by
    intro a ha g hg
    rw [hV1, SeriesDescent.ideal_centreMap]
    have h1 := hV a ha ((hJ a g).1 hg)
    have h2 := Ideal.mem_map_of_mem D.φ.symm h1
    rwa [AlgEquiv.symm_apply_apply] at h2
  have hlb1 : ∀ i, V1.Y i ∈ Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar (c i)) := by
    intro i
    rw [hJ]
    show D.φ (D.φ.symm (V.Y i)) ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact hYc i

  obtain ⟨φ₁, hφ₁⟩ := (isParameters_iff_isStraightenable V1.Y).1 V1.isParameters
  set U' : Fin n → S.Ser := fun s => φ₁ (X s) with hU'
  have hφ₁sub : ∀ g, φ₁ g = subst U' g := SeriesDescent.algEquiv_eq_subst φ₁
  have hU'm : ∀ s, U' s ∈ seriesMaximalIdeal (Fin n) S.k := fun s => by
    have h1 := FormalInverseFunction.algEquiv_mem_pow φ₁ (n := 1)
      (g := (X s : S.Ser)) (by rw [pow_one]; exact X_mem_seriesMaximalIdeal s)
    rwa [pow_one] at h1
  have hU'p : IsParameters U' := SeriesDescent.isParameters_algEquiv φ₁ isParameters_X
  set U'' : Fin n → S.Ser := fun s => ((truncTotal M (U' s) : MvPolynomial (Fin n) S.k) : S.Ser)
    with hU''
  have hU''c : ∀ s e, coeff e (U'' s) = if e.degree < M then coeff e (U' s) else 0 := by
    intro s e
    rw [hU'', MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  have hU''M : ∀ s (e : Fin n →₀ ℕ), M ≤ e.degree → coeff e (U'' s) = 0 := by
    intro s e he
    rw [hU''c, if_neg (not_lt.2 he)]
  have hU''d : ∀ s, U'' s - U' s ∈ seriesMaximalIdeal (Fin n) S.k ^ M := by
    intro s
    refine SeriesDescent.mem_pow_of_coeff fun e he => ?_
    rw [map_sub, hU''c, if_pos he, sub_self]
  have hU''m : ∀ s, U'' s ∈ seriesMaximalIdeal (Fin n) S.k := by
    intro s
    rw [mem_seriesMaximalIdeal, ← coeff_zero_eq_constantCoeff_apply, hU''c,
      if_pos (by simp; omega), coeff_zero_eq_constantCoeff_apply, ← mem_seriesMaximalIdeal]
    exact hU'm s
  have hU''p : IsParameters U'' := by
    refine ⟨hU''m, ?_⟩
    have hlin : (fun s => linearPart (U'' s)) = fun s => linearPart (U' s) := by
      funext s t
      simp only [linearPart]
      rw [hU''c, if_pos (by simp; omega)]
    rw [hlin]
    exact hU'p.linearIndependent
  obtain ⟨φ₂, hφ₂⟩ := (isParameters_iff_isStraightenable U'').1 hU''p
  have hψ₂sub : ∀ g, φ₂.symm g = subst U'' g := by
    intro g
    rw [SeriesDescent.algEquiv_eq_subst φ₂.symm g]
    congr 1
    funext s
    rw [AlgEquiv.symm_apply_eq, hφ₂]
  set V2 : Centre (Fin n) S.k :=
    ⟨fun s => φ₂ (X s), V.w, SeriesDescent.isParameters_algEquiv φ₂ isParameters_X, V.nonneg⟩
    with hV2
  have hψ₂T : ∀ s, φ₂.symm (V2.Y s) = X s := fun s => φ₂.symm_apply_apply _
  have hTdiff : ∀ s, V1.Y s - V2.Y s ∈ seriesMaximalIdeal (Fin n) S.k ^ M := by
    intro s
    have h1 : φ₂.symm (V1.Y s) - X s ∈ seriesMaximalIdeal (Fin n) S.k ^ M := by
      rw [hψ₂sub, ← hφ₁ s, hφ₁sub]
      exact SeriesDescent.subst_sub_subst_mem_pow hU''m hU'm hU''d _
    have h2 := FormalInverseFunction.algEquiv_mem_pow φ₂ h1
    rwa [map_sub, AlgEquiv.apply_symm_apply] at h2
  have hle12 : ∀ a, V1.ideal a ≤ V2.ideal a := by
    refine SeriesDescent.ideal_le_of_mem V2 V1 rfl (fun s => ?_)
    have e : V1.Y s = V2.Y s + (V1.Y s - V2.Y s) := by ring
    rw [e]
    refine Ideal.add_mem _ (V2.Y_mem_ideal s) ?_
    exact V2.ideal_antitone (hMμ s)
      (SeriesDescent.pow_le_ideal V2 hμ0.le hμ M (hTdiff s))
  have hdom2 : ∀ a, 0 ≤ a → ∀ g, g ∈ Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a) →
      g ∈ V2.ideal a := fun a ha g hg => hle12 a (hdom1 a ha g hg)
  have hlb2 : ∀ i, V2.Y i ∈ Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar (c i)) := by
    intro i
    have e : V2.Y i = V1.Y i - (V1.Y i - V2.Y i) := by ring
    rw [e]
    exact Ideal.sub_mem _ (hlb1 i) (hNc1 i (Ideal.pow_le_pow_right hMN (hTdiff i)))

  set G : Fin n → S.Ser := fun s => ((truncTotal M (V2.Y s) : MvPolynomial (Fin n) S.k) : S.Ser)
    with hG
  have hGc : ∀ s e, coeff e (G s) = if e.degree < M then coeff e (V2.Y s) else 0 := by
    intro s e
    rw [hG, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  have hGM : ∀ s (e : Fin n →₀ ℕ), M ≤ e.degree → coeff e (G s) = 0 := by
    intro s e he
    rw [hGc, if_neg (not_lt.2 he)]
  have hGd : ∀ s, G s - V2.Y s ∈ seriesMaximalIdeal (Fin n) S.k ^ M := by
    intro s
    refine SeriesDescent.mem_pow_of_coeff fun e he => ?_
    rw [map_sub, hGc, if_pos he, sub_self]
  have hGJ : ∀ i, G i ∈ Ideal.map (MvPowerSeries.map (algebraMap S₀.k S.k)) (S₀.Fbar (c i)) := by
    intro i
    have e : G i = V2.Y i + (G i - V2.Y i) := by ring
    rw [e]
    exact Ideal.add_mem _ (hlb2 i) (hNc1 i (Ideal.pow_le_pow_right hMN (hGd i)))
  have hGX : ∀ s (b : Fin n →₀ ℕ), b.degree < M → coeff b (subst U'' (G s)) = coeff b (X s) := by
    intro s b hb
    have h1 : subst U'' (G s) - X s ∈ seriesMaximalIdeal (Fin n) S.k ^ M := by
      rw [← hψ₂sub, ← hψ₂T s, ← map_sub]
      exact FormalInverseFunction.algEquiv_mem_pow φ₂.symm (hGd s)
    have h2 := SeriesDescent.coeff_eq_zero_of_mem_pow h1 hb
    rwa [map_sub, sub_eq_zero] at h2

  obtain ⟨U₀, G₀, ℓ, hU₀, hG₀, hdomC, hGC⟩ := SeriesDescent.specialise (p := p)
    (k₀ := S₀.k) (k₁ := S.k) D.isPSeparable M U'' hU''p hU''M G hGM
  obtain ⟨φ₀, hφ₀⟩ := (isParameters_iff_isStraightenable U₀).1 hU₀
  have hψ₀sub : ∀ g, φ₀.symm g = subst U₀ g := by
    intro g
    rw [SeriesDescent.algEquiv_eq_subst φ₀.symm g]
    congr 1
    funext s
    rw [AlgEquiv.symm_apply_eq, hφ₀]
  refine ⟨⟨fun s => φ₀ (X s), V.w, SeriesDescent.isParameters_algEquiv φ₀ isParameters_X,
    V.nonneg⟩, rfl, ?_, ?_⟩
  · intro a ha h hh
    rw [Centre.mem_ideal_iff _ (φ := φ₀.symm) (fun s => φ₀.symm_apply_apply _)]
    intro b hb
    by_contra hlt
    have h1 := hdom2 a ha _ (Ideal.mem_map_of_mem (MvPowerSeries.map D.j) hh)
    rw [V2.mem_ideal_iff hψ₂T] at h1
    have h2 : coeff b (φ₂.symm (MvPowerSeries.map D.j h)) = 0 := by
      by_contra h3
      exact hlt (h1 b h3)
    rw [hψ₂sub] at h2
    have h4 := hdomC h b 0 (by rw [map_zero]; exact h2)
    exact hb (by rw [hψ₀sub]; exact h4)
  · intro i
    rw [← hcl i]
    refine S₀.baseChange_le_ubar_of_mem (hc0 i) ?_
    have hG₀mem : G₀ i ∈ S₀.Fbar (c i) := by
      have h1 := map_linear_mem_of_mem_map ℓ (S₀.Fbar (c i)) (hGJ i)
      have e : G₀ i = (fun e => ℓ (coeff e (G i)) : MvPowerSeries (Fin n) S₀.k) := by
        ext e
        rw [hG₀]
        rfl
      rw [e]
      exact h1
    have hcoef : ∀ b : Fin n →₀ ℕ, b.degree < M →
        coeff b (subst U₀ (G₀ i)) = coeff b (X i : S₀.Ser) := by
      intro b hb
      refine hGC i b _ ?_
      rw [hGX i b hb, coeff_X, coeff_X]
      split_ifs <;> simp
    have hdiff : (X i : S₀.Ser) - subst U₀ (G₀ i) ∈ seriesMaximalIdeal (Fin n) S₀.k ^ M :=
      SeriesDescent.mem_pow_of_coeff fun b hb => by rw [map_sub, hcoef b hb, sub_self]
    have h1 := FormalInverseFunction.algEquiv_mem_pow φ₀ hdiff
    rw [map_sub, ← hψ₀sub, AlgEquiv.apply_symm_apply] at h1
    have e : φ₀ (X i) = (φ₀ (X i) - G₀ i) + G₀ i := by ring
    show φ₀ (X i) ∈ _
    rw [e]
    exact Ideal.add_mem _ (hNc0 i (Ideal.pow_le_pow_right hMN h1)) hG₀mem

theorem BaseChange.maxWeight_eq {S₀ S : Setting.{u} p n} (h : S₀.BaseChange S) :
    S.maxWeight = S₀.maxWeight := by
  obtain ⟨D⟩ := h
  unfold maxWeight
  rw [D.weights_eq]
  exact D.perm.iSup_comp (g := fun i => S₀.centre.w i)

theorem BaseChange.sum_weights_eq {S₀ S : Setting.{u} p n} (h : S₀.BaseChange S) :
    ∑ i, S.centre.w i = ∑ i, S₀.centre.w i := by
  obtain ⟨D⟩ := h
  rw [D.weights_eq]
  exact Equiv.sum_comp D.perm (fun i => S₀.centre.w i)

theorem BaseChange.psi_eq {S₀ S : Setting.{u} p n} (h : S₀.BaseChange S) {N : ℕ}
    (g : Gauge N) : g.psi S.centre.w = g.psi S₀.centre.w := by
  obtain ⟨D⟩ := h
  rw [D.weights_eq]
  unfold Gauge.psi
  conv_rhs => rw [← (Equiv.embeddingCongr D.perm (Equiv.refl (Fin N))).iSup_comp]
  refine iSup_congr fun ι => ?_
  conv_rhs => rw [← Equiv.sum_comp D.perm]
  simp [Equiv.embeddingCongr_apply]

theorem BaseChange.weights_pos {S₀ S : Setting.{u} p n} (h : S₀.BaseChange S)
    (hw : ∀ i, 0 < S₀.centre.w i) : ∀ i, 0 < S.centre.w i := by
  obtain ⟨D⟩ := h
  intro i
  rw [D.weights_eq]
  exact hw _

end Setting

end LimitLemma

end LargeCharacteristic

end
