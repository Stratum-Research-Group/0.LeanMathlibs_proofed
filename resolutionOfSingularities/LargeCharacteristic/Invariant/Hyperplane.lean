import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.CentreFacts
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.FormalInverseFunction
import LargeCharacteristic.SeriesDescent
import LargeCharacteristic.GaugeFacts
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

section HyperplaneTools

private theorem hyperplane_psi_lt {N p : ℕ} [NeZero N] (g : Gauge N) (hg : g.Good p)
    {σ τ : Type*} [Fintype σ] [Fintype τ] (hσ : Fintype.card σ ≤ N) (j : σ)
    (E : Option τ ≃ σ) (hEn : E none = j) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hj : 0 < w j) :
    g.psi (fun t => max (w (E (some t))) (w j / 2)) < g.psi w := by
  classical
  have hcardτ : Fintype.card τ < N := by
    have h1 := Fintype.card_congr E
    rw [Fintype.card_option] at h1
    omega
  set w' : τ → ℝ := fun t => max (w (E (some t))) (w j / 2) with hw'
  have : Nonempty (τ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨ι', hι'⟩ := exists_eq_ciSup_of_finite (f := fun ι : τ ↪ Fin N => ∑ t, g.c (ι t) * w' t)
  obtain ⟨f, hf⟩ : ∃ f : Fin N, ∀ t, ι' t ≠ f := by
    by_contra hcon
    push Not at hcon
    have hs : Function.Surjective ι' := fun f => by
      obtain ⟨t, ht⟩ := hcon f
      exact ⟨t, ht⟩
    have := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin] at this
    omega
  set B : Finset τ := Finset.univ.filter fun t => w (E (some t)) < w j / 2 with hB
  set S : Finset (Fin N) := insert f (B.image ι') with hS
  have hSne : S.Nonempty := ⟨f, Finset.mem_insert_self _ _⟩
  set m := S.min' hSne with hm
  have hmS : m ∈ S := S.min'_mem hSne
  let κ : Option τ → Fin N := fun o => match o with
    | none => m
    | some t => if ι' t = m then f else ι' t
  have hκinj : Function.Injective κ := by
    intro o₁ o₂ h12
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · simp only [κ] at h12
      split_ifs at h12 with h
      · exact absurd (h.trans h12) (hf t₂)
      · exact absurd h12.symm h
    · simp only [κ] at h12
      split_ifs at h12 with h
      · exact absurd (h.trans h12.symm) (hf t₁)
      · exact absurd h12 h
    · simp only [κ] at h12
      split_ifs at h12 with h₁ h₂ h₂
      · exact congrArg some (ι'.injective (h₁.trans h₂.symm))
      · exact absurd h12.symm (hf t₂)
      · exact absurd h12 (hf t₁)
      · exact congrArg some (ι'.injective h12)
  have hψ : ∑ o, g.c (κ o) * w (E o) ≤ g.psi w := by
    have := g.sum_le_psi w ⟨κ ∘ E.symm, hκinj.comp E.symm.injective⟩
    simp only [Function.Embedding.coeFn_mk, Function.comp_apply] at this
    rw [← E.sum_comp (fun s => g.c (κ (E.symm s)) * w s)] at this
    simpa only [Equiv.symm_apply_apply] using this
  rw [Fintype.sum_option] at hψ
  have hκn : κ none = m := rfl
  rw [hκn, hEn] at hψ
  have hpsi' : g.psi w' = ∑ t, g.c (ι' t) * w' t := by
    rw [hι']
    rfl
  have hterm : ∀ t, g.c (ι' t) * w' t ≤ g.c (κ (some t)) * w (E (some t)) +
      w j / 2 * (if t ∈ B then g.c (ι' t) else 0) := by
    intro t
    by_cases htB : t ∈ B
    · have hlt : w (E (some t)) < w j / 2 := (Finset.mem_filter.1 htB).2
      have h1 : w' t = w j / 2 := max_eq_right hlt.le
      rw [h1, if_pos htB]
      have : 0 ≤ g.c (κ (some t)) * w (E (some t)) := mul_nonneg (g.pos _).le (hw _)
      nlinarith
    · have hge : w j / 2 ≤ w (E (some t)) := by
        by_contra hlt
        exact htB (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩)
      have hw't : w' t = w (E (some t)) := max_eq_left hge
      have hne : ι' t ≠ m := by
        intro hm'
        have : ι' t ∈ S := hm' ▸ hmS
        rcases Finset.mem_insert.1 this with h | h
        · exact hf t h
        · obtain ⟨t', ht', htt'⟩ := Finset.mem_image.1 h
          exact htB (ι'.injective htt' ▸ ht')
      have : κ (some t) = ι' t := by
        show (if ι' t = m then f else ι' t) = ι' t
        rw [if_neg hne]
      rw [hw't, this, if_neg htB, mul_zero, add_zero]
  have hsumB : ∑ t ∈ B, g.c (ι' t) < 2 * g.c m := by
    have h1 : ∑ t ∈ B, g.c (ι' t) = ∑ x ∈ B.image ι', g.c x :=
      (Finset.sum_image fun a _ b _ hab => ι'.injective hab).symm
    have h2 : ∑ x ∈ B.image ι', g.c x ≤ ∑ x ∈ S, g.c x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun x _ _ => (g.pos x).le
    have h3 : ∑ x ∈ S, g.c x = g.c m + ∑ x ∈ S.erase m, g.c x :=
      (Finset.add_sum_erase S _ hmS).symm
    have h4 : ∑ x ∈ S.erase m, g.c x ≤ ∑ x ∈ Finset.univ.filter (fun x => m < x), g.c x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
          obtain ⟨hxm, hxS⟩ := Finset.mem_erase.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            lt_of_le_of_ne (S.min'_le x hxS) (Ne.symm hxm)⟩)
        fun x _ _ => (g.pos x).le
    have h5 := g.sum_lt_of_conditionG p hg.1 m
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  have hlt : w j / 2 * ∑ t ∈ B, g.c (ι' t) < g.c m * w j := by
    have := mul_lt_mul_of_pos_left hsumB (show 0 < w j / 2 by linarith)
    linarith
  rw [hpsi']
  linarith

end HyperplaneTools

section HyperplaneTools2

private theorem hyperplane_psi_drop {N : ℕ} (g : Gauge N) {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hσ : Fintype.card σ ≤ N) (E : Option τ ≃ σ) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h0 : w (E none) = 0) :
    g.psi (fun t => w (E (some t))) = g.psi w := by
  have hcard : Fintype.card τ + Fintype.card PUnit.{1} ≤ N := by
    have h1 := Fintype.card_congr E
    rw [Fintype.card_option] at h1
    simp only [Fintype.card_unique]
    omega
  rw [← g.psi_comp_equiv E w, ← g.psi_comp_equiv
    (Equiv.optionEquivSumPUnit τ : Option τ ≃ τ ⊕ PUnit.{1}).symm (w ∘ E)]
  have : (w ∘ E) ∘ (Equiv.optionEquivSumPUnit τ : Option τ ≃ τ ⊕ PUnit.{1}).symm =
      Sum.elim (fun t => w (E (some t))) (0 : PUnit.{1} → ℝ) := by
    funext x
    rcases x with t | u
    · simp
    · simp [h0]
  rw [this, g.psi_sum_elim_zero (fun t => hw _) hcard]

variable {σ τ k : Type*} [Fintype σ] [Fintype τ] [Field k]

private theorem hyperplane_linearPart_mul (h x : MvPowerSeries σ k)
    (hx : MvPowerSeries.constantCoeff x = 0) :
    linearPart (h * x) = MvPowerSeries.constantCoeff h • linearPart x := by
  have hF' : h - MvPowerSeries.C (MvPowerSeries.constantCoeff h) ∈ seriesMaximalIdeal σ k :=
    mem_seriesMaximalIdeal.2 (by rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self])
  have hsq : (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x ∈
      seriesMaximalIdeal σ k ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hF' (mem_seriesMaximalIdeal.2 hx)
  have e : h * x = MvPowerSeries.C (MvPowerSeries.constantCoeff h) * x +
      (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x := by ring
  funext u
  have hz : MvPowerSeries.coeff (Finsupp.single u 1)
      ((h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x) = 0 :=
    SeriesDescent.coeff_eq_zero_of_mem_pow hsq (by simp)
  show MvPowerSeries.coeff (Finsupp.single u 1) (h * x) =
    MvPowerSeries.constantCoeff h * MvPowerSeries.coeff (Finsupp.single u 1) x
  rw [e, map_add, hz, add_zero, MvPowerSeries.coeff_C_mul]

private theorem hyperplane_linearPart_sq {x : MvPowerSeries σ k}
    (hx : x ∈ seriesMaximalIdeal σ k ^ 2) : linearPart x = 0 := by
  funext u
  exact SeriesDescent.coeff_eq_zero_of_mem_pow hx (by simp)

private theorem hyperplane_smul_mem (I : Ideal (MvPowerSeries σ k)) (a : k)
    {y : MvPowerSeries σ k} (hy : y ∈ I) : a • y ∈ I := by
  rw [MvPowerSeries.smul_eq_C_mul]
  exact I.mul_mem_left _ hy

private theorem hyperplane_prod_mem (C : Centre τ k) (f : σ → MvPowerSeries τ k) (W : σ → ℝ)
    (hf : ∀ s, f s ∈ C.ideal (W s)) (b : σ →₀ ℕ) :
    ∏ s, f s ^ b s ∈ C.ideal (∑ s, (b s : ℝ) * W s) := by
  classical
  have hpow : ∀ s (n : ℕ), f s ^ n ∈ C.ideal (n * W s) := by
    intro s n
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul ih (hf s))
  have hprod : ∀ t : Finset σ, ∏ s ∈ t, f s ^ b s ∈ C.ideal (∑ s ∈ t, (b s : ℝ) * W s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (hpow x (b x)) ih)
  exact hprod Finset.univ

private theorem hyperplane_sum_split {σ τ M : Type*} [Fintype σ] [Fintype τ] [AddCommMonoid M]
    (E : Option τ ≃ σ) (f : σ → M) : ∑ s, f s = f (E none) + ∑ t, f (E (some t)) := by
  rw [← E.sum_comp, Fintype.sum_option]

private theorem hyperplane_prod_split {σ τ M : Type*} [Fintype σ] [Fintype τ] [CommMonoid M]
    (E : Option τ ≃ σ) (f : σ → M) : ∏ s, f s = f (E none) * ∏ t, f (E (some t)) := by
  rw [← E.prod_comp, Fintype.prod_option]

end HyperplaneTools2

variable {p N : ℕ} {σ τ k ι : Type*} [Fintype σ] [Fintype τ] [Field k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

theorem hyperplane_restrict [NeZero N] (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
    (π : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (hπ : Function.Surjective π)
    (h : MvPowerSeries σ k) (hker : RingHom.ker π = Ideal.span {h}) (hlin : linearPart h ≠ 0)
    (hcard : Fintype.card τ + 1 = Fintype.card σ)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hadm : F.Admissible c v) :
    ∃ v' : Centre τ k, (F.map π.toRingHom).Admissible (fun i => π (c i)) v' ∧
      (g.psi v'.w < g.psi v.w ∨
        (g.psi v'.w = g.psi v.w ∧ (∀ a, v'.ideal a = (v.ideal a).map π.toRingHom) ∧
          LinearIndependent k
            (Option.elim' (linearPart h) (fun s : v.plusIndices => linearPart (v.Y s))))) := by
  classical

  have hh0 : MvPowerSeries.constantCoeff h = 0 := by
    by_contra hne
    have hu : IsUnit h := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)
    have h1 : (1 : MvPowerSeries σ k) ∈ RingHom.ker π := by
      rw [hker, Ideal.span_singleton_eq_top.2 hu]
      exact Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hπC : ∀ a : k, π (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => by
    rw [← mul_one (MvPowerSeries.C a), ← MvPowerSeries.smul_eq_C_mul, map_smul, map_one,
      MvPowerSeries.smul_eq_C_mul, mul_one]
  have hmem_m : ∀ x ∈ seriesMaximalIdeal σ k, π x ∈ seriesMaximalIdeal τ k := by
    intro x hx
    rw [mem_seriesMaximalIdeal] at hx ⊢
    by_contra hne
    have hu : IsUnit (π x) := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    obtain ⟨y, rfl⟩ := hπ u
    have hk : x * y - 1 ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, hu', map_one, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at hk
    obtain ⟨z, hz⟩ := hk
    have h2 := congrArg MvPowerSeries.constantCoeff hz
    rw [map_mul, hh0, mul_zero, map_sub, map_mul, hx, zero_mul, map_one] at h2
    norm_num at h2
  have hconst : ∀ x, MvPowerSeries.constantCoeff (π x) = MvPowerSeries.constantCoeff x := by
    intro x
    have h1 := hmem_m (x - MvPowerSeries.C (MvPowerSeries.constantCoeff x))
      (by rw [mem_seriesMaximalIdeal, map_sub, MvPowerSeries.constantCoeff_C, sub_self])
    rw [mem_seriesMaximalIdeal, map_sub, map_sub, hπC, MvPowerSeries.constantCoeff_C,
      sub_eq_zero] at h1
    exact h1
  have hmapm : (seriesMaximalIdeal σ k).map π = seriesMaximalIdeal τ k := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hmem_m x hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := hπ y
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_seriesMaximalIdeal, ← hconst]
    exact mem_seriesMaximalIdeal.1 hy
  have hsq' : ∀ y ∈ seriesMaximalIdeal τ k ^ 2, ∃ q ∈ seriesMaximalIdeal σ k ^ 2, π q = y := by
    intro y hy
    rw [← hmapm, ← Ideal.map_pow] at hy
    exact (Ideal.mem_map_iff_of_surjective π hπ).1 hy
  have hsqm : ∀ x ∈ seriesMaximalIdeal σ k ^ 2, π x ∈ seriesMaximalIdeal τ k ^ 2 := by
    intro x hx
    have := Ideal.mem_map_of_mem π hx
    rwa [Ideal.map_pow, hmapm] at this

  have hne : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  let B := basisOfLinearIndependentOfCardEqFinrank v.isParameters.linearIndependent
    (by rw [Module.finrank_fintype_fun_eq_card])
  have hB : ∀ s, B s = linearPart (v.Y s) := fun s => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  set α := B.repr (linearPart h) with hα_def
  have hα : linearPart h = ∑ s, α s • linearPart (v.Y s) := by
    conv_lhs => rw [← B.sum_repr (linearPart h)]
    simp only [hB]
    rfl
  obtain ⟨s₀, hs₀⟩ : ∃ s, α s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hlin (by rw [hα]; simp [hcon])
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.univ.filter fun s => α s ≠ 0) v.w
    ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩⟩
  have hαj : α j ≠ 0 := (Finset.mem_filter.1 hjmem).2
  have hjmin' : ∀ s, α s ≠ 0 → v.w j ≤ v.w s := fun s hs =>
    hjmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  obtain ⟨e⟩ : Nonempty (τ ≃ {s // s ≠ j}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 := Fintype.card_congr (Equiv.optionSubtypeNe j)
    rw [Fintype.card_option] at h1
    omega
  let E : Option τ ≃ σ := (Equiv.optionCongr e).trans (Equiv.optionSubtypeNe j)
  have hEn : E none = j := by simp [E]
  have hEsymm : E.symm j = none := by rw [← hEn, Equiv.symm_apply_apply]
  set W := v.w j with hW
  let Y' : τ → MvPowerSeries τ k := fun t => π (v.Y (E (some t)))
  let w' : τ → ℝ := fun t => max (v.w (E (some t))) (W / 2)
  let Lπ : MvPowerSeries σ k →ₗ[k] (τ → k) := (linearPartMap τ k).comp π.toLinearMap
  have hLπ : ∀ x, Lπ x = linearPart (π x) := fun x => rfl
  have hpar : IsParameters Y' := by
    refine ⟨fun t => hmem_m _ (v.isParameters.mem_maximalIdeal _), ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro b hb
    set x := ∑ t, b t • v.Y (E (some t)) with hx
    have hxm : x ∈ seriesMaximalIdeal σ k :=
      Ideal.sum_mem _ fun t _ => hyperplane_smul_mem _ _ (v.isParameters.mem_maximalIdeal _)
    have hlx : linearPart (π x) = 0 := by
      rw [← hLπ, hx, map_sum]
      simp only [map_smul, hLπ]
      exact hb
    have hπx2 := FormalInverseFunction.mem_sq_of_linearPart_eq_zero (hmem_m x hxm) hlx
    obtain ⟨q, hq, hqx⟩ := hsq' _ hπx2
    have hk : x - q ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, hqx, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at hk
    obtain ⟨z, hz⟩ := hk
    have hl : linearPart x = MvPowerSeries.constantCoeff z • linearPart h := by
      have h1 := congrArg linearPart hz
      rw [hyperplane_linearPart_mul _ _ hh0] at h1
      have h2 : linearPart (x - q) = linearPart x := by
        rw [← linearPartMap_apply, map_sub, linearPartMap_apply, linearPartMap_apply,
          hyperplane_linearPart_sq hq, sub_zero]
      rw [h2] at h1
      exact h1.symm
    set z0 := MvPowerSeries.constantCoeff z
    have hlx' : linearPart x = ∑ t, b t • linearPart (v.Y (E (some t))) := by
      rw [hx, ← linearPartMap_apply, map_sum]
      simp only [map_smul, linearPartMap_apply]
    let γ : σ → k := fun s => Option.elim (E.symm s) 0 b - z0 * α s
    have hγ : ∑ s, γ s • linearPart (v.Y s) = 0 := by
      have e1 : ∑ s, γ s • linearPart (v.Y s) = ∑ s, Option.elim (E.symm s) 0 b •
          linearPart (v.Y s) - z0 • ∑ s, α s • linearPart (v.Y s) := by
        simp only [γ, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      have e2 : ∑ s, Option.elim (E.symm s) 0 b • linearPart (v.Y s) =
          ∑ t, b t • linearPart (v.Y (E (some t))) := by
        rw [hyperplane_sum_split E]
        simp
      rw [e1, e2, ← hα, ← hlx', hl, sub_self]
    have hγ0 := Fintype.linearIndependent_iff.1 v.isParameters.linearIndependent γ hγ
    have hz0 : z0 = 0 := by
      have := hγ0 j
      simp only [γ, hEsymm, Option.elim_none, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hαj
    intro t
    have := hγ0 (E (some t))
    simp only [γ, Equiv.symm_apply_apply, Option.elim_some, hz0, zero_mul, sub_zero] at this
    exact this
  have hW0 : 0 ≤ W := v.nonneg j
  let v' : Centre τ k := ⟨Y', w', hpar, fun t => le_max_of_le_right (by linarith)⟩
  have hm'I : ∀ y ∈ seriesMaximalIdeal τ k, y ∈ v'.ideal (W / 2) := by
    intro y hy
    obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Y').1 hpar
    rw [v'.mem_ideal_iff hφ]
    intro b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      have hu : IsUnit (φ y) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact isUnit_iff_ne_zero.2 hb
      have hu' := hu.map φ.symm
      rw [AlgEquiv.symm_apply_apply, MvPowerSeries.isUnit_iff_constantCoeff,
        mem_seriesMaximalIdeal.1 hy] at hu'
      exact not_isUnit_zero hu'
    obtain ⟨t, ht⟩ : ∃ t, b t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb0 (Finsupp.ext hcon)
    have h1 : W / 2 ≤ v'.w t := le_max_right _ _
    have h2 : v'.w t ≤ (b t : ℝ) * v'.w t :=
      le_mul_of_one_le_left (v'.nonneg t) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht)
    have h3 : (b t : ℝ) * v'.w t ≤ exponentWeight v'.w b :=
      Finset.single_le_sum (f := fun s => (b s : ℝ) * v'.w s)
        (fun s _ => mul_nonneg (Nat.cast_nonneg _) (v'.nonneg s)) (Finset.mem_univ t)
    linarith
  have hm'2 : ∀ y ∈ seriesMaximalIdeal τ k ^ 2, y ∈ v'.ideal W := by
    intro y hy
    rw [pow_two] at hy
    have := (Ideal.mul_mono (fun y hy => hm'I y hy) (fun y hy => hm'I y hy)) hy
    have h2 := v'.ideal_mul_le (W / 2) (W / 2) this
    rwa [add_halves] at h2
  have hYoff : ∀ t, π (v.Y (E (some t))) ∈ v'.ideal (v.w (E (some t))) := fun t =>
    v'.ideal_antitone (le_max_left _ _) (v'.Y_mem_ideal t)
  have hYj : π (v.Y j) ∈ v'.ideal W := by
    set Q := h - ∑ s, α s • v.Y s with hQ
    have hQ0 : MvPowerSeries.constantCoeff Q = 0 := by
      rw [hQ, map_sub, hh0, zero_sub, neg_eq_zero, map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [MvPowerSeries.smul_eq_C_mul, map_mul,
        mem_seriesMaximalIdeal.1 (v.isParameters.mem_maximalIdeal s), mul_zero]
    have hQl : linearPart Q = 0 := by
      rw [hQ, ← linearPartMap_apply, map_sub, map_sum]
      simp only [map_smul, linearPartMap_apply]
      rw [← hα, sub_self]
    have hQm := FormalInverseFunction.mem_sq_of_linearPart_eq_zero (mem_seriesMaximalIdeal.2 hQ0) hQl
    have hπQ := hm'2 _ (hsqm _ hQm)
    have hπh : π h = 0 := by
      have : h ∈ RingHom.ker π := by
        rw [hker]
        exact Ideal.mem_span_singleton_self h
      exact this
    have h0 : ∑ s, α s • π (v.Y s) + π Q = 0 := by
      rw [← hπh, hQ, map_sub, map_sum]
      simp only [map_smul]
      abel
    rw [hyperplane_sum_split E, hEn] at h0
    have e1 : α j • π (v.Y j) = -(∑ t, α (E (some t)) • π (v.Y (E (some t)))) - π Q := by
      calc α j • π (v.Y j) = (α j • π (v.Y j) + ∑ t, α (E (some t)) • π (v.Y (E (some t))) +
            π Q) - ∑ t, α (E (some t)) • π (v.Y (E (some t))) - π Q := by abel
        _ = _ := by rw [h0]; abel
    have hrest : ∑ t, α (E (some t)) • π (v.Y (E (some t))) ∈ v'.ideal W := by
      refine Ideal.sum_mem _ fun t _ => ?_
      by_cases hα0 : α (E (some t)) = 0
      · rw [hα0, zero_smul]
        exact Ideal.zero_mem _
      · exact hyperplane_smul_mem _ _ (v'.ideal_antitone (hjmin' _ hα0) (hYoff t))
    have h1 : α j • π (v.Y j) ∈ v'.ideal W := by
      rw [e1]
      exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 hrest) hπQ
    have h2 := hyperplane_smul_mem _ (α j)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hαj, one_smul] at h2
  have hπY : ∀ s, π (v.Y s) ∈ v'.ideal (v.w s) := by
    intro s
    obtain ⟨o, rfl⟩ := E.surjective s
    rcases o with _ | t
    · rw [hEn]
      exact hYj
    · exact hYoff t
  have hπI : ∀ a, (v.ideal a).map π.toRingHom ≤ v'.ideal a := by
    intro a
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have : π.toRingHom (familyMonomial v.Y b) = ∏ s, π (v.Y s) ^ b s := by
      simp [familyMonomial, map_prod, map_pow]
    rw [SetLike.mem_coe, this]
    exact v'.ideal_antitone hb (hyperplane_prod_mem v' _ v.w hπY b)
  have hadm' : (F.map π.toRingHom).Admissible (fun i => π (c i)) v' := by
    refine ⟨fun t => max_le (hadm.1 _) (by linarith [hadm.1 j]), fun i l hl1 hl => ?_⟩
    have h1 := hadm.2 i l hl1 hl
    simp only [map_f, map_deg]
    rw [show π (c i) = π.toRingHom (c i) from rfl, ← Polynomial.map_taylor, Polynomial.coeff_map]
    exact hπI l (Ideal.mem_map_of_mem _ h1)
  refine ⟨v', hadm', ?_⟩
  rcases hW0.lt_or_eq with hWpos | hWz
  · left
    exact hyperplane_psi_lt g hg hσ j E hEn v.w v.nonneg hWpos
  · right
    have hw'eq : ∀ t, w' t = v.w (E (some t)) := fun t =>
      max_eq_left (by rw [← hWz, zero_div]; exact v.nonneg _)
    refine ⟨?_, fun a => le_antisymm ?_ (hπI a), ?_⟩
    · show g.psi w' = g.psi v.w
      rw [show w' = fun t => v.w (E (some t)) from funext hw'eq]
      exact hyperplane_psi_drop g hσ E v.w v.nonneg (by rw [hEn]; exact hWz.symm)
    · rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      let b' : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => Option.elim (E.symm s) 0 b
      have hb's : ∀ t, b' (E (some t)) = b t := fun t => by simp [b']
      have hb'j : b' (E none) = 0 := by simp [b']
      have hmono : familyMonomial v'.Y b = π.toRingHom (familyMonomial v.Y b') := by
        simp only [familyMonomial, map_prod, map_pow]
        rw [hyperplane_prod_split E (fun s => π.toRingHom (v.Y s) ^ b' s), hb'j, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [hb's]
        rfl
      have hweight : a ≤ exponentWeight v.w b' := by
        have e1 : exponentWeight v.w b' = exponentWeight v'.w b := by
          simp only [exponentWeight]
          rw [hyperplane_sum_split E (fun s => (b' s : ℝ) * v.w s), hb'j, Nat.cast_zero, zero_mul,
            zero_add]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hb's]
          show (b t : ℝ) * v.w (E (some t)) = (b t : ℝ) * w' t
          rw [hw'eq]
        rw [e1]
        exact hb
      rw [SetLike.mem_coe, hmono]
      exact Ideal.mem_map_of_mem _ (v.familyMonomial_mem_ideal hweight)
    · have hplus : ∀ s : v.plusIndices, (s : σ) ≠ j := fun s hs => by
        have h1 : 0 < v.w s := s.2
        rw [hs, ← hW, ← hWz] at h1
        exact lt_irrefl 0 h1
      have hfun : (Option.elim' (linearPart h) fun s : v.plusIndices => linearPart (v.Y s)) =
          fun o => Option.casesOn' o (linearPart h) fun s : v.plusIndices => linearPart (v.Y s) := by
        funext o
        cases o <;> rfl
      rw [hfun, linearIndependent_option']
      refine ⟨v.isParameters.linearIndependent.comp _ Subtype.val_injective, fun hmem => ?_⟩
      obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
      have h1 := congrArg (fun x => B.repr x j) hβ
      simp only [map_sum, map_smul, ← hB, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h1
      rw [Finset.sum_eq_zero fun s _ => by rw [if_neg (hplus s), mul_zero]] at h1
      exact hαj (by rw [hα_def]; exact h1.symm)

end MonicSystem

end LargeCharacteristic

end
