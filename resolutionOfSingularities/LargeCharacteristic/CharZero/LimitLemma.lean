import LargeCharacteristic.LimitLemma.TheoremL
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.LimitLemmaTransfer
import LargeCharacteristic.CharZero.LimitLemmaSpread
import LargeCharacteristic.CharZero.LimitLemmaSystem
import LargeCharacteristic.CharZero.LimitLemmaLevels
import LargeCharacteristic.CharZero.LimitLemmaExtract

noncomputable section

universe u

open MvPowerSeries LargeCharacteristic.LimitLemma
open scoped ENNReal

namespace LargeCharacteristic.CharZero

private theorem limitLemma_le_of_pow_mem {n : ℕ} {L : Type*} [Field L] (V : Centre (Fin n) L) {a : ℝ}
    {i : Fin n} {c : ℕ} (h : V.Y i ^ c ∈ V.ideal a) : a ≤ c * V.w i := by
  classical
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters V.isParameters
  have h1 := (V.mem_ideal_iff hφ a _).mp h (Finsupp.single i c) (by
    rw [map_pow, hφ i, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same]
    exact one_ne_zero)
  have h2 : exponentWeight V.w (Finsupp.single i c) = c * V.w i := by
    unfold exponentWeight
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h2] at h1
  exact h1

theorem limitLemma {m : ℕ} (g : Gauge (m + 1)) (hg : GoodLarge g) (S : Setting.{u} 0 (m + 1))
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0)
    (hw : ∀ i, 0 < S.centre.w i) (a₀ : ℝ) :
    ∃ (V : Centre (Fin (m + 1)) S.k) (β : Fin (m + 1) → ℝ),
      (∀ i, 0 ≤ β i ∧ V.Y i ∈ S.Fbar (β i)) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ a₀ → S.Fbar a ≤ V.ideal a) ∧
      (∀ i, 0 < V.w i ∧ V.w i ≤ S.maxWeight) ∧
      g.psi V.w ≤ g.psi S.centre.w -
        gaugeKappa (m + 1) * g.c (Fin.last m) * (∑ i, S.centre.w i - ∑ i, β i) := by
  classical
  haveI : CharZero S.k := CharP.charP_to_charZero S.k
  obtain ⟨C, hCw, hFbar⟩ := limitLemmaSetting_transport S hK hxi
  have hwC : ∀ i, 0 < C.w i := fun i => hCw ▸ hw i
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min C.w
  set wmin := C.w i₀ with hwmindef
  have hwmin : 0 < wmin := hwC i₀
  set wmax := S.maxWeight with hwmax
  have hsupC : (⨆ i, C.w i) = wmax := by rw [hwmax, Setting.maxWeight, hCw]
  have hwle : ∀ i, C.w i ≤ wmax := fun i => by
    rw [← hsupC]; exact le_ciSup (Set.finite_range _).bddAbove i
  set A := max a₀ wmax with hAdef
  have hA0 : 0 ≤ A := le_max_of_le_right ((hwC 0).le.trans (hwle 0))
  obtain ⟨Lev, hLevB, hLev⟩ := limitLemmaLevels_exists C.w hwC A
  have hLevB' : ∀ b ∈ Lev, 0 ≤ b ∧ b ≤ A + wmax := fun b hb => by
    have := hLevB b hb; rw [hsupC] at this; exact this

  set M : ℕ := ⌈(A + wmax) / wmin⌉₊ + 2 with hMdef
  have hM2 : 2 ≤ M := by omega
  have hM0 : 0 < M := by omega
  have hMw : A + wmax ≤ M * wmin := by
    have h1 : (A + wmax) / wmin ≤ M := by
      rw [hMdef]; push_cast; linarith [Nat.le_ceil ((A + wmax) / wmin)]
    rwa [div_le_iff₀ hwmin] at h1
  have hMC : ∀ i, A + wmax ≤ M * C.w i := fun i =>
    hMw.trans (mul_le_mul_of_nonneg_left (hi₀ i) (Nat.cast_nonneg M))
  have hMLev : ∀ a ∈ Lev, ∀ i, a ≤ M * C.w i := fun a ha i => (hLevB' a ha).2.trans (hMC i)
  set ε : ℝ := wmin / M with hεdef
  have hεpos : 0 < ε := div_pos hwmin (by exact_mod_cast hM0)
  set M₂ : ℕ := ⌈(A + wmax) / ε⌉₊ + M + 2 with hM₂def
  have hMM : M ≤ M₂ := by omega
  have hM₂2 : 2 ≤ M₂ := by omega
  have hM₂0 : 0 < M₂ := by omega
  have hM₂w : A + wmax ≤ M₂ * ε := by
    have h1 : (A + wmax) / ε ≤ M₂ := by
      rw [hM₂def]; push_cast; linarith [Nat.le_ceil ((A + wmax) / ε)]
    rwa [div_le_iff₀ hεpos] at h1

  obtain ⟨D, hD, ρ, s, r, u, hs, hkspan, hF⟩ := limitLemmaSpread C Lev hM2 hMLev

  let Θ0 := (Fin (m + 1) → Lev) × (Lev → Finset (limitLemmaCount_exps (Fin (m + 1)) M₂))
  let Adm : Θ0 → Prop := fun θ => ∃ b : Fin (m + 1) → ℝ, (∀ i, ε ≤ b i ∧ b i ≤ wmax) ∧
    (∀ a : Lev, ∀ γ ∈ θ.2 a, (a : ℝ) ≤ exponentWeight b γ.1) ∧
    g.psi b ≤ g.psi C.w - gaugeKappa (m + 1) * g.c (Fin.last m) *
      (∑ i, C.w i - ∑ i, ((θ.1 i : Lev) : ℝ))
  let Θ := {θ : Θ0 // Adm θ}
  let u' : (Σ a : Lev, Fin (r a)) → limitLemmaCount_exps (Fin (m + 1)) M → MvPolynomial D ℤ :=
    fun q => u q.1 q.2
  let Gf : Θ → Lev → Finset (Fin (m + 1) →₀ ℕ) := fun θ a =>
    (θ.1.2 a).map (Function.Embedding.subtype _)
  let Af : Lev → Set (Σ a : Lev, Fin (r a)) := fun a => {q | q.1 = a}
  let Bf : Θ → Fin (m + 1) → Set (Σ a : Lev, Fin (r a)) := fun θ i => {q | q.1 = θ.1.1 i}
  have hsys : ∀ θ : Θ, ∃ (V : Type) (_ : Finite V) (E : Set (MvPolynomial V (MvPolynomial D ℤ))),
      ∀ (L : Type u) [Field L] (ρL : MvPolynomial D ℤ →+* L),
        (∃ z : V → L, ∀ e ∈ E, MvPolynomial.eval₂ ρL z e = 0) ↔
          ∃ T : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) L,
            limitLemmaSystem_conditions M M₂ u' (Gf θ) Af (Bf θ) ρL T :=
    fun θ => limitLemmaSystem_exists M M₂ hM0 hMM hM₂2 u' (Gf θ) Af (Bf θ)
  choose Vv hVfin E hE using hsys
  haveI : ∀ θ, Finite (Vv θ) := hVfin

  have hsub : ∀ {L : Type u} [Field L] (V : Centre (Fin (m + 1)) L) (θ : Θ) (a : Lev),
      (∀ γ : limitLemmaCount_exps (Fin (m + 1)) M₂, (a : ℝ) ≤ exponentWeight V.w γ.1 → γ ∈ θ.1.2 a) →
      V.ideal a ≤ limitLemmaSystem_ideal V.Y (Gf θ a) M₂ := by
    intro L _ V θ a hG
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    by_cases hγM : γ ∈ limitLemmaCount_exps (Fin (m + 1)) M₂
    · apply Ideal.mem_sup_left
      apply Ideal.subset_span
      refine ⟨γ, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨⟨γ, hγM⟩, hG ⟨γ, hγM⟩ hγ, rfl⟩
    · apply Ideal.mem_sup_right
      exact limitLemmaSpread_prod_mem_pow V.isParameters.mem_maximalIdeal
        (by rw [limitLemmaCount_mem_exps] at hγM; omega)
  obtain ⟨p₀, hp₀⟩ := hg
  obtain ⟨θ, z, hz⟩ := limitLemmaTransfer ρ hs (fun θ => E θ) p₀ (by
    intro p F _ _ _ hp hpp ρF hker hsF
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨CF, hCFw, hFspan⟩ := hF p F ρF hker hsF
    have hwF : ∀ i, 0 < (limitLemmaSetting_mk (p := p) F CF).centre.w i := fun i => by
      show 0 < CF.w i
      rw [hCFw]
      exact hwC i
    obtain ⟨V, hVdom, hVmax, hVpsi⟩ :=
      LimitLemma.limitLemma g (limitLemmaSetting_mk (p := p) F CF) (hp₀ p hpp).1 hwF
    have hmaxF : (limitLemmaSetting_mk (p := p) F CF).maxWeight = wmax := by
      show (⨆ i, CF.w i) = wmax
      rw [hCFw, hsupC]
    have hLevF : ∀ a : ℝ, 0 ≤ a → a ≤ (limitLemmaSetting_mk (p := p) F CF).maxWeight →
        ∃ b ∈ Lev, a ≤ b ∧ ∀ γ : Fin (m + 1) →₀ ℕ,
          (a ≤ exponentWeight (limitLemmaSetting_mk (p := p) F CF).centre.w γ ↔
            b ≤ exponentWeight (limitLemmaSetting_mk (p := p) F CF).centre.w γ) := by
      intro a ha haw
      rw [hmaxF] at haw
      have h1 := hLev a ha (haw.trans (le_max_right _ _))
      show ∃ b ∈ Lev, a ≤ b ∧ ∀ γ : Fin (m + 1) →₀ ℕ,
        (a ≤ exponentWeight CF.w γ ↔ b ≤ exponentWeight CF.w γ)
      rw [hCFw]
      exact h1
    have hext := limitLemmaExtract_levels (limitLemmaSetting_mk (p := p) F CF) hwF Lev hLevF
      V.isParameters
    choose β hβLev hβge hβmem using hext
    have hMF : ∀ a ∈ Lev, ∀ i, a ≤ M * CF.w i := fun a ha i => by rw [hCFw]; exact hMLev a ha i
    have hVε : ∀ i, ε ≤ V.w i := by
      intro i
      have h1 : V.Y i ^ M ∈ (limitLemmaSetting_mk (p := p) F CF).Fbar wmin := by
        apply limitLemmaSetting_pow_le_Fbar CF hM0 (fun j => ?_)
          (Ideal.pow_mem_pow (V.isParameters.mem_maximalIdeal i) M)
        rw [hCFw]
        calc wmin ≤ C.w j := hi₀ j
          _ = 1 * C.w j := (one_mul _).symm
          _ ≤ M * C.w j := mul_le_mul_of_nonneg_right (by exact_mod_cast hM0) (hwC j).le
      have h2 := limitLemma_le_of_pow_mem V (hVdom wmin hwmin.le h1)
      rw [hεdef, div_le_iff₀ (by exact_mod_cast hM0)]
      linarith
    let G : Lev → Finset (limitLemmaCount_exps (Fin (m + 1)) M₂) := fun a =>
      Finset.univ.filter fun γ => (a : ℝ) ≤ exponentWeight V.w γ.1
    have hκ : 0 ≤ gaugeKappa (m + 1) * g.c (Fin.last m) :=
      mul_nonneg (gaugeKappa_pos _).le (g.pos _).le
    have hadm : Adm (fun i => ⟨β i, hβLev i⟩, G) := by
      refine ⟨V.w, fun i => ⟨hVε i, (hVmax i).trans hmaxF.le⟩,
        fun a γ hγ => (Finset.mem_filter.mp hγ).2, ?_⟩
      have hdef : ∑ i, C.w i - ∑ i, β i ≤ (limitLemmaSetting_mk (p := p) F CF).defect V.Y := by
        unfold Setting.defect
        have h1 : ∑ i, ((limitLemmaSetting_mk (p := p) F CF).ubar (V.Y i)).toReal ≤ ∑ i, β i :=
          Finset.sum_le_sum fun i _ => hβge i
        show ∑ i, C.w i - ∑ i, β i ≤ ∑ i, CF.w i - _
        rw [hCFw]
        linarith
      have h2 := mul_le_mul_of_nonneg_left hdef hκ
      have hpsiw : g.psi (limitLemmaSetting_mk (p := p) F CF).centre.w = g.psi C.w := by
        show g.psi CF.w = _
        rw [hCFw]
      show g.psi V.w ≤ g.psi C.w - gaugeKappa (m + 1) * g.c (Fin.last m) *
        (∑ i, C.w i - ∑ i, β i)
      linarith [hVpsi, hpsiw]
    let θ : Θ := ⟨(fun i => ⟨β i, hβLev i⟩, G), hadm⟩
    have hsubF : ∀ a : Lev, V.ideal a ≤ limitLemmaSystem_ideal V.Y (Gf θ a) M₂ := fun a =>
      hsub V θ a fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩
    have hcond : limitLemmaSystem_conditions M M₂ u' (Gf θ) Af (Bf θ) ρF V.Y := by
      refine ⟨V.isParameters, ?_, ?_, ?_⟩
      · rintro j ⟨a, l⟩ hq
        change a = j at hq
        subst hq
        apply hsubF a
        apply hVdom a (hLevB' a a.2).1
        rw [limitLemmaSetting_mem_Fbar_iff CF hM0 (hMF a a.2), limitLemmaCount_trunc_lift, ← hFspan a]
        exact Submodule.subset_span ⟨l, rfl⟩
      · intro j
        calc seriesMaximalIdeal (Fin (m + 1)) F ^ M ≤ (limitLemmaSetting_mk (p := p) F CF).Fbar j :=
              limitLemmaSetting_pow_le_Fbar CF hM0 (hMF j j.2)
          _ ≤ V.ideal j := hVdom j (hLevB' j j.2).1
          _ ≤ _ := hsubF j
      · intro i
        have h1 : limitLemmaCount_trunc F M (V.Y i) ∈
            Submodule.span F (Set.range fun l γ => ρF (u ⟨β i, hβLev i⟩ l γ)) := by
          rw [hFspan]
          exact ⟨V.Y i, hβmem i, rfl⟩
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨l, rfl⟩
        exact ⟨⟨⟨β i, hβLev i⟩, l⟩, rfl, rfl⟩
    obtain ⟨zF, hzF⟩ := (hE θ F ρF).mpr ⟨V.Y, hcond⟩
    exact ⟨θ, zF, hzF⟩)
  obtain ⟨T, hTpar, hT1, hT2, hT3⟩ := (hE θ S.k ρ).mp ⟨z, hz⟩
  obtain ⟨b, hb1, hb2, hb3⟩ := θ.2
  let V : Centre (Fin (m + 1)) S.k := ⟨T, b, hTpar, fun i => hεpos.le.trans (hb1 i).1⟩
  have hIdeal : ∀ a : Lev, limitLemmaSystem_ideal T (Gf θ a) M₂ ≤ V.ideal a := by
    intro a
    apply sup_le
    · rw [Ideal.span_le]
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hγ)
      exact V.familyMonomial_mem_ideal (hb2 a x hx)
    · apply limitLemmaCount_pow_le_ideal V hM₂0
      intro i
      calc (a : ℝ) ≤ A + wmax := (hLevB' a a.2).2
        _ ≤ M₂ * ε := hM₂w
        _ ≤ M₂ * V.w i := mul_le_mul_of_nonneg_left (hb1 i).1 (Nat.cast_nonneg _)
  have hFbarLev : ∀ a : Lev, (limitLemmaSetting_mk (p := 0) S.k C).Fbar a ≤ V.ideal a := by
    intro a f hf
    have htr : limitLemmaCount_trunc S.k M f ∈
        Submodule.span S.k (Set.range fun l γ => ρ (u a l γ)) := by
      rw [hkspan a]
      exact ⟨f, hf, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp htr
    have hdiff : f - ∑ l, c l • limitLemmaCount_lift S.k M (fun γ => ρ (u a l γ)) ∈
        seriesMaximalIdeal (Fin (m + 1)) S.k ^ M := by
      rw [← limitLemmaCount_trunc_eq_zero_iff, map_sub, map_sum]
      simp only [map_smul, limitLemmaCount_trunc_lift]
      rw [hc, sub_self]
    have h1 : ∑ l, c l • limitLemmaCount_lift S.k M (fun γ => ρ (u a l γ)) ∈ V.ideal a := by
      refine Ideal.sum_mem _ fun l _ => ?_
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (hIdeal a (hT1 a ⟨a, l⟩ rfl))
    have h2 := Ideal.add_mem _ (hIdeal a (hT2 a hdiff)) h1
    rwa [sub_add_cancel] at h2
  refine ⟨V, fun i => ((θ.1.1 i : Lev) : ℝ), fun i => ⟨(hLevB' _ (θ.1.1 i).2).1, ?_⟩, ?_,
    fun i => ⟨hεpos.trans_le (hb1 i).1, (hb1 i).2⟩, ?_⟩
  · rw [← hFbar, limitLemmaSetting_mem_Fbar_iff C hM0 (hMLev _ (θ.1.1 i).2), ← hkspan]
    refine Submodule.span_mono ?_ (hT3 i)
    rintro _ ⟨⟨a, l⟩, hq, rfl⟩
    change a = θ.1.1 i at hq
    subst hq
    exact ⟨l, rfl⟩
  · intro a ha ha₀
    obtain ⟨b', hb'Lev, hab', hiff⟩ := hLev a ha (ha₀.trans (le_max_left _ _))
    have hCeq : C.ideal a = C.ideal b' := by
      unfold Centre.ideal
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, hiff]
    have hF1 : (limitLemmaSetting_mk (p := 0) S.k C).Fbar a =
        (limitLemmaSetting_mk (p := 0) S.k C).Fbar b' := by
      show Ideal.map _ (Ideal.comap _ (C.ideal a)) = Ideal.map _ (Ideal.comap _ (C.ideal b'))
      rw [hCeq]
    rw [← hFbar, hF1]
    exact (hFbarLev ⟨b', hb'Lev⟩).trans (V.ideal_antitone hab')
  · show g.psi b ≤ _
    rw [← hCw]
    exact hb3

end LargeCharacteristic.CharZero

end
