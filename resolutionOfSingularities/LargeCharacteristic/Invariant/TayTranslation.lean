import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.TayAdmissible

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

section TranslationHelpers

open MvPowerSeries

private theorem riTayTr_map_pow_le {α β K K' : Type*} [Fintype α] [Fintype β] [Field K] [Field K']
    (φ : MvPowerSeries α K →+* MvPowerSeries β K')
    (hm : ∀ s, constantCoeff (φ (X s)) = 0) (n : ℕ) :
    (seriesMaximalIdeal α K ^ n).map φ ≤
      Ideal.span (Set.range (X : β → MvPowerSeries β K')) ^ n := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [Ideal.map_le_iff_le_comap]
  refine (riTay_seriesMaximalIdeal_le_span (k := K)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨s, rfl⟩
  exact Ideal.mem_comap.2 (riTay_seriesMaximalIdeal_le_span (k := K') (mem_seriesMaximalIdeal.2 (hm s)))

private theorem riTayTr_hom_ext {α β K K' : Type*} [Fintype α] [Fintype β] [Field K] [Field K']
    (φ ψ : MvPowerSeries α K →+* MvPowerSeries β K')
    (hC : ∀ a, φ (C a) = ψ (C a)) (hX : ∀ s, φ (X s) = ψ (X s))
    (hm : ∀ s, constantCoeff (φ (X s)) = 0) : φ = ψ := by
  have hy : ∀ s, φ (X s) ∈ Ideal.span (Set.range (X : β → MvPowerSeries β K')) := fun s =>
    riTay_seriesMaximalIdeal_le_span (k := K') (mem_seriesMaximalIdeal.2 (hm s))
  refine (substitution_existsUnique (φ.comp C) _ (fun s => φ (X s)) hy).unique
    ⟨rfl, fun s => rfl, riTayTr_map_pow_le φ hm⟩
    ⟨RingHom.ext fun a => (hC a).symm, fun s => (hX s).symm,
      riTayTr_map_pow_le ψ fun s => by rw [← hX]; exact hm s⟩

private theorem riTayTr_sub_mem_pow {p : ℕ} [Fact p.Prime] {β R T : Type*} [CommRing R]
    [CommRing T] (hT : ∀ x y : T, (x - y) ^ p = x ^ p - y ^ p) {b : β → R}
    (hb : IsPGenerating p b) (J : Ideal T) (α γ : R →+* T) (h1 : ∀ x, α x - γ x ∈ J)
    (hbi : ∀ i, α (b i) = γ (b i)) : ∀ (m : ℕ) (x : R), α x - γ x ∈ J ^ m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h1 x
    obtain ⟨a, -, rfl⟩ := hb x
    have hmon : ∀ μ : β →₀ ℕ, γ (PBasis.monomial b μ) = α (PBasis.monomial b μ) := fun μ => by
      simp only [PBasis.monomial, Finsupp.prod, map_prod, map_pow, hbi]
    have e : α (PBasis.combination p b a) - γ (PBasis.combination p b a) =
        a.sum fun μ c => (α c - γ c) ^ p * α (PBasis.monomial b μ) := by
      unfold PBasis.combination
      simp only [Finsupp.sum, map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hmon, hT, sub_mul]
    rw [e]
    refine Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_right _ _ ?_
    have h := Ideal.pow_mem_pow (ih (a μ)) p
    rw [← pow_mul] at h
    exact Ideal.pow_le_pow_right (by nlinarith) h

private theorem riTayTr_hasSubst_pow {κ γ K : Type*} [Finite κ] [Field K] (t₀ : γ) (ν : κ → ℕ)
    (hν : ∀ i, 1 ≤ ν i) : HasSubst (fun i => (X t₀ : MvPowerSeries γ K) ^ ν i) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [map_pow, constantCoeff_X, zero_pow (by have := hν i; omega)]

private theorem riTayTr_coeff_subst_pow {κ γ K : Type*} [Finite κ] [Field K] [DecidableEq γ]
    (t₀ : γ) (ν : κ → ℕ) (hν : ∀ i, 1 ≤ ν i) (f : MvPowerSeries κ K) {d : γ →₀ ℕ}
    (hd : ∀ n, d ≠ Finsupp.single t₀ n) :
    coeff d (subst (fun i => (X t₀ : MvPowerSeries γ K) ^ ν i) f) = 0 := by
  rw [coeff_subst (riTayTr_hasSubst_pow t₀ ν hν)]
  refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
  have hprod : (m.prod fun i n => ((X t₀ : MvPowerSeries γ K) ^ ν i) ^ n) =
      X t₀ ^ (m.sum fun i n => ν i * n) := by
    simp only [Finsupp.prod, Finsupp.sum, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [hprod, coeff_X_pow, if_neg (hd _), smul_zero]

private theorem riTayTr_coeff_red {n : ℕ} {γ K : Type*} [Field K] [DecidableEq γ] (t₀ : γ)
    (h : MvPowerSeries (Fin (n + 1)) K) (m : ℕ) :
    coeff (Finsupp.single t₀ m)
      (subst (fun j : Fin (n + 1) => if j = Fin.last n then (X t₀ : MvPowerSeries γ K) else 0) h) =
      coeff (Finsupp.single (Fin.last n) m) h := by
  have hR : HasSubst
      (fun j : Fin (n + 1) => if j = Fin.last n then (X t₀ : MvPowerSeries γ K) else 0) :=
    hasSubst_of_constantCoeff_zero fun j => by split_ifs <;> simp
  rw [coeff_subst hR, finsum_eq_single _ (Finsupp.single (Fin.last n) m)]
  · rw [Finsupp.prod_single_index (by simp), if_pos rfl, coeff_X_pow, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro d hd
    by_cases hj : ∃ j, j ≠ Fin.last n ∧ d j ≠ 0
    · obtain ⟨j, hj, hdj⟩ := hj
      have hz : (d.prod fun i e =>
          (if i = Fin.last n then (X t₀ : MvPowerSeries γ K) else 0) ^ e) = 0 := by
        apply Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.2 hdj)
        simp only [if_neg hj, zero_pow hdj]
      rw [hz, map_zero, smul_zero]
    · push Not at hj
      have hd' : d = Finsupp.single (Fin.last n) (d (Fin.last n)) := by
        ext j
        by_cases hjl : j = Fin.last n
        · subst hjl; simp
        · simp [Ne.symm hjl, hj j hjl]
      have hne : d (Fin.last n) ≠ m := fun h' => hd (by rw [hd', h'])
      rw [hd', Finsupp.prod_single_index (by simp), if_pos rfl, coeff_X_pow,
        if_neg (fun h' => hne (Finsupp.single_injective t₀ h').symm), smul_zero]

private theorem riTayTr_exists_nu {κ γ K : Type*} [Fintype κ] [Field K] [DecidableEq γ] (t₀ : γ)
    {f : MvPowerSeries κ K} (hf : f ≠ 0) :
    ∃ ν : κ → ℕ, ∃ _ : ∀ i, 1 ≤ ν i,
      subst (fun i => (X t₀ : MvPowerSeries γ K) ^ ν i) f ≠ 0 := by
  classical
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let cs : κ → Fin (Fintype.card κ + 1) := fun i => (eκ i).castSucc
  have hcs : ∀ i, cs i ≠ Fin.last _ := fun i => Fin.castSucc_ne_last _
  have hXc : HasSubst (fun i => (X (cs i) : MvPowerSeries (Fin (Fintype.card κ + 1)) K)) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  let back : Fin (Fintype.card κ + 1) → MvPowerSeries κ K := fun j =>
    if h : j = Fin.last _ then 0 else X (eκ.symm (j.castPred h))
  have hback : HasSubst back := hasSubst_of_constantCoeff_zero fun j => by
    simp only [back]; split_ifs <;> simp
  have hG : subst (fun i => (X (cs i) : MvPowerSeries (Fin (Fintype.card κ + 1)) K)) f ≠ 0 := by
    intro h0
    apply hf
    have h1 := congrArg (subst back) h0
    rw [subst_comp_subst_apply hXc hback] at h1
    have h2 : (fun i => subst back (X (cs i) : MvPowerSeries (Fin (Fintype.card κ + 1)) K)) = X := by
      funext i
      rw [subst_X hback]
      simp [back, hcs i, cs]
    have hz : subst back (0 : MvPowerSeries (Fin (Fintype.card κ + 1)) K) = 0 := by
      rw [← substAlgHom_apply hback, map_zero]
    rw [h2, subst_self, hz] at h1
    exact h1
  obtain ⟨a, ha, m, hm⟩ := powerSeries_exists_subst_pow_ne_zero _ hG
  refine ⟨fun i => a (cs i), fun i => ha _, fun h0 => hm ?_⟩
  have hA : HasSubst (fun i : Fin (Fintype.card κ + 1) =>
      if i = Fin.last _ then (X i : MvPowerSeries (Fin (Fintype.card κ + 1)) K)
        else X i + X (Fin.last _) ^ a i) := hasSubst_of_constantCoeff_zero fun i => by
    have := ha i
    split_ifs <;> simp [zero_pow (show a i ≠ 0 by omega)]
  have hR : HasSubst (fun j : Fin (Fintype.card κ + 1) =>
      if j = Fin.last _ then (X t₀ : MvPowerSeries γ K) else 0) :=
    hasSubst_of_constantCoeff_zero fun j => by split_ifs <;> simp
  have h0' : subst (fun i => (X t₀ : MvPowerSeries γ K) ^ a (cs i)) f = 0 := h0
  rw [← riTayTr_coeff_red t₀ _ m, subst_comp_subst_apply hXc hA]
  have h4 : (fun s => subst (fun i : Fin (Fintype.card κ + 1) =>
      if i = Fin.last _ then (X i : MvPowerSeries (Fin (Fintype.card κ + 1)) K)
        else X i + X (Fin.last _) ^ a i) (X (cs s) : MvPowerSeries (Fin (Fintype.card κ + 1)) K)) =
      fun s => (X (cs s) + X (Fin.last _) ^ a (cs s) :
        MvPowerSeries (Fin (Fintype.card κ + 1)) K) := by
    funext s
    rw [subst_X hA, if_neg (hcs s)]
  rw [h4]
  have hB : HasSubst (fun s => (X (cs s) + X (Fin.last _) ^ a (cs s) :
      MvPowerSeries (Fin (Fintype.card κ + 1)) K)) := hasSubst_of_constantCoeff_zero fun s => by
    have := ha (cs s)
    simp [zero_pow (show a (cs s) ≠ 0 by omega)]
  rw [subst_comp_subst_apply hB hR]
  have h3 : (fun s => subst (fun j : Fin (Fintype.card κ + 1) =>
      if j = Fin.last _ then (X t₀ : MvPowerSeries γ K) else 0)
      (X (cs s) + X (Fin.last _) ^ a (cs s) : MvPowerSeries (Fin (Fintype.card κ + 1)) K)) =
      fun s => (X t₀ : MvPowerSeries γ K) ^ a (cs s) := by
    funext s
    rw [subst_add hR, subst_pow hR, subst_X hR, subst_X hR, if_neg (hcs s), if_pos rfl, zero_add]
  rw [h3, h0', map_zero]

private theorem riTayTr_exists_ringEquiv {γ K : Type*} [Fintype γ] [Field K]
    (T : K →+* MvPowerSeries γ K) (hT : ∀ a, constantCoeff (T a) = a)
    (y : γ → MvPowerSeries γ K) (hy : ∀ v, constantCoeff (y v) = 0)
    (hlin : LinearIndependent K fun v => linearPart (y v)) :
    ∃ Φ : MvPowerSeries γ K ≃+* MvPowerSeries γ K, (∀ a, Φ (C a) = T a) ∧ ∀ v, Φ (X v) = y v := by
  have hy' : ∀ v, y v ∈ Ideal.span (Set.range (X : γ → MvPowerSeries γ K)) := fun v =>
    riTay_seriesMaximalIdeal_le_span (k := K) (mem_seriesMaximalIdeal.2 (hy v))
  obtain ⟨Φ₀, ⟨hC, hX, hN⟩, -⟩ := substitution_existsUnique T _ y hy'
  have hJ : Ideal.span (Set.range (X : γ → MvPowerSeries γ K)) ≤ seriesMaximalIdeal γ K := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact X_mem_seriesMaximalIdeal s
  have hm : ∀ g ∈ seriesMaximalIdeal γ K, Φ₀ g ∈ seriesMaximalIdeal γ K := fun g hg => by
    have h1 := hN 1 (Ideal.mem_map_of_mem Φ₀ (by rwa [pow_one]))
    rw [pow_one] at h1
    exact hJ h1
  have hbij : Function.Bijective Φ₀ := by
    refine substitution_bijective_of_linearIndependent Φ₀ hm ?_ ?_
    · have h1 : (fun c : K => constantCoeff (Φ₀ (C c))) = id := by
        funext c
        rw [← RingHom.comp_apply Φ₀ C, hC, hT]
        rfl
      rw [h1]
      exact Function.bijective_id
    · simpa only [hX] using hlin
  exact ⟨RingEquiv.ofBijective Φ₀ hbij, fun a => by
    rw [RingEquiv.ofBijective_apply, ← RingHom.comp_apply Φ₀ C, hC], fun v => by
    rw [RingEquiv.ofBijective_apply, hX]⟩

private theorem riTayTr_linearIndependent {γ K : Type*} [Fintype γ] [Field K]
    (h : γ → MvPowerSeries (Option γ) K)
    (hh : ∀ w w', coeff (Finsupp.single (some w') 1) (h w) = 0) :
    LinearIndependent K fun v : Option γ =>
      linearPart (Option.elim v (X none) fun w => X (some w) + h w) := by
  classical
  have hXc : ∀ t t' : Option γ,
      coeff (Finsupp.single t 1) (X t' : MvPowerSeries (Option γ) K) = if t = t' then 1 else 0 := by
    intro t t'
    rw [coeff_X]
    by_cases htt : t = t'
    · simp [htt]
    · rw [if_neg htt, if_neg]
      intro h'
      exact htt (Finsupp.single_left_injective one_ne_zero h')
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ t, ∑ v, c v * coeff (Finsupp.single t 1)
      (Option.elim v (X none) fun w => X (some w) + h w : MvPowerSeries (Option γ) K) = 0 := by
    intro t
    have := congrFun hc t
    simpa [Finset.sum_apply, linearPart] using this
  have hs : ∀ w', c (some w') = 0 := by
    intro w'
    have := hcoord (some w')
    simpa [Fintype.sum_option, hXc, hh, map_add] using this
  have hn : c none = 0 := by
    have := hcoord none
    simpa [Fintype.sum_option, hXc, hs] using this
  intro v
  cases v with
  | none => exact hn
  | some w => exact hs w

private theorem riTayTr_algHom_C {α β K : Type*} [Field K]
    (φ : MvPowerSeries α K →ₐ[K] MvPowerSeries β K) (a : K) : φ (C a) = C a := by
  have h := φ.commutes a
  rwa [← MvPowerSeries.c_eq_algebraMap, ← MvPowerSeries.c_eq_algebraMap] at h

private theorem riTayTr_kill_nu [NeZero N] [Finite ι] {β σ' : Type*} {K : Type u} [Field K]
    [CharP K p] {j₃ : k →+* K} {b : β → k} {s : Set β} [Fintype s] [Fintype σ'] {e : ℕ}
    {θ₃ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K}
    (hθ : IsTayMap p j₃ b s θ₃)
    {Tr : K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hTr0 : ∀ a, constantCoeff (Tr a) = a)
    (hTrb : ∀ i : {i // i ∉ s}, Tr (j₃ (b i)) = C (j₃ (b i)))
    {π : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hπC : ∀ a, π (C a) = Tr a)
    (hπz : ∀ z, π (X (Sum.inl z)) = 0)
    (hπu : ∀ i : s, π (X (Sum.inr (Sum.inl i))) = C (j₃ (b i)) - Tr (j₃ (b i)))
    (hπs : ∀ x : σ', π (X (Sum.inr (Sum.inr x))) = X (Sum.inr x))
    (hπm : ∀ n : ℕ, (seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n).map π ≤
      seriesMaximalIdeal (Fin e ⊕ σ') K ^ n)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) + 1 ≤ N)
    {c : ι → MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} {v : Centre (ζ ⊕ (s ⊕ σ')) K}
    (hopt : (F.map θ₃).IsOptimal g c v) (t : ζ ⊕ (s ⊕ σ')) (ht : 0 < v.w t)
    (ν : Fin e ⊕ σ' → ℕ) (hν : ∀ i, 1 ≤ ν i) :
    subst (fun i => (X (none : Option (ζ ⊕ (s ⊕ σ'))) :
      MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K) ^ ν i) (π (v.Y t)) = 0 := by
  classical
  have hν0 : ∀ i, ν i ≠ 0 := fun i => by have := hν i; omega

  have hρs := riTayTr_hasSubst_pow (K := K) (none : Option (ζ ⊕ (s ⊕ σ'))) ν hν
  let ρ : MvPowerSeries (Fin e ⊕ σ') K →ₐ[K] MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K :=
    substAlgHom hρs
  have hρf : ∀ f, ρ f = subst (fun i => (X (none : Option (ζ ⊕ (s ⊕ σ'))) :
      MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K) ^ ν i) f := fun f => substAlgHom_apply hρs f
  have hρC : ∀ a, ρ (C a) = C a := fun a => riTayTr_algHom_C ρ a
  have hρX : ∀ i, ρ (X i) = X none ^ ν i := fun i => substAlgHom_X hρs i
  have hρcc : ∀ f, constantCoeff (ρ f) = constantCoeff f := by
    intro f
    have h1 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
    have h2 := constantCoeff_subst_eq_zero hρs (fun i => by
      rw [map_pow, constantCoeff_X, zero_pow (hν0 i)]) h1
    rw [← hρf, map_sub, map_sub, hρC, constantCoeff_C, sub_eq_zero] at h2
    exact h2

  have hevs : HasSubst (fun o : Option (ζ ⊕ (s ⊕ σ')) =>
      (Option.elim o (X none) fun _ => 0 : MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K)) :=
    hasSubst_of_constantCoeff_zero fun o => by cases o <;> simp
  let ev : MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K →ₐ[K] MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K :=
    substAlgHom hevs
  have hevC : ∀ a, ev (C a) = C a := fun a => riTayTr_algHom_C ev a
  have hevXn : ev (X none) = X none := substAlgHom_X hevs none
  have hevXs : ∀ w, ev (X (some w)) = 0 := fun w => substAlgHom_X hevs (some w)
  have hevρ : ρ.toRingHom = ev.toRingHom.comp ρ.toRingHom :=
    riTayTr_hom_ext _ _ (fun a => by
      show ρ (C a) = ev (ρ (C a))
      rw [hρC, hevC]) (fun i => by
      show ρ (X i) = ev (ρ (X i))
      rw [hρX, map_pow, hevXn]) (fun i => by
      show constantCoeff (ρ (X i)) = 0
      rw [hρX, map_pow, constantCoeff_X, zero_pow (hν0 i)])
  have hevρ' : ∀ f, ev (ρ f) = ρ f := fun f => (RingHom.congr_fun hevρ f).symm

  have hιC : ∀ a, extendVar (ζ ⊕ (s ⊕ σ')) K (C a) = C a := fun a =>
    riTayTr_algHom_C (extendVar (ζ ⊕ (s ⊕ σ')) K) a
  have hιX : ∀ w, extendVar (ζ ⊕ (s ⊕ σ')) K (X w) = X (some w) := fun w => by
    rw [extendVar, substAlgHom_X]

  let Trν : K →+* MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K := ρ.toRingHom.comp Tr
  have hTrν : ∀ a, constantCoeff (Trν a) = a := fun a => by
    show constantCoeff (ρ (Tr a)) = a
    rw [hρcc, hTr0]
  let hfun : ζ ⊕ (s ⊕ σ') → MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K :=
    Sum.elim (fun _ => 0) (Sum.elim (fun i : s => C (j₃ (b i)) - ρ (Tr (j₃ (b i))))
      (fun x => X none ^ ν (Sum.inr x)))
  have hd : ∀ (w' : ζ ⊕ (s ⊕ σ')) (n : ℕ),
      Finsupp.single (some w') 1 ≠ Finsupp.single (none : Option (ζ ⊕ (s ⊕ σ'))) n := by
    intro w' n h'
    have := congrArg (fun d => d (some w')) h'
    simp at this
  have hh : ∀ w w', coeff (Finsupp.single (some w') 1) (hfun w) = 0 := by
    intro w w'
    rcases w with z | i | x
    · simp [hfun]
    · show coeff _ (C (j₃ (b i)) - ρ (Tr (j₃ (b i)))) = 0
      rw [map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), hρf,
        riTayTr_coeff_subst_pow none ν hν _ (hd w'), sub_zero]
    · show coeff _ (X none ^ ν (Sum.inr x)) = 0
      rw [coeff_X_pow, if_neg (hd w' _)]
  let y : Option (ζ ⊕ (s ⊕ σ')) → MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K := fun o =>
    Option.elim o (X none) fun w => X (some w) + hfun w
  have hy0 : ∀ o, constantCoeff (y o) = 0 := by
    intro o
    rcases o with _ | w
    · simp [y]
    · rcases w with z | i | x
      · simp [y, hfun]
      · simp [y, hfun, hρcc, hTr0]
      · simp [y, hfun, hν0]
  obtain ⟨Φ, hΦC, hΦX⟩ := riTayTr_exists_ringEquiv Trν hTrν y hy0
    (riTayTr_linearIndependent hfun hh)
  have hJ : Ideal.span (Set.range (X : Option (ζ ⊕ (s ⊕ σ')) →
      MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K)) ≤ seriesMaximalIdeal _ K := by
    rw [Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    exact X_mem_seriesMaximalIdeal w
  have hΦm : ∀ f ∈ seriesMaximalIdeal (Option (ζ ⊕ (s ⊕ σ'))) K,
      Φ f ∈ seriesMaximalIdeal (Option (ζ ⊕ (s ⊕ σ'))) K := by
    intro f hf
    have h1 := riTayTr_map_pow_le Φ.toRingHom (fun w => by
      show constantCoeff (Φ (X w)) = 0
      rw [hΦX]
      exact hy0 w) 1 (Ideal.mem_map_of_mem Φ.toRingHom (by rwa [pow_one]))
    rw [pow_one] at h1
    exact hJ h1
  have hΦcc : ∀ f, constantCoeff (Φ f) = constantCoeff f := by
    intro f
    have h1 : f - C (constantCoeff f) ∈ seriesMaximalIdeal (Option (ζ ⊕ (s ⊕ σ'))) K :=
      mem_seriesMaximalIdeal.2 (by simp)
    have h2 := mem_seriesMaximalIdeal.1 (hΦm _ h1)
    rw [map_sub, map_sub, hΦC, hTrν, sub_eq_zero] at h2
    exact h2

  obtain ⟨Tk, hTk, hθC⟩ := hθ.exists_taylor
  have hCinj : Function.Injective
      (C : K →+* MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K) := fun x y h => by
    simpa using congrArg constantCoeff h
  have : CharP (MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K) p := charP_of_injective_ringHom hCinj p
  have hconst : ∀ a : k, Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C a))) =
      extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C a)) := by
    have h1 : ∀ a : k, Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C a))) -
        extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C a)) ∈ seriesMaximalIdeal _ K := fun a => by
      rw [mem_seriesMaximalIdeal, map_sub, hΦcc, sub_self]
    have hbi : ∀ i, Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C (b i)))) =
        extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (C (b i))) := by
      intro i
      rw [hθC]
      by_cases hi : i ∈ s
      · rw [hTk.apply_of_mem i hi, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add, hιC,
          hιX, map_add, hΦC, hΦX]
        show ρ (Tr (j₃ (b i))) + (X _ + (C (j₃ (b i)) - ρ (Tr (j₃ (b i))))) = C (j₃ (b i)) + X _
        ring
      · rw [hTk.apply_of_not_mem i hi, MvPowerSeries.map_C, hιC, hΦC]
        show ρ (Tr (j₃ (b i))) = C (j₃ (b i))
        rw [show Tr (j₃ (b i)) = C (j₃ (b i)) from hTrb ⟨i, hi⟩, hρC]
    have key := riTayTr_sub_mem_pow (p := p) (fun x y => by rw [sub_pow_char])
      hθ.isPBasis.isPGenerating (seriesMaximalIdeal (Option (ζ ⊕ (s ⊕ σ'))) K)
      ((Φ.toRingHom.comp (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom).comp (θ₃.comp C))
      ((extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom.comp (θ₃.comp C)) h1 hbi
    intro a
    exact sub_eq_zero.1 (FormalInverseFunction.eq_zero_of_forall_mem_pow fun n => key n a)
  have hfix : (Φ.toRingHom.comp (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom).comp θ₃ =
      (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom.comp θ₃ := by
    refine (riTayTr_hom_ext _ _ (fun a => (hconst a).symm) (fun z => ?_) (fun z => ?_)).symm
    · show extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (X z)) = Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (X z)))
      rw [hθ.apply_X, hιX, hΦX]
      show X (some (Sum.inl z)) = X (some (Sum.inl z)) + 0
      rw [add_zero]
    · show constantCoeff (extendVar (ζ ⊕ (s ⊕ σ')) K (θ₃ (X z))) = 0
      rw [hθ.apply_X, hιX, constantCoeff_X]

  have hσ₁ : Fintype.card (ζ ⊕ (s ⊕ σ')) ≤ N := by omega
  have hσ₂ : Fintype.card (Option (ζ ⊕ (s ⊕ σ'))) ≤ N := by
    rw [Fintype.card_option]
    exact hcard
  obtain ⟨v₁, -, -, hI₁, hopt₁⟩ := IsOptimal.extendVar (F.map θ₃) g hg hσ₁ hcard hopt
  obtain ⟨v₂, hopt₂, hI₂⟩ := IsOptimal.map_ringEquiv
    ((F.map θ₃).map (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom) Φ (Equiv.refl _) g hopt₁
  have hsys : ((F.map θ₃).map (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom).map Φ.toRingHom =
      (F.map θ₃).map (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom := by
    rw [map_map, map_map, map_map, hfix]
  rw [hsys] at hopt₂
  have hpe := IsOptimal.pairEquiv ((F.map θ₃).map (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom) g hg hσ₂
    hopt₁ hopt₂
  have hY₁ : extendVar (ζ ⊕ (s ⊕ σ')) K (v.Y t) ∈ v₁.ideal (v.w t) := by
    rw [hI₁]
    exact Ideal.mem_map_of_mem _ (v.Y_mem_ideal t)
  have hY₂ : Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (v.Y t)) ∈ v₁.ideal (v.w t) := by
    rw [hpe.1 (v.w t), hI₂]
    exact Ideal.mem_map_of_mem Φ.toRingHom hY₁
  rw [hI₁] at hY₂

  have hevι : (C : K →+* MvPowerSeries (Option (ζ ⊕ (s ⊕ σ'))) K).comp constantCoeff =
      ev.toRingHom.comp (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom :=
    riTayTr_hom_ext _ _ (fun a => by
      show C (constantCoeff (C a)) = ev (extendVar (ζ ⊕ (s ⊕ σ')) K (C a))
      rw [constantCoeff_C, hιC, hevC]) (fun w => by
      show C (constantCoeff (X w)) = ev (extendVar (ζ ⊕ (s ⊕ σ')) K (X w))
      rw [constantCoeff_X, map_zero, hιX, hevXs]) (fun w => by simp)
  have hker : (seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K).map (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom ≤
      RingHom.ker ev.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have h1 := RingHom.congr_fun hevι f
    rw [RingHom.comp_apply, mem_seriesMaximalIdeal.1 hf, map_zero] at h1
    exact h1.symm
  have hzero := RingHom.mem_ker.1 (hker (Ideal.map_mono (v.ideal_le_seriesMaximalIdeal ht) hY₂))

  have heq : ρ.toRingHom.comp π =
      (ev.toRingHom.comp Φ.toRingHom).comp (extendVar (ζ ⊕ (s ⊕ σ')) K).toRingHom := by
    refine riTayTr_hom_ext _ _ (fun a => ?_) (fun w => ?_) (fun w => ?_)
    · show ρ (π (C a)) = ev (Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (C a)))
      rw [hπC, hιC, hΦC]
      exact (hevρ' (Tr a)).symm
    · show ρ (π (X w)) = ev (Φ (extendVar (ζ ⊕ (s ⊕ σ')) K (X w)))
      rw [hιX, hΦX]
      rcases w with z | i | x
      · rw [hπz, map_zero]
        show 0 = ev (X (some (Sum.inl z)) + 0)
        rw [add_zero, hevXs]
      · rw [hπu]
        show ρ (C (j₃ (b i)) - Tr (j₃ (b i))) =
          ev (X (some (Sum.inr (Sum.inl i))) + (C (j₃ (b i)) - ρ (Tr (j₃ (b i)))))
        rw [map_sub, map_add, map_sub, hevXs, hρC, hevC, hevρ', zero_add]
      · rw [hπs]
        show ρ (X (Sum.inr x)) = ev (X (some (Sum.inr (Sum.inr x))) + X none ^ ν (Sum.inr x))
        rw [hρX, map_add, map_pow, hevXs, hevXn, zero_add]
    · show constantCoeff (ρ (π (X w))) = 0
      rw [hρcc]
      have h1 := hπm 1 (Ideal.mem_map_of_mem π
        (show X w ∈ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ 1 by
          rw [pow_one]
          exact X_mem_seriesMaximalIdeal w))
      rw [pow_one] at h1
      exact mem_seriesMaximalIdeal.1 h1
  rw [← hρf]
  exact (RingHom.congr_fun heq (v.Y t)).trans hzero

end TranslationHelpers

theorem riTay_translation_kills [NeZero N] [Finite ι] {β σ' : Type*} {K : Type u} [Field K]
    [CharP K p] {j₃ : k →+* K} {b : β → k} {s : Set β} [Fintype s] [Fintype σ'] {e : ℕ}
    {B' : Fin e → K} {θ₃ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K}
    (hθ : IsTayMap p j₃ b s θ₃)
    (hB : IsPBasis p (Sum.elim (fun i : {i // i ∉ s} => j₃ (b i)) B'))
    {Tr : K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hTr0 : ∀ a, MvPowerSeries.constantCoeff (Tr a) = a)
    (hTrB : ∀ i, Tr (B' i) = MvPowerSeries.C (B' i) + MvPowerSeries.X (Sum.inl i))
    (hTrb : ∀ i : {i // i ∉ s}, Tr (j₃ (b i)) = MvPowerSeries.C (j₃ (b i)))
    {π : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hπC : ∀ a, π (MvPowerSeries.C a) = Tr a)
    (hπz : ∀ z, π (MvPowerSeries.X (Sum.inl z)) = 0)
    (hπu : ∀ i : s, π (MvPowerSeries.X (Sum.inr (Sum.inl i))) =
      MvPowerSeries.C (j₃ (b i)) - Tr (j₃ (b i)))
    (hπs : ∀ x : σ', π (MvPowerSeries.X (Sum.inr (Sum.inr x))) = MvPowerSeries.X (Sum.inr x))
    (hπm : ∀ n : ℕ, (seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n).map π ≤
      seriesMaximalIdeal (Fin e ⊕ σ') K ^ n)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) + 1 ≤ N)
    {c : ι → MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} {v : Centre (ζ ⊕ (s ⊕ σ')) K}
    (hopt : (F.map θ₃).IsOptimal g c v) (t : ζ ⊕ (s ⊕ σ')) (ht : 0 < v.w t) :
    π (v.Y t) = 0 := by
  classical
  by_contra hne
  obtain ⟨ν, hν, hsub⟩ := riTayTr_exists_nu (γ := Option (ζ ⊕ (s ⊕ σ'))) (K := K) none hne
  exact hsub (riTayTr_kill_nu F hθ hTr0 hTrb hπC hπz hπu hπs hπm g hg hcard hopt t ht ν hν)

end MonicSystem

end LargeCharacteristic

end
