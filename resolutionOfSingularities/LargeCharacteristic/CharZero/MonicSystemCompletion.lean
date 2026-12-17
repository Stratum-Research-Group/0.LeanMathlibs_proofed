import LargeCharacteristic.CharZero.MonicSystemSpecialisation
import LargeCharacteristic.CharZero.MonicSystemUnique

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open MvPowerSeries LimitLemma

section Lam

variable {p : ℕ} {σ : Type*} {k : Type u} [Fintype σ] [Field k]

theorem specZeroAsm_lamEquiv_comp (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k)
    (eΛ : MvPowerSeries (Fin (Fintype.card σ)) (PowerSeries S.k) ≃+*
      MvPowerSeries (Option (Fin (Fintype.card σ))) S.k)
    (heΛ : ∀ (g : MvPowerSeries (Fin (Fintype.card σ)) (PowerSeries S.k))
      (d : Option (Fin (Fintype.card σ)) →₀ ℕ),
      coeff d (eΛ g) = PowerSeries.coeff (d none) (coeff d.some g)) :
    eΛ.toRingHom.comp (specLamMap S j₀) = (extendVar (Fin (Fintype.card σ)) S.k).toRingHom.comp
      ((renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp (MvPowerSeries.map j₀)) := by
  classical
  apply RingHom.ext
  intro x
  set h := rename (Fintype.equivFin σ) (MvPowerSeries.map j₀ x) with hh
  have hj : specLamMap S j₀ x = MvPowerSeries.map (PowerSeries.C (R := S.k)) h := by
    change rename (Fintype.equivFin σ) (MvPowerSeries.map ((PowerSeries.C (R := S.k)).comp j₀) x) = _
    rw [MvPowerSeries.map_comp, RingHom.comp_apply, rename_map]
  change eΛ (specLamMap S j₀ x) = extendVar (Fin (Fintype.card σ)) S.k h
  rw [hj, MonicSystem.specAsm_extendVar_eq_rename]
  ext d
  rw [heΛ, MvPowerSeries.coeff_map, PowerSeries.coeff_C]
  by_cases hd : d none = 0
  · rw [if_pos hd]
    have hdd : d = Finsupp.embDomain Function.Embedding.some d.some := by
      ext o
      cases o with
      | none => simp [hd]
      | some i => simp [Finsupp.some_apply]
    rw [hdd, MvPowerSeries.coeff_embDomain_rename, Finsupp.some_embDomain_some]
  · rw [if_neg hd, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨y, rfl⟩
    apply hd
    rw [Finsupp.mapDomain_of_notMem_range]
    simp

theorem specZeroAsm_isParameters_lam {n : ℕ} (S : Setting.{u} p n)
    (eΛ : MvPowerSeries (Fin n) (PowerSeries S.k) ≃+* MvPowerSeries (Option (Fin n)) S.k)
    (heΛ : ∀ (g : MvPowerSeries (Fin n) (PowerSeries S.k)) (d : Option (Fin n) →₀ ℕ),
      coeff d (eΛ g) = PowerSeries.coeff (d none) (coeff d.some g))
    {Xc : Fin n → S.Lam} (hXc : S.IsCoordinates Xc) :
    IsParameters (fun o : Option (Fin n) => o.elim (X none) fun i => eΛ (Xc i)) := by
  classical
  have hlin : ∀ i j, linearPart (eΛ (Xc i)) (some j) = linearPart (S.red (Xc i)) j := by
    intro i j
    simp only [linearPart, heΛ, Finsupp.some_single_some, Setting.red, MvPowerSeries.coeff_map]
    rw [Finsupp.single_apply, if_neg (by simp)]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hXn : ∀ j, linearPart (X none : MvPowerSeries (Option (Fin n)) S.k) (some j) = 0 := by
    intro j
    simp [linearPart_X]
  have hXnn : linearPart (X none : MvPowerSeries (Option (Fin n)) S.k) none = 1 := by
    simp [linearPart_X]
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact X_mem_seriesMaximalIdeal none
    | some i =>
      have h0 := mem_seriesMaximalIdeal.1 (hXc.mem_maximalIdeal i)
      rw [mem_seriesMaximalIdeal]
      show constantCoeff (eΛ (Xc i)) = 0
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, heΛ]
      simpa [Setting.red, MvPowerSeries.constantCoeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsome : ∀ i, c (some i) = 0 := by
      have h1 : ∑ i, c (some i) • linearPart (S.red (Xc i)) = 0 := by
        funext j
        have := congrFun hc (some j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
          Option.elim_none, Option.elim_some, hXn, mul_zero, zero_add, hlin,
          Pi.zero_apply] at this
        simpa [Finset.sum_apply] using this
      exact (Fintype.linearIndependent_iff.1 hXc.linearIndependent) _ h1
    intro o
    cases o with
    | some i => exact hsome i
    | none =>
      have := congrFun hc none
      simpa [Fintype.sum_option, hXnn, hsome] using this

end Lam

section Completion

variable {N : ℕ} {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ] [Field k] [CharZero k]
  [Field κ] [CharZero κ] (F : MonicSystem (MvPowerSeries σ k) ι)

theorem MonicSystem.specZeroAsm_mem_of_coords [NeZero N] [Finite ι] (g : Gauge N)
    (hg : GoodLarge g) (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hopt : F.IsOptimal g c v)
    (heq : (F.map θ).inv g = F.inv g) (s : σ) (hs : 0 < v.w s) : v.Y s ∈ q := by
  classical
  have hcard₁ : Fintype.card τ + 1 ≤ Fintype.card σ :=
    specParams_card_add_one_le q hq θ hθ.1 (hθ.2 2).1
  have htop : (F.map θ).inv g ≠ ⊤ := heq ▸ hopt.inv_ne_top
  obtain ⟨c₂, v₂, hopt₂⟩ :=
    CharZero.MonicSystem.exists_isOptimal (F.map θ) g hg (by omega) htop
  obtain ⟨S, j₀, j, κc, c'', hK, hxi, ⟨ta, -, hj⟩, hρu, hW, hadm'', hw1, hpsi, hinv⟩ :=
    CharZero.MonicSystem.specZeroAsm_setup F g hg hσ q hq θ hθ z hz hinj hfin hG hopt₂.1
  have : CharZero S.k := CharP.charP_to_charZero S.k
  have hinvF : F.inv g = ENNReal.ofReal (g.psi S.centre.w) := by rw [hpsi, hopt₂.2, heq]
  rcases reduction_alternative g hg (by omega) S hK hxi _ hW c'' hadm'' with
    hlt | ⟨Xc, hXc, hev, -, ĉ, -, -, -, hcoef⟩
  · exfalso
    rw [hinv, ← hinvF] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨eΛ, heΛ⟩ := specLam_exists_equiv S.k (Fintype.card σ)
  have hparN := specZeroAsm_isParameters_lam S eΛ heΛ hXc
  let Cn : Centre (Option (Fin (Fintype.card σ))) S.k :=
    ⟨fun o => o.elim (X none) fun i => eΛ (Xc i), fun o => o.elim 0 S.centre.w, hparN,
      fun o => by cases o <;> simp [S.centre.nonneg]⟩
  have hpush : ∀ (l : ℕ) (x : S.Lam), x ∈ Ideal.span {h | ∃ b : Fin (Fintype.card σ) →₀ ℕ,
      (l : ℝ) ≤ exponentWeight S.centre.w b ∧ ∏ s, Xc s ^ b s = h} →
      eΛ.toRingHom x ∈ Cn.ideal l := by
    intro l x hx
    have hle : Ideal.span {h | ∃ b : Fin (Fintype.card σ) →₀ ℕ,
        (l : ℝ) ≤ exponentWeight S.centre.w b ∧ ∏ s, Xc s ^ b s = h} ≤
        (Cn.ideal l).comap eΛ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hm : familyMonomial Cn.Y (Finsupp.optionElim 0 b) =
          eΛ.toRingHom (∏ s, Xc s ^ b s) := by
        unfold familyMonomial
        rw [Fintype.prod_option, map_prod]
        simp [Cn]
      rw [← hm]
      refine Cn.familyMonomial_mem_ideal ?_
      unfold exponentWeight at hb ⊢
      rw [Fintype.sum_option]
      simpa [Cn, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some] using hb
    exact hle hx
  set F'' := MonicSystem.specTranslate (F.map j) κc with hF''
  have hadmN : (F''.map eΛ.toRingHom).Admissible (fun i => eΛ.toRingHom (ĉ i)) Cn := by
    refine ⟨fun o => ?_, fun i l hl1 hl => ?_⟩
    · cases o with
      | none => exact zero_le_one
      | some j => exact hw1 j
    · simp only [MonicSystem.map_f, MonicSystem.map_deg] at hl ⊢
      rw [← Polynomial.map_taylor, Polynomial.coeff_map]
      exact hpush l _ (hcoef i l hl1 hl)
  let Φ : MvPowerSeries σ k →+* MvPowerSeries (Option (Fin (Fintype.card σ))) S.k :=
    (extendVar (Fin (Fintype.card σ)) S.k).toRingHom.comp
      ((renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp (MvPowerSeries.map j₀))
  have hΦ : eΛ.toRingHom.comp (specLamMap S j₀) = Φ := specZeroAsm_lamEquiv_comp S j₀ eΛ heΛ
  let χ : MvPowerSeries (Option (Fin (Fintype.card σ))) S.k ≃+*
      MvPowerSeries (Option (Fin (Fintype.card σ))) S.k := (eΛ.symm.trans ta).trans eΛ
  have hχΦ : χ.toRingHom.comp Φ = eΛ.toRingHom.comp j := by
    rw [← hΦ, hj]
    ext1 x
    simp [χ]
  have hF''Φ : F''.map eΛ.toRingHom = MonicSystem.specTranslate ((F.map Φ).map χ.toRingHom)
      (fun i => eΛ.toRingHom (κc i)) := by
    rw [hF'', MonicSystem.specTranslate_map, MonicSystem.map_map, MonicSystem.map_map, hχΦ]
  rw [hF''Φ, MonicSystem.specTranslate_admissible_iff] at hadmN
  have hσ' : Fintype.card σ ≤ N := by omega
  have hn : Fintype.card (Fin (Fintype.card σ)) ≤ N := by simp only [Fintype.card_fin]; omega
  have hn1 : Fintype.card (Fin (Fintype.card σ)) + 1 ≤ N := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨v1, -, -, hI1, hopt1⟩ :=
    CharZero.MonicSystem.IsOptimal.map_of_ringHom F g hg hσ' j₀ hopt
  obtain ⟨v2, hopt2, hI2⟩ := LargeCharacteristic.MonicSystem.IsOptimal.map_ringEquiv
    (F.map (MvPowerSeries.map j₀))
    (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv (Fintype.equivFin σ) g hopt1
  obtain ⟨v3, -, -, hI3, hopt3⟩ := CharZero.MonicSystem.IsOptimal.extendVar
    ((F.map (MvPowerSeries.map j₀)).map (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom)
    g hg hn hn1 hopt2
  rw [MonicSystem.map_map, MonicSystem.map_map] at hopt3
  obtain ⟨v4, hopt4, hI4⟩ := LargeCharacteristic.MonicSystem.IsOptimal.map_ringEquiv (F.map Φ) χ
    (Equiv.refl _) g hopt3
  have hinvΦ : (F.map Φ).inv g = F.inv g := by
    have h1 := CharZero.MonicSystem.inv_extendVar ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom) g hg hn hn1
    rw [MonicSystem.map_map, MonicSystem.map_map] at h1
    rw [show (F.map Φ).inv g = ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom).inv g from h1,
      LargeCharacteristic.MonicSystem.inv_map_ringEquiv _ _ (Fintype.equivFin σ),
      CharZero.MonicSystem.inv_map_of_ringHom F g hg hσ' j₀]
  have hψN : g.psi Cn.w = g.psi S.centre.w :=
    LargeCharacteristic.MonicSystem.transport_psi_option_zero g hn1 S.centre.w
  have hoptN : ((F.map Φ).map χ.toRingHom).IsOptimal g
      ((fun i => eΛ.toRingHom (ĉ i)) + fun i => eΛ.toRingHom (κc i)) Cn :=
    ⟨hadmN, by
      rw [hψN, LargeCharacteristic.MonicSystem.inv_map_ringEquiv _ χ (Equiv.refl _), hinvΦ, hinvF]⟩
  have hO : Fintype.card (Option (Fin (Fintype.card σ))) ≤ N := by
    rw [Fintype.card_option]
    exact hn1
  have hpe := CharZero.MonicSystem.IsOptimal.pairEquiv ((F.map Φ).map χ.toRingHom) g hg hO hopt4 hoptN
  have hI : ∀ a, Cn.ideal a = ((v.ideal a).map Φ).map χ.toRingHom := by
    intro a
    rw [← hpe.1 a, hI4, hI3, hI2, hI1]
    congr 1
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  have hmem : χ (Φ (v.Y s)) ∈ Cn.plusIdeal := by
    apply MonicSystem.specAsm_ideal_le_plusIdeal Cn hs
    rw [hI]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (v.Y_mem_ideal s))
  have hker : Cn.plusIdeal ≤
      RingHom.ker ((MvPowerSeries.constantCoeff).comp (S.io.comp eΛ.symm.toRingHom)) := by
    rw [Centre.plusIdeal, Ideal.span_le]
    rintro _ ⟨o, ho, rfl⟩
    cases o with
    | none =>
      exfalso
      exact lt_irrefl _ (show (0 : ℝ) < 0 from ho)
    | some i =>
      have hwi : 0 < S.centre.w i := ho
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show MvPowerSeries.constantCoeff (S.io (eΛ.symm (eΛ (Xc i)))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact hev i hwi
  have h0 := hker hmem
  rw [RingHom.mem_ker] at h0
  have hΦx : eΛ.symm (χ (Φ (v.Y s))) = j (v.Y s) := by
    have := congrArg eΛ.symm (RingHom.congr_fun hχΦ (v.Y s))
    simpa using this
  change MvPowerSeries.constantCoeff (S.io (eΛ.symm (χ (Φ (v.Y s))))) = 0 at h0
  rw [hΦx] at h0
  by_contra hq'
  exact hρu _ hq' h0

theorem MonicSystem.specZeroAsm_plusIdeal_le [NeZero N] [Finite ι] (g : Gauge N)
    (hg : GoodLarge g) (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hopt : F.IsOptimal g c v)
    (heq : (F.map θ).inv g = F.inv g) : v.plusIdeal ≤ q := by
  obtain ⟨α, z, hz, hq₁, hθ₁, hinj, hfin, hG⟩ :=
    CharZero.MonicSystem.specZeroAsm_reduce q hq θ hθ
  obtain ⟨v', hY', hw', -, hadm'⟩ :=
    F.transport_admissible_ringEquiv α.symm (Equiv.refl σ) hopt.1
  have hF : (F.map α.symm.toRingHom).map (θ.comp α.toRingHom) = F.map θ := by
    rw [MonicSystem.map_map]
    congr 1
    ext x
    simp
  have hFinv : (F.map α.symm.toRingHom).inv g = F.inv g :=
    F.inv_map_ringEquiv α.symm (Equiv.refl σ) g
  have hw'' : v'.w = v.w := by
    rw [hw']
    rfl
  have hopt' : (F.map α.symm.toRingHom).IsOptimal g (fun i => α.symm (c i)) v' :=
    ⟨hadm', by rw [hw'', hFinv]; exact hopt.2⟩
  have heq' : ((F.map α.symm.toRingHom).map (θ.comp α.toRingHom)).inv g =
      (F.map α.symm.toRingHom).inv g := by
    rw [hF, hFinv, heq]
  have key := CharZero.MonicSystem.specZeroAsm_mem_of_coords (F.map α.symm.toRingHom) g hg hσ
    (q.comap α.toRingHom) hq₁ (θ.comp α.toRingHom) hθ₁ z hz hinj hfin hG hopt' heq'
  rw [Centre.plusIdeal, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  have h1 := key s (by rw [hw'']; exact hs)
  rw [hY', Ideal.mem_comap] at h1
  simpa using h1

theorem MonicSystem.sc1_of_inv_eq [NeZero N] [Finite ι] (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (hopt : F.IsOptimal g c v) (heq : (F.map θ).inv g = F.inv g) :
    v.plusIdeal ≤ q ∧ ∃ v₂ : Centre τ κ, (F.map θ).IsOptimal g (fun i => θ (c i)) v₂ ∧
      ∀ a, v₂.ideal a = (v.ideal a).map θ := by
  have hplus := CharZero.MonicSystem.specZeroAsm_plusIdeal_le F g hg hσ q hq θ hθ hopt heq
  obtain ⟨v₂, had, hpsi, hI⟩ := specParams_converse F g hσ q hq θ hθ hopt.1 hplus
  exact ⟨hplus, v₂, ⟨had, by rw [hpsi, hopt.2, heq]⟩, hI⟩

theorem MonicSystem.IsOptimal.inv_map_completion_eq_iff [NeZero N] [Finite ι] (g : Gauge N)
    (hg : GoodLarge g) (hσ₁ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (hopt : F.IsOptimal g c v) :
    ((F.map θ).inv g = F.inv g ↔ v.plusIdeal ≤ q) ∧
      (v.plusIdeal ≤ q → ∃ v₂ : Centre τ κ, (F.map θ).IsOptimal g (fun i => θ (c i)) v₂ ∧
        ∀ a, v₂.ideal a = (v.ideal a).map θ) := by
  have hle := CharZero.MonicSystem.sc1_inv_le F g hg hσ₁ q hq θ hθ
  have hq₂ : v.plusIdeal ≤ q → (F.map θ).inv g = F.inv g := fun hq' => by
    obtain ⟨v₂, had, hpsi, -⟩ := specParams_converse F g hσ₁ q hq θ hθ hopt.1 hq'
    refine le_antisymm ?_ hle
    calc (F.map θ).inv g ≤ ENNReal.ofReal (g.psi v₂.w) := (F.map θ).inv_le g had
      _ = F.inv g := by rw [hpsi, hopt.2]
  refine ⟨⟨fun heq => (CharZero.MonicSystem.sc1_of_inv_eq F g hg hσ₁ q hq θ hθ hopt heq).1, hq₂⟩,
    fun hq' => ?_⟩
  exact (CharZero.MonicSystem.sc1_of_inv_eq F g hg hσ₁ q hq θ hθ hopt (hq₂ hq')).2

end Completion

end LargeCharacteristic.CharZero

end
