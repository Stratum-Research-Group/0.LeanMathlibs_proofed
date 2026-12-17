import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

variable {σ k ι : Type*} [Fintype σ] [Field k] (F : MonicSystem (MvPowerSeries σ k) ι)

theorem transport_psi_option_zero {N : ℕ} (g : Gauge N) (hσ : Fintype.card σ + 1 ≤ N)
    (w : σ → ℝ) :
    g.psi (fun o : Option σ => o.elim 0 w) = g.psi w := by
  have hne : Nonempty (σ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hne' : Nonempty (Option σ ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hsum : ∀ e : Option σ ↪ Fin N,
      ∑ o, g.c (e o) * (o.elim 0 w : ℝ) = ∑ s, g.c ((Function.Embedding.some.trans e) s) * w s := by
    intro e
    rw [Fintype.sum_option]
    simp
  apply le_antisymm
  · refine ciSup_le fun e => ?_
    rw [hsum e]
    exact g.sum_le_psi w _
  · refine ciSup_le fun e => ?_
    obtain ⟨t, ht⟩ : ∃ t : Fin N, t ∉ Set.range e := by
      by_contra hc
      push Not at hc
      have hsurj : Function.Surjective e := fun t => hc t
      have := Fintype.card_le_of_surjective e hsurj
      simp at this
      omega
    have h1 := g.sum_le_psi (fun o : Option σ => o.elim 0 w) (e.optionElim t ht)
    rw [hsum] at h1
    exact h1

private theorem transport_extendVar_eq_rename {K : Type*} [Field K] (p : MvPowerSeries σ K) :
    extendVar σ K p = MvPowerSeries.rename (Function.Embedding.some : σ ↪ Option σ) p := by
  rw [MvPowerSeries.rename_eq_subst, extendVar, MvPowerSeries.coe_substAlgHom]
  rfl

theorem transport_extendVar_map_comm {k' : Type*} [Field k'] (j : k →+* k') :
    (MvPowerSeries.map (σ := Option σ) j).comp (extendVar σ k).toRingHom =
      (extendVar σ k').toRingHom.comp (MvPowerSeries.map (σ := σ) j) := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    transport_extendVar_eq_rename]
  exact (MvPowerSeries.rename_map _ j p).symm

private theorem transport_monicSystem_ext {V : Type*} [CommRing V] {G G' : MonicSystem V ι}
    (hd : G.deg = G'.deg) (hf : G.f = G'.f) : G = G' := by
  cases G
  cases G'
  cases hd
  cases hf
  rfl

private theorem transport_weightedPart_map {k' : Type*} [Field k'] (j : k →+* k') (w : σ → ℝ)
    (a : ℝ) (p : MvPowerSeries σ k) :
    MvPowerSeries.map j (weightedPart w a p) = weightedPart w a (MvPowerSeries.map j p) := by
  ext b
  rw [MvPowerSeries.coeff_map]
  change j (weightedPart w a p b) = weightedPart w a (MvPowerSeries.map j p) b
  unfold weightedPart
  split_ifs
  · rfl
  · exact map_zero j

theorem transport_initialSystem_map {k' : Type*} [Field k'] (j : k →+* k') (w : σ → ℝ) :
    (F.initialSystem w).map (MvPowerSeries.map (σ := σ) j) =
      (F.map (MvPowerSeries.map (σ := σ) j)).initialSystem w := by
  refine transport_monicSystem_ext rfl (funext fun i => ?_)
  simp only [map_f, initialSystem, map_deg, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.coeff_map, transport_weightedPart_map]
  rfl

private theorem transport_admissible_of_map_le {σ' k' : Type*} [Fintype σ'] [Field k']
    (φ : MvPowerSeries σ k →+* MvPowerSeries σ' k') {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} {v' : Centre σ' k'} (h : F.Admissible c v) (hw : ∀ s, v'.w s ≤ 1)
    (hI : ∀ a : ℝ, (v.ideal a).map φ ≤ v'.ideal a) :
    (F.map φ).Admissible (fun i => φ (c i)) v' := by
  refine ⟨hw, fun i l hl1 hl => ?_⟩
  simp only [map_f, map_deg] at hl ⊢
  rw [← Polynomial.map_taylor, Polynomial.coeff_map]
  exact hI l (Ideal.mem_map_of_mem φ (h.2 i l hl1 hl))

private theorem transport_isParameters_map {k' : Type*} [Field k'] (j : k →+* k')
    {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) :
    IsParameters (fun s => MvPowerSeries.map j (Y s)) := by
  classical
  refine ⟨fun s => ?_, ?_⟩
  · rw [mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_map,
      mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal s), map_zero]
  · let A : Matrix σ σ k := Matrix.of fun s t => linearPart (Y s) t
    have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hY.linearIndependent
    have hA' : IsUnit (j.mapMatrix A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det A).1 hA).map j
    have hrows : (fun s => linearPart (MvPowerSeries.map j (Y s))) = fun s => j.mapMatrix A s := by
      funext s t
      simp [A, linearPart, MvPowerSeries.coeff_map]
    rw [hrows]
    exact Matrix.linearIndependent_rows_iff_isUnit.2 hA'

theorem transport_admissible_map {k' : Type*} [Field k'] (j : k →+* k')
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.Admissible c v) :
    ∃ v' : Centre σ k', v'.Y = (fun s => MvPowerSeries.map j (v.Y s)) ∧ v'.w = v.w ∧
      (∀ a, v'.ideal a = (v.ideal a).map (MvPowerSeries.map (σ := σ) j)) ∧
      (F.map (MvPowerSeries.map (σ := σ) j)).Admissible (fun i => MvPowerSeries.map j (c i)) v' := by
  let v' : Centre σ k' :=
    ⟨fun s => MvPowerSeries.map j (v.Y s), v.w, transport_isParameters_map j v.isParameters, v.nonneg⟩
  have hfm : ∀ b, familyMonomial v'.Y b = MvPowerSeries.map j (familyMonomial v.Y b) := by
    intro b
    simp [v', familyMonomial, map_prod, map_pow]
  have hI : ∀ a, v'.ideal a = (v.ideal a).map (MvPowerSeries.map (σ := σ) j) := by
    intro a
    rw [Centre.ideal, Centre.ideal, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨familyMonomial v.Y b, ⟨b, hb, rfl⟩, (hfm b).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, hfm b⟩
  exact ⟨v', rfl, rfl, hI, transport_admissible_of_map_le F _ h (fun s => h.1 s)
    (fun a => (hI a).symm.le)⟩

private theorem transport_ringEquiv_mem_maximalIdeal {σ₁ σ₂ k₁ k₂ : Type*} [Field k₁] [Field k₂]
    (α : MvPowerSeries σ₁ k₁ ≃+* MvPowerSeries σ₂ k₂) {g : MvPowerSeries σ₁ k₁}
    (hg : g ∈ seriesMaximalIdeal σ₁ k₁) : α g ∈ seriesMaximalIdeal σ₂ k₂ := by
  rw [seriesMaximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hg ⊢
  exact fun hu => hg ((isUnit_map_iff α g).1 hu)

private theorem transport_linearPart_eq_zero_of_mem_sq {g : MvPowerSeries σ k}
    (hg : g ∈ seriesMaximalIdeal σ k ^ 2) : linearPart g = 0 := by
  have ho := (le_seriesOrder_iff_mem_pow g 2).2 hg
  funext t
  show MvPowerSeries.coeff (Finsupp.single t 1) g = 0
  apply MvPowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by simp) ho

private theorem transport_isParameters_ringEquiv {σ' k' : Type*} [Fintype σ'] [Field k']
    (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k') (e : σ ≃ σ')
    {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) :
    IsParameters (fun s' => α (Y (e.symm s'))) := by
  classical
  have hm : ∀ s', α (Y (e.symm s')) ∈ seriesMaximalIdeal σ' k' :=
    fun s' => transport_ringEquiv_mem_maximalIdeal α (hY.mem_maximalIdeal _)
  refine ⟨hm, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha s'
  have hz1 : ∑ t, a t • α (Y (e.symm t)) ∈ seriesMaximalIdeal σ' k' :=
    Ideal.sum_mem _ fun t _ => Submodule.smul_of_tower_mem _ _ (hm t)
  have hz2 : linearPart (∑ t, a t • α (Y (e.symm t))) = 0 := by
    rw [← linearPartMap_apply, map_sum]
    simp_rw [map_smul, linearPartMap_apply]
    exact ha
  have hz := FormalInverseFunction.mem_sq_of_linearPart_eq_zero hz1 hz2
  have hsq : ∀ x ∈ seriesMaximalIdeal σ' k' ^ 2, α.symm x ∈ seriesMaximalIdeal σ k ^ 2 := by
    intro x hx
    have hle : Ideal.map α.symm (seriesMaximalIdeal σ' k' ^ 2) ≤ seriesMaximalIdeal σ k ^ 2 := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy =>
        Ideal.mem_comap.2 (transport_ringEquiv_mem_maximalIdeal α.symm hy)) 2
    exact hle (Ideal.mem_map_of_mem _ hx)
  let u : σ' → MvPowerSeries σ k := fun t => α.symm (MvPowerSeries.C (a t))
  have hexp : α.symm (∑ t, a t • α (Y (e.symm t))) = ∑ t, u t * Y (e.symm t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, RingEquiv.symm_apply_apply]
  let b : σ' → k := fun t => MvPowerSeries.constantCoeff (u t)
  have hdiff : ∀ t, u t - MvPowerSeries.C (b t) ∈ seriesMaximalIdeal σ k := fun t => by
    rw [mem_seriesMaximalIdeal, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have hsplit : ∑ t, u t * Y (e.symm t) = ∑ t, b t • Y (e.symm t) +
      ∑ t, (u t - MvPowerSeries.C (b t)) * Y (e.symm t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPowerSeries.smul_eq_C_mul]
    ring
  have hsec : ∑ t, (u t - MvPowerSeries.C (b t)) * Y (e.symm t) ∈ seriesMaximalIdeal σ k ^ 2 := by
    refine Ideal.sum_mem _ fun t _ => ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (hdiff t) (hY.mem_maximalIdeal _)
  have h1 : ∑ t, u t * Y (e.symm t) ∈ seriesMaximalIdeal σ k ^ 2 := by
    rw [← hexp]
    exact hsq _ hz
  have hfirst := Ideal.sub_mem _ h1 hsec
  rw [hsplit, add_sub_cancel_right] at hfirst
  have hlin : ∑ t, b t • linearPart (Y (e.symm t)) = 0 := by
    have := transport_linearPart_eq_zero_of_mem_sq hfirst
    rw [← linearPartMap_apply, map_sum] at this
    simp_rw [map_smul, linearPartMap_apply] at this
    exact this
  have hind := hY.linearIndependent.comp e.symm e.symm.injective
  have hb0 : b s' = 0 := Fintype.linearIndependent_iff.1 hind b hlin s'
  have hu : u s' ∈ seriesMaximalIdeal σ k := mem_seriesMaximalIdeal.2 hb0
  have h2 := transport_ringEquiv_mem_maximalIdeal α hu
  have hu' : α (u s') = MvPowerSeries.C (a s') := α.apply_symm_apply _
  rw [hu', mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_C] at h2
  exact h2

theorem transport_admissible_ringEquiv {σ' k' : Type*} [Fintype σ'] [Field k']
    (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k') (e : σ ≃ σ')
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.Admissible c v) :
    ∃ v' : Centre σ' k', v'.Y = (fun s' => α (v.Y (e.symm s'))) ∧
      v'.w = (fun s' => v.w (e.symm s')) ∧
      (∀ a, v'.ideal a = (v.ideal a).map α.toRingHom) ∧
      (F.map α.toRingHom).Admissible (fun i => α (c i)) v' := by
  let v' : Centre σ' k' := ⟨fun s' => α (v.Y (e.symm s')), fun s' => v.w (e.symm s'),
    transport_isParameters_ringEquiv α e v.isParameters, fun s' => v.nonneg _⟩
  have hfm : ∀ b' : σ' →₀ ℕ,
      familyMonomial v'.Y b' = α (familyMonomial v.Y (Finsupp.equivMapDomain e.symm b')) ∧
      exponentWeight v'.w b' = exponentWeight v.w (Finsupp.equivMapDomain e.symm b') := by
    intro b'
    constructor
    · simp only [v', familyMonomial, map_prod, map_pow, Finsupp.equivMapDomain_apply,
        Equiv.symm_symm]
      exact Fintype.prod_equiv e.symm _ _ fun s' => by simp
    · simp only [v', exponentWeight, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact Fintype.sum_equiv e.symm _ _ fun s' => by simp
  have hI : ∀ a, v'.ideal a = (v.ideal a).map α.toRingHom := by
    intro a
    rw [Centre.ideal, Centre.ideal, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨h1, h2⟩ := hfm b'
      exact ⟨_, ⟨_, by rw [← h2]; exact hb', rfl⟩, h1.symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hfm (Finsupp.equivMapDomain e b)
      have hbb : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e b) = b := by
        ext s
        simp
      rw [hbb] at h1 h2
      exact ⟨_, by rw [h2]; exact hb, h1⟩
  exact ⟨v', rfl, rfl, hI, transport_admissible_of_map_le F α.toRingHom h (fun s' => h.1 _)
    (fun a => (hI a).symm.le)⟩

private theorem transport_linearPart_extendVar (p : MvPowerSeries σ k) (t : Option σ) :
    linearPart (extendVar σ k p) t = t.elim 0 (linearPart p) := by
  classical
  rw [transport_extendVar_eq_rename]
  cases t with
  | none =>
    show MvPowerSeries.coeff (Finsupp.single none 1) (MvPowerSeries.rename _ p) = 0
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨b, hb⟩
    have h1 : Finsupp.mapDomain (⇑(Function.Embedding.some : σ ↪ Option σ)) b none = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; exact Option.some_ne_none x hx)
    rw [hb, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  | some u =>
    show MvPowerSeries.coeff (Finsupp.single (some u) 1) (MvPowerSeries.rename _ p) =
      MvPowerSeries.coeff (Finsupp.single u 1) p
    have hs : (Finsupp.single (some u) 1 : Option σ →₀ ℕ) =
        Finsupp.embDomain (Function.Embedding.some : σ ↪ Option σ) (Finsupp.single u 1) := by
      rw [Finsupp.embDomain_single]
      rfl
    rw [hs, MvPowerSeries.coeff_embDomain_rename]

private theorem transport_isParameters_extendVar {Y : σ → MvPowerSeries σ k}
    (hY : IsParameters Y) :
    IsParameters (fun o : Option σ => o.elim (MvPowerSeries.X none) fun s => extendVar σ k (Y s)) := by
  classical
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact X_mem_seriesMaximalIdeal none
    | some s =>
      show extendVar σ k (Y s) ∈ _
      rw [mem_seriesMaximalIdeal, transport_extendVar_eq_rename, MvPowerSeries.constantCoeff_rename]
      exact mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal s)
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    have hat : ∀ t : Option σ, ∑ o, a o *
        linearPart (o.elim (MvPowerSeries.X none) fun s => extendVar σ k (Y s)) t = 0 := by
      intro t
      have := congrFun ha t
      rw [Finset.sum_apply] at this
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hnone : a none = 0 := by
      have := hat none
      rw [Fintype.sum_option] at this
      simpa only [Option.elim_none, Option.elim_some, linearPart_X, Pi.single_eq_same, mul_one,
        transport_linearPart_extendVar, mul_zero, Finset.sum_const_zero, add_zero] using this
    have hsome : ∀ s, a (some s) = 0 := by
      refine Fintype.linearIndependent_iff.1 hY.linearIndependent (fun s => a (some s))
        (funext fun u => ?_)
      have := hat (some u)
      rw [Fintype.sum_option] at this
      simp only [Option.elim_none, Option.elim_some, transport_linearPart_extendVar, hnone,
        zero_mul, zero_add] at this
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    intro o
    cases o with
    | none => exact hnone
    | some s => exact hsome s

theorem transport_admissible_extendVar {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.Admissible c v) :
    ∃ v' : Centre (Option σ) k,
      v'.Y = (fun o => o.elim (MvPowerSeries.X none) fun s => extendVar σ k (v.Y s)) ∧
      v'.w = (fun o => o.elim 0 v.w) ∧
      (∀ a, v'.ideal a = (v.ideal a).map (extendVar σ k).toRingHom) ∧
      (F.map (extendVar σ k).toRingHom).Admissible (fun i => extendVar σ k (c i)) v' := by
  classical
  let v' : Centre (Option σ) k :=
    ⟨fun o => o.elim (MvPowerSeries.X none) fun s => extendVar σ k (v.Y s), fun o => o.elim 0 v.w,
      transport_isParameters_extendVar v.isParameters, fun o => by
        cases o with
        | none => exact le_rfl
        | some s => exact v.nonneg s⟩
  have hfm : ∀ b' : Option σ →₀ ℕ,
      familyMonomial v'.Y b' =
        MvPowerSeries.X none ^ b' none * extendVar σ k (familyMonomial v.Y b'.some) ∧
      exponentWeight v'.w b' = exponentWeight v.w b'.some := by
    intro b'
    constructor
    · simp only [v', familyMonomial, Fintype.prod_option, map_prod, map_pow, Finsupp.some_apply,
        Option.elim_none, Option.elim_some]
    · simp only [v', exponentWeight, Fintype.sum_option, Finsupp.some_apply, Option.elim_none,
        Option.elim_some, mul_zero, zero_add]
  have hI : ∀ a, v'.ideal a = (v.ideal a).map (extendVar σ k).toRingHom := by
    intro a
    apply le_antisymm
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨b', hb', rfl⟩
      obtain ⟨h1, h2⟩ := hfm b'
      rw [h1]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (v.familyMonomial_mem_ideal ?_))
      rw [← h2]
      exact hb'
    · show Ideal.map _ (Ideal.span _) ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      let b' : Option σ →₀ ℕ := Finsupp.embDomain Function.Embedding.some b
      have hbs : b'.some = b := by
        ext s
        rw [Finsupp.some_apply]
        exact Finsupp.embDomain_apply_self (Function.Embedding.some : σ ↪ Option σ) b s
      have hb0 : b' none = 0 := Finsupp.embDomain_of_notMem_range _ _ _
        (by rintro ⟨x, hx⟩; exact Option.some_ne_none x hx)
      obtain ⟨h1, h2⟩ := hfm b'
      rw [hbs, hb0, pow_zero, one_mul] at h1
      rw [hbs] at h2
      have hmem : familyMonomial v'.Y b' ∈ v'.ideal a :=
        v'.familyMonomial_mem_ideal (by rw [h2]; exact hb)
      rw [h1] at hmem
      exact hmem
  exact ⟨v', rfl, rfl, hI, transport_admissible_of_map_le F _ h (fun o => by
      cases o with
      | none => exact zero_le_one
      | some s => exact h.1 s)
    (fun a => (hI a).symm.le)⟩

end MonicSystem

end LargeCharacteristic

end
