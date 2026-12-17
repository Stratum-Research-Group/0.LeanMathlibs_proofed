import Mathlib
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.Dimension

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open MvPowerSeries IsLocalRing

private theorem seriesNormalisation_isIntegral_comap {R R' S S' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] (α : R ≃+* R') (β : S ≃+* S') (j : R →+* S) (j' : R' →+* S')
    (h : ∀ r, β (j r) = j' (α r)) (Q : Ideal S')
    (hQ : ((Ideal.Quotient.mk Q).comp j').IsIntegral) :
    ((Ideal.Quotient.mk (Q.comap β)).comp j).IsIntegral := by
  have hmap : Q = (Q.comap β).map (β : S →+* S') :=
    (Ideal.map_comap_of_surjective (β : S →+* S') β.surjective Q).symm
  let ψ := Ideal.quotientEquiv (Q.comap β) Q β hmap
  have heq : (Ideal.Quotient.mk (Q.comap β)).comp j =
      (ψ.symm : S' ⧸ Q →+* S ⧸ Q.comap β).comp
        (((Ideal.Quotient.mk Q).comp j').comp (α : R →+* R')) := by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    rw [← h, RingEquiv.eq_symm_apply]
    rfl
  rw [heq]
  exact RingHom.IsIntegral.trans _ _
    (RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ α.surjective) hQ)
    (RingHom.isIntegral_of_surjective _ ψ.symm.surjective)

private theorem seriesNormalisation_comap_comap {R R' S S' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] (α : R ≃+* R') (β : S ≃+* S') (j : R →+* S) (j' : R' →+* S')
    (h : ∀ r, β (j r) = j' (α r)) (Q : Ideal S') :
    (Q.comap β).comap j = (Q.comap j').comap α := by
  ext r
  simp only [Ideal.mem_comap]
  rw [h]

private theorem seriesNormalisation_isIntegral_of_distinguished {A : Type*} [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (W : Polynomial A)
    (hW : W.IsDistinguishedAt (maximalIdeal A)) (I : Ideal (PowerSeries A))
    (hWI : (W : PowerSeries A) ∈ I) :
    ((Ideal.Quotient.mk I).comp PowerSeries.C).IsIntegral := by
  have hle : Ideal.span {(W : PowerSeries A)} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hWI
  let f : (Polynomial A ⧸ Ideal.span {W}) →ₐ[A] PowerSeries A ⧸ I :=
    (Ideal.Quotient.factorₐ A hle).comp hW.algEquivQuotient.toAlgHom
  have hf : Function.Surjective f :=
    (Ideal.Quotient.factor_surjective hle).comp hW.algEquivQuotient.surjective
  have : Module.Finite A (Polynomial A ⧸ Ideal.span {W}) := hW.monic.finite_adjoinRoot
  have : Module.Finite A (PowerSeries A ⧸ I) := Module.Finite.of_surjective f.toLinearMap hf
  have hint : (algebraMap A (PowerSeries A ⧸ I)).IsIntegral := Algebra.IsIntegral.isIntegral
  convert hint using 1
  ext a
  change Ideal.Quotient.mk I (PowerSeries.C a) = Ideal.Quotient.mk I (algebraMap A (PowerSeries A) a)
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private def seriesNormalisationShear {κ : Type u} [Field κ] {m : ℕ}
    (v : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ) : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ :=
  fun i => if i = Fin.last m then X i else X i + v i

private theorem seriesNormalisation_hasSubst_shear {κ : Type u} [Field κ] {m : ℕ}
    (v : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ) (hv : ∀ i, constantCoeff (v i) = 0) :
    HasSubst (seriesNormalisationShear v) :=
  hasSubst_of_constantCoeff_zero fun i => by
    unfold seriesNormalisationShear
    split_ifs <;> simp [hv]

private theorem seriesNormalisation_subst_shear_last {κ : Type u} [Field κ] {m : ℕ}
    (v : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ) (hv : ∀ i, constantCoeff (v i) = 0) (a : ℕ) :
    subst (seriesNormalisationShear v) ((X (Fin.last m) : MvPowerSeries (Fin (m + 1)) κ) ^ a) =
      X (Fin.last m) ^ a := by
  rw [subst_pow (seriesNormalisation_hasSubst_shear v hv),
    subst_X (seriesNormalisation_hasSubst_shear v hv)]
  simp [seriesNormalisationShear]

private theorem seriesNormalisation_subst_shear_inv {κ : Type u} [Field κ] {m : ℕ}
    (v w : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ) (hv : ∀ i, constantCoeff (v i) = 0)
    (hw : ∀ i, constantCoeff (w i) = 0)
    (hvw : ∀ i, i ≠ Fin.last m → subst (seriesNormalisationShear w) (v i) = -w i)
    (f : MvPowerSeries (Fin (m + 1)) κ) :
    subst (seriesNormalisationShear w) (subst (seriesNormalisationShear v) f) = f := by
  have hV := seriesNormalisation_hasSubst_shear v hv
  have hW := seriesNormalisation_hasSubst_shear w hw
  rw [subst_comp_subst_apply hV hW]
  have hX : (fun s => subst (seriesNormalisationShear w) (seriesNormalisationShear v s)) =
      (X : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ) := by
    funext s
    by_cases hs : s = Fin.last m
    · subst hs
      simp only [seriesNormalisationShear, if_true]
      rw [subst_X hW]
      simp [seriesNormalisationShear]
    · have h1 : seriesNormalisationShear v s = X s + v s := if_neg hs
      rw [h1, subst_add hW, subst_X hW, hvw s hs]
      have h2 : seriesNormalisationShear w s = X s + w s := if_neg hs
      rw [h2]
      ring
  rw [hX, subst_self]
  rfl

private theorem seriesNormalisation_exists_ringEquiv {κ : Type u} [Field κ] {m : ℕ}
    (g : MvPowerSeries (Fin (m + 1)) κ) (hg : g ≠ 0) :
    ∃ θ : MvPowerSeries (Fin (m + 1)) κ ≃+* MvPowerSeries (Fin (m + 1)) κ, ∃ k : ℕ,
      coeff (Finsupp.single (Fin.last m) k) (θ g) ≠ 0 := by
  obtain ⟨a, ha, k, hk⟩ := powerSeries_exists_subst_pow_ne_zero g hg
  let v : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ := fun i => X (Fin.last m) ^ a i
  let w : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) κ := fun i => -(X (Fin.last m) ^ a i)
  have hv : ∀ i, constantCoeff (v i) = 0 := fun i => by
    simp only [v, map_pow, constantCoeff_X]
    exact zero_pow (by have := ha i; omega)
  have hw : ∀ i, constantCoeff (w i) = 0 := fun i => by
    simp only [w, map_neg, neg_eq_zero]
    exact hv i
  have hV := seriesNormalisation_hasSubst_shear v hv
  have hW := seriesNormalisation_hasSubst_shear w hw
  have hvw : ∀ i, i ≠ Fin.last m → subst (seriesNormalisationShear w) (v i) = -w i := fun i _ => by
    simp only [v, w, neg_neg]
    exact seriesNormalisation_subst_shear_last w hw (a i)
  have hwv : ∀ i, i ≠ Fin.last m → subst (seriesNormalisationShear v) (w i) = -v i := fun i _ => by
    have : w i = -(X (Fin.last m) ^ a i) := rfl
    rw [this, ← coe_substAlgHom hV, map_neg, coe_substAlgHom hV,
      seriesNormalisation_subst_shear_last v hv (a i)]
  let θ : MvPowerSeries (Fin (m + 1)) κ ≃+* MvPowerSeries (Fin (m + 1)) κ :=
    { toFun := subst (seriesNormalisationShear v)
      invFun := subst (seriesNormalisationShear w)
      left_inv := seriesNormalisation_subst_shear_inv v w hv hw hvw
      right_inv := seriesNormalisation_subst_shear_inv w v hw hv hwv
      map_mul' := subst_mul hV
      map_add' := subst_add hV }
  exact ⟨θ, k, hk⟩

private def seriesNormalisationLastEquiv (κ : Type u) [Field κ] (m : ℕ) :
    MvPowerSeries (Fin (m + 1)) κ ≃+* PowerSeries (MvPowerSeries (Fin m) κ) :=
  ((renameEquiv κ (finSuccEquivLast (n := m))).trans (optionEquivLeft (Fin m) κ)).toRingEquiv

private theorem seriesNormalisation_lastEquiv_apply {κ : Type u} [Field κ] {m : ℕ}
    (p : MvPowerSeries (Fin (m + 1)) κ) :
    seriesNormalisationLastEquiv κ m p =
      optionEquivLeft (Fin m) κ (rename (finSuccEquivLast (n := m)) p) := rfl

private theorem seriesNormalisation_constantCoeff_lastEquiv {κ : Type u} [Field κ] {m : ℕ}
    (k : ℕ) (p : MvPowerSeries (Fin (m + 1)) κ) :
    constantCoeff (PowerSeries.coeff k (seriesNormalisationLastEquiv κ m p)) =
      coeff (Finsupp.single (Fin.last m) k) p := by
  rw [← coeff_zero_eq_constantCoeff_apply, seriesNormalisation_lastEquiv_apply,
    coeff_coeff_optionEquivLeft, Finsupp.optionElim_zero]
  have h1 : (Finsupp.single none k : Option (Fin m) →₀ ℕ) =
      Finsupp.embDomain (finSuccEquivLast (n := m)).toEmbedding
        (Finsupp.single (Fin.last m) k) := by
    rw [Finsupp.embDomain_single, Equiv.coe_toEmbedding, finSuccEquivLast_last]
  rw [h1]
  exact coeff_embDomain_rename _ p _

private theorem seriesNormalisation_lastEquiv_rename {κ : Type u} [Field κ] {m : ℕ}
    (a : MvPowerSeries (Fin m) κ) :
    seriesNormalisationLastEquiv κ m (rename (R := κ) (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) a) =
      PowerSeries.C a := by
  classical
  rw [seriesNormalisation_lastEquiv_apply, rename_rename]
  have hfun : (finSuccEquivLast (n := m)) ∘ (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) =
      (Function.Embedding.some : Fin m ↪ Option (Fin m)) := by
    funext i
    simp
  ext k x
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  simp only [hfun]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have h2 : x.optionElim 0 = Finsupp.embDomain (Function.Embedding.some) x := by
      ext y
      cases y <;> simp
    rw [h2]
    exact coeff_embDomain_rename _ a x
  · rw [if_neg hk, map_zero]
    apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have := congrArg (fun z : Option (Fin m) →₀ ℕ => z none) hy
    simp only [Finsupp.optionElim_apply_none] at this
    rw [Finsupp.mapDomain_of_notMem_range] at this
    · exact hk this.symm
    · rintro ⟨i, hi⟩
      cases hi

private def seriesNormalisationMapEquiv {R : Type*} [CommRing R] (τ : R ≃+* R) :
    PowerSeries R ≃+* PowerSeries R :=
  { PowerSeries.map (τ : R →+* R) with
    invFun := PowerSeries.map (τ.symm : R →+* R)
    left_inv := fun f => by ext n; simp [PowerSeries.coeff_map]
    right_inv := fun f => by ext n; simp [PowerSeries.coeff_map] }

private theorem seriesNormalisation_mapEquiv_C {R : Type*} [CommRing R] (τ : R ≃+* R) (a : R) :
    seriesNormalisationMapEquiv τ (PowerSeries.C a) = PowerSeries.C (τ a) :=
  show PowerSeries.map (τ : R →+* R) (PowerSeries.C a) = _ from PowerSeries.map_C (τ : R →+* R) a

private theorem seriesNormalisation_rename_congr {σ τ' : Type*} [Finite σ] {κ : Type u} [Field κ]
    (f g : σ ↪ τ') (h : ∀ i, f i = g i) (p : MvPowerSeries σ κ) :
    rename (R := κ) f p = rename g p := by
  have : f = g := Function.Embedding.ext h
  subst this
  rfl

private theorem seriesNormalisation_aux {κ : Type u} [Field κ] (n : ℕ) :
    ∀ (r0 : Ideal (MvPowerSeries (Fin n) κ)), r0.IsPrime →
    ∃ (n' : ℕ) (hn : n' ≤ n) (τ : MvPowerSeries (Fin n) κ ≃+* MvPowerSeries (Fin n) κ),
      Function.Injective ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom) ∧
      ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom).IsIntegral := by

  have hbot : ∀ (n : ℕ) (r0 : Ideal (MvPowerSeries (Fin n) κ)), r0 = ⊥ →
      ∃ (n' : ℕ) (hn : n' ≤ n) (τ : MvPowerSeries (Fin n) κ ≃+* MvPowerSeries (Fin n) κ),
      Function.Injective ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom) ∧
      ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom).IsIntegral := by
    intro n r0 hr
    subst hr
    have hid : ∀ p : MvPowerSeries (Fin n) κ, rename (R := κ) (Fin.castLEEmb (le_refl n)) p = p := by
      intro p
      rw [seriesNormalisation_rename_congr (Fin.castLEEmb (le_refl n)) (Function.Embedding.refl _)
        (fun i => Fin.ext rfl) p]
      exact rename_id_apply p
    refine ⟨n, le_refl n, RingEquiv.refl _, ?_, ?_⟩
    · intro p q hpq
      change Ideal.Quotient.mk _ (rename (R := κ) (Fin.castLEEmb (le_refl n)) p) =
        Ideal.Quotient.mk _ (rename (R := κ) (Fin.castLEEmb (le_refl n)) q) at hpq
      rw [hid, hid, Ideal.Quotient.eq, Ideal.mem_comap, Ideal.mem_bot, RingEquiv.refl_apply,
        sub_eq_zero] at hpq
      exact hpq
    · apply RingHom.isIntegral_of_surjective
      intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨p, by simp⟩
  induction n with
  | zero =>
    intro r0 hr0
    apply hbot 0 r0
    rw [Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    apply hr0.ne_top
    apply Ideal.eq_top_of_isUnit_mem _ hg
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro hc
    apply hg0
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simpa using hc
  | succ m ih =>
    intro r0 hr0
    by_cases hr : r0 = ⊥
    · exact hbot _ r0 hr
    obtain ⟨g, hgr, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
    obtain ⟨θ, k, hk⟩ := seriesNormalisation_exists_ringEquiv g hg0
    let e := seriesNormalisationLastEquiv κ m
    let j : MvPowerSeries (Fin m) κ →+* MvPowerSeries (Fin (m + 1)) κ :=
      (rename (R := κ) (Fin.castSuccEmb : Fin m ↪ Fin (m + 1))).toRingHom
    have hej : ∀ a, e (j a) = PowerSeries.C ((RingEquiv.refl _) a) := fun a =>
      seriesNormalisation_lastEquiv_rename a
    let Q1 : Ideal (MvPowerSeries (Fin (m + 1)) κ) := r0.comap θ.symm
    have hQ1 : Q1.IsPrime := Ideal.comap_isPrime _ _

    have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) κ)) (MvPowerSeries (Fin m) κ) := by
      rw [LargeCharacteristic.mvPowerSeries_maximalIdeal_eq]
      infer_instance
    have hres : (e (θ g)).map (residue (MvPowerSeries (Fin m) κ)) ≠ 0 := by
      intro h0
      apply hk
      have h1 := congrArg (PowerSeries.coeff k) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal,
        mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h1
      rw [← seriesNormalisation_constantCoeff_lastEquiv k (θ g)]
      exact h1
    obtain ⟨W, h, hWh⟩ := PowerSeries.exists_isWeierstrassFactorization hres
    let I : Ideal (PowerSeries (MvPowerSeries (Fin m) κ)) := Q1.comap e.symm
    have hθg : e (θ g) ∈ I := by
      simp only [I, Q1, Ideal.mem_comap, RingEquiv.symm_apply_apply]
      exact hgr
    have hWI : (W : PowerSeries (MvPowerSeries (Fin m) κ)) ∈ I := by
      obtain ⟨u, hu⟩ := hWh.isUnit
      have hW : (W : PowerSeries (MvPowerSeries (Fin m) κ)) = e (θ g) * ↑u⁻¹ := by
        rw [hWh.eq_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [hW]
      exact Ideal.mul_mem_right _ _ hθg
    have hint1 := seriesNormalisation_isIntegral_comap (RingEquiv.refl _) e j PowerSeries.C hej I
      (seriesNormalisation_isIntegral_of_distinguished W hWh.isDistinguishedAt I hWI)
    have hIQ : I.comap e = Q1 := by
      ext x
      simp only [I, Ideal.mem_comap, RingEquiv.symm_apply_apply]
    rw [hIQ] at hint1

    let P : Ideal (MvPowerSeries (Fin m) κ) := Q1.comap j
    have hP : P.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨n'', hn'', τ', hinj, hint⟩ := ih P hP
    let τ'' : MvPowerSeries (Fin (m + 1)) κ ≃+* MvPowerSeries (Fin (m + 1)) κ :=
      e.trans ((seriesNormalisationMapEquiv τ').trans e.symm)
    have hτj : ∀ a, τ'' (j a) = j (τ' a) := by
      intro a
      simp only [τ'', RingEquiv.trans_apply]
      rw [hej a, RingEquiv.refl_apply, seriesNormalisation_mapEquiv_C, RingEquiv.symm_apply_eq]
      exact (hej (τ' a)).symm
    let Q : Ideal (MvPowerSeries (Fin (m + 1)) κ) := Q1.comap τ''
    have hQint : ((Ideal.Quotient.mk Q).comp j).IsIntegral :=
      seriesNormalisation_isIntegral_comap τ' τ'' j j hτj Q1 hint1
    have hcomap : Q.comap j = P.comap τ' :=
      seriesNormalisation_comap_comap τ' τ'' j j hτj Q1
    rw [← hcomap] at hinj hint
    have hr0Q : r0.comap (τ''.trans θ.symm) = Q := by
      ext x
      simp only [Q, Q1, Ideal.mem_comap, RingEquiv.trans_apply]
    refine ⟨n'', hn''.trans (Nat.le_succ m), τ''.trans θ.symm, ?_⟩
    rw [hr0Q]
    have hren : (rename (R := κ) (Fin.castLEEmb (hn''.trans (Nat.le_succ m)))).toRingHom =
        j.comp (rename (R := κ) (Fin.castLEEmb hn'')).toRingHom := by
      ext1 p
      show rename (R := κ) (Fin.castLEEmb (hn''.trans (Nat.le_succ m))) p =
        rename (R := κ) (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) (rename (R := κ) (Fin.castLEEmb hn'') p)
      rw [rename_rename]
      exact seriesNormalisation_rename_congr (Fin.castLEEmb (hn''.trans (Nat.le_succ m)))
        ((Fin.castLEEmb hn'').trans Fin.castSuccEmb) (fun i => Fin.ext rfl) p
    have hfac : (Ideal.Quotient.mk Q).comp
        (rename (R := κ) (Fin.castLEEmb (hn''.trans (Nat.le_succ m)))).toRingHom =
        (Ideal.quotientMap Q j le_rfl).comp
          ((Ideal.Quotient.mk (Q.comap j)).comp (rename (R := κ) (Fin.castLEEmb hn'')).toRingHom) := by
      rw [hren, ← RingHom.comp_assoc, ← RingHom.comp_assoc, Ideal.quotientMap_comp_mk le_rfl]
    rw [hfac]
    refine ⟨?_, ?_⟩
    · rw [RingHom.coe_comp]
      exact Ideal.quotientMap_injective.comp hinj
    · have hqm : (Ideal.quotientMap Q j le_rfl).IsIntegral :=
        RingHom.IsIntegral.tower_top (Ideal.Quotient.mk (Q.comap j)) _
          (by rw [Ideal.quotientMap_comp_mk le_rfl]; exact hQint)
      exact RingHom.IsIntegral.trans _ _ hint hqm

theorem seriesNormalisation_exists {κ : Type u} [Field κ] (n : ℕ)
    (r0 : Ideal (MvPowerSeries (Fin n) κ)) [r0.IsPrime] :
    ∃ (n' : ℕ) (hn : n' ≤ n) (τ : MvPowerSeries (Fin n) κ ≃+* MvPowerSeries (Fin n) κ),
      Function.Injective ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom) ∧
      ((Ideal.Quotient.mk (r0.comap τ)).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom).IsIntegral :=
  seriesNormalisation_aux n r0 inferInstance

end LargeCharacteristic.Mixed

end
