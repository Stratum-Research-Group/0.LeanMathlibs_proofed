import LargeCharacteristic.Mixed.LogGerm.Mu
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Invariant.TaySplit
import LargeCharacteristic.Descent.GenericPsi

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem muUnits_logSymbol_units {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ) :
    ∀ (k : ℕ) (f : Fin k → R) (v : Fin k → Rˣ) (M : Type u) [AddCommGroup M] [Module R M],
      logSymbol ρ (List.ofFn fun i => (v i : R) * f i) M = logSymbol ρ (List.ofFn f) M
  | 0, f, v, M, _, _ => by simp only [List.ofFn_zero]
  | k + 1, f, v, M, _, _ => by
    have hspan : Ideal.span {(v 0 : R) * f 0} = Ideal.span {f 0} :=
      Ideal.span_singleton_mul_left_unit (v 0).isUnit _
    have htor : Submodule.torsionBy R M ((v 0 : R) * f 0) = Submodule.torsionBy R M (f 0) := by
      ext x
      rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, mul_smul,
        (v 0).isUnit.smul_eq_zero]
    simp only [List.ofFn_succ, logSymbol]
    rw [hspan, htor, muUnits_logSymbol_units ρ k (fun i => f i.succ) (fun i => v i.succ),
      muUnits_logSymbol_units ρ k (fun i => f i.succ) (fun i => v i.succ)]

private theorem muUnits_genericRank_congr {W V : Type u} [CommRing W] [IsDomain W] [CommRing V]
    [IsDomain V] (F : W ≃+* V) {E E' : Type u} [AddCommGroup E] [Module W E] [AddCommGroup E']
    [Module V E'] (j : E ≃+ E') (h : ∀ (w : W) (x : E), j (w • x) = F w • j x) :
    genericRank W E = genericRank V E' := by
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv F j F.bijective h]

private theorem muUnits_map_pow_le {σ κ S : Type*} [Fintype σ] [Field κ] [CommRing S]
    (I : Ideal S) (Φ : MvPowerSeries σ κ →+* S) (hΦ : ∀ v, Φ (MvPowerSeries.X v) ∈ I) (N : ℕ) :
    (seriesMaximalIdeal σ κ ^ N).map Φ ≤ I ^ N := by
  rw [seriesMaximalIdeal_eq, Descent.genericPsi_maximalIdeal_eq_span, Ideal.map_pow, Ideal.map_span]
  refine Ideal.pow_right_mono ?_ N
  rw [Ideal.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact hΦ v

private theorem muUnits_split_bijective (ζ ϑ K : Type*) [CommRing K] :
    Function.Bijective (riTaySplit ζ ϑ K) := by
  constructor
  · intro f g h
    refine MvPowerSeries.ext fun d => ?_
    have := congrArg (fun F => MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp d).2
      (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp d).1 F)) h
    simpa only [riTaySplit_coeff, Prod.mk.eta, AddEquiv.symm_apply_apply] using this
  · intro H
    refine ⟨(show MvPowerSeries (ζ ⊕ ϑ) K from fun d =>
      MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp d).2
        (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp d).1 H)), ?_⟩
    refine MvPowerSeries.ext fun bz => MvPowerSeries.ext fun bv => ?_
    rw [riTaySplit_coeff]
    show MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv))).2
      (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv))).1 H) = _
    rw [AddEquiv.apply_symm_apply]

private theorem muUnits_reduction_congr {D : Type u} [CommRing D] [IsLocalRing D] {J J' : Ideal D}
    (h : J = J') {n : ℕ} (t : Fin n → D) (M : ℕ)
    (H : (maximalIdeal D).map (Ideal.Quotient.mk J') ^ (M + 1) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk J' (t i)) *
        (maximalIdeal D).map (Ideal.Quotient.mk J') ^ M) :
    (maximalIdeal D).map (Ideal.Quotient.mk J) ^ (M + 1) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk J (t i)) *
        (maximalIdeal D).map (Ideal.Quotient.mk J) ^ M := by
  subst h
  exact H

private theorem muUnits_finite {V S : Type u} [CommRing V] [CommRing S] (I : Ideal V) (hI : I.FG)
    [IsAdicComplete I V] (ψ ψ' : V →+* S) (hψ : ψ.Finite)
    (hE : ⨅ N : ℕ, (I.map ψ') ^ N = ⊥) (hdiff : ∀ a, ψ a - ψ' a ∈ I.map ψ') : ψ'.Finite := by
  obtain ⟨m, g, hg⟩ : ∃ (m : ℕ) (g : Fin m → S), ∀ x : S,
      ∃ a : Fin m → V, ∑ i, ψ (a i) * g i = x := by
    let := ψ.toAlgebra
    have : Module.Finite V S := hψ
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := V) (M := S)
    refine ⟨m, g, fun x => ?_⟩
    have hx : x ∈ Submodule.span V (Set.range g) := hg ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 hx
    exact ⟨a, by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using ha⟩
  let := ψ'.toAlgebra
  have hsmul : ∀ (a : V) (x : S), a • x = ψ' a * x := fun a x => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have htop : ∀ (J : Ideal V) (x : S), x ∈ J • (⊤ : Submodule V S) ↔ x ∈ J.map ψ' :=
    fun J x => by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, RingHom.algebraMap_toAlgebra]
  have hspan := completeNakayama_span_eq_top (S := V) (E := S) I hI ?_ g ?_
  · show Module.Finite V S
    exact ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspan]⟩⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hx' : x ∈ ⨅ N : ℕ, (I.map ψ') ^ N := (Submodule.mem_iInf _).2 fun N => by
      rw [← Ideal.map_pow, ← htop]
      exact hx N
    rw [hE, Ideal.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact hx'
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := hg x
    have hsum : ∑ i, ψ (a i) * g i = ∑ i, a i • g i + ∑ i, (ψ (a i) - ψ' (a i)) * g i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul]
      ring
    rw [hsum]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
    rw [htop]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hdiff (a i))

private theorem muUnits_core {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] {κ : Type u} [Field κ] {n : ℕ} {T : Type} [Fintype T]
    (ψ : MvPowerSeries (Fin n ⊕ T) κ →+* S) (hinj : Function.Injective ψ) (hfin : ψ.Finite)
    (hX : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal S) (u : T → Sˣ) :
    ∃ ψ' : MvPowerSeries (Fin n ⊕ T) κ →+* S, Function.Injective ψ' ∧ ψ'.Finite ∧
      (∀ a, ψ' (MvPowerSeries.C a) = ψ (MvPowerSeries.C a)) ∧
      (∀ i, ψ' (MvPowerSeries.X (Sum.inl i)) = ψ (MvPowerSeries.X (Sum.inl i))) ∧
      (∀ k, ψ' (MvPowerSeries.X (Sum.inr k)) = (u k : S) * ψ (MvPowerSeries.X (Sum.inr k))) ∧
      (letI := ψ'.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) =
        (letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) := by
  let y : Fin n ⊕ T → S := Sum.elim (fun i => ψ (MvPowerSeries.X (Sum.inl i)))
    (fun k => (u k : S) * ψ (MvPowerSeries.X (Sum.inr k)))
  have hy : ∀ v, y v ∈ maximalIdeal S := by
    rintro (i | k)
    · exact hX _
    · exact Ideal.mul_mem_left _ _ (hX _)
  obtain ⟨ψ', ⟨hψ'C, hψ'X, hψ'pow⟩, -⟩ :=
    substitution_existsUnique (σ := Fin n ⊕ T) (k := κ) (ψ.comp MvPowerSeries.C) (maximalIdeal S)
      y hy
  have hCeq : ∀ a : κ, ψ' (MvPowerSeries.C a) = ψ (MvPowerSeries.C a) := fun a =>
    RingHom.congr_fun hψ'C a
  have hXl : ∀ i, ψ' (MvPowerSeries.X (Sum.inl i)) = ψ (MvPowerSeries.X (Sum.inl i)) :=
    fun i => hψ'X (Sum.inl i)
  have hXr : ∀ k, ψ' (MvPowerSeries.X (Sum.inr k)) = (u k : S) * ψ (MvPowerSeries.X (Sum.inr k)) :=
    fun k => hψ'X (Sum.inr k)

  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ))
      (MvPowerSeries (Fin n ⊕ T) κ) := Descent.genericPsi_isAdicComplete
  have hIfg : (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).FG := by
    rw [Descent.genericPsi_maximalIdeal_eq_span]
    exact Submodule.fg_span (Set.finite_range _)
  have hle : (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).map ψ' ≤ maximalIdeal S := by
    have h1 := hψ'pow 1
    rwa [pow_one, pow_one, seriesMaximalIdeal_eq] at h1
  have hE : ⨅ N : ℕ, ((maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).map ψ') ^ N = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S)
      (maximalIdeal.isMaximal _).ne_top]
    exact iInf_mono fun N => Ideal.pow_right_mono hle N
  have hdiff : ∀ a, ψ a - ψ' a ∈ (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).map ψ' := by
    intro a
    have ha : a - MvPowerSeries.C (MvPowerSeries.constantCoeff a) ∈
        maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ) := by
      rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, map_sub, MvPowerSeries.constantCoeff_C,
        sub_self]
    have h1 : ψ a - ψ' a = ψ (a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)) -
        ψ' (a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)) := by
      rw [map_sub, map_sub, hCeq]
      ring
    have hle2 : (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).map ψ ≤
        (maximalIdeal (MvPowerSeries (Fin n ⊕ T) κ)).map ψ' := by
      rw [Descent.genericPsi_maximalIdeal_eq_span, Ideal.map_span, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rcases v with i | k
      · rw [← hXl]
        exact Ideal.subset_span ⟨_, ⟨Sum.inl i, rfl⟩, rfl⟩
      · have hk : ψ (MvPowerSeries.X (Sum.inr k)) =
            (((u k)⁻¹ : Sˣ) : S) * ψ' (MvPowerSeries.X (Sum.inr k)) := by
          rw [hXr, Units.inv_mul_cancel_left]
        rw [hk]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨Sum.inr k, rfl⟩, rfl⟩)
    rw [h1]
    exact Ideal.sub_mem _ (hle2 (Ideal.mem_map_of_mem ψ ha)) (Ideal.mem_map_of_mem ψ' ha)
  have hfin' : ψ'.Finite := muUnits_finite _ hIfg ψ ψ' hfin hE hdiff

  obtain ⟨τ⟩ : Nonempty (T ≃ Fin (Fintype.card T)) := ⟨Fintype.equivFin _⟩
  have : IsDomain (MvPowerSeries (Fin (Fintype.card T)) (MvPowerSeries (Fin n) κ)) :=
    NoZeroDivisors.to_isDomain _
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : MvPowerSeries (Fin n ⊕ T) κ ≃+*
      MvPowerSeries (Fin (Fintype.card T)) (MvPowerSeries (Fin n) κ), ∀ p, Θ p =
        riTaySplit (Fin (Fintype.card T)) (Fin n) κ (MvPowerSeries.rename
          ((Equiv.sumComm (Fin n) T).trans (Equiv.sumCongr τ (Equiv.refl (Fin n)))) p) :=
    ⟨(MvPowerSeries.renameEquiv κ ((Equiv.sumComm (Fin n) T).trans
      (Equiv.sumCongr τ (Equiv.refl (Fin n))))).toRingEquiv.trans (RingEquiv.ofBijective _
        (muUnits_split_bijective (Fin (Fintype.card T)) (Fin n) κ)), fun p => rfl⟩
  have hΘXr : ∀ k : T, Θ.symm (MvPowerSeries.X (τ k)) = MvPowerSeries.X (Sum.inr k) := by
    intro k
    rw [RingEquiv.symm_apply_eq, hΘ, MvPowerSeries.rename_X]
    exact (riTaySplit_X_inl (τ k)).symm
  have hΘXl : ∀ a : Fin n,
      Θ.symm (MvPowerSeries.C (MvPowerSeries.X a)) = MvPowerSeries.X (Sum.inl a) := by
    intro a
    rw [RingEquiv.symm_apply_eq, hΘ, MvPowerSeries.rename_X]
    exact (riTaySplit_X_inr a).symm
  have hΘC : ∀ b : κ, Θ.symm (MvPowerSeries.C (MvPowerSeries.C b)) = MvPowerSeries.C b := by
    intro b
    rw [RingEquiv.symm_apply_eq, hΘ, MvPowerSeries.rename_C]
    exact (riTaySplit_C b).symm
  have hr1 : ∀ χ : MvPowerSeries (Fin n ⊕ T) κ →+* S,
      (letI := Module.compHom S (χ.comp Θ.symm.toRingHom);
        genericRank (MvPowerSeries (Fin (Fintype.card T)) (MvPowerSeries (Fin n) κ)) S) =
      (letI := χ.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) := by
    intro χ
    let := Module.compHom S (χ.comp Θ.symm.toRingHom)
    let := χ.toModule
    exact muUnits_genericRank_congr Θ.symm (AddEquiv.refl S) fun w x => rfl
  have hsym : ∀ χ : MvPowerSeries (Fin n ⊕ T) κ →+* S, χ.Finite →
      (((letI := χ.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) : ℕ) : ℤ) =
      logSymbol (fun N _ _ => logRankVia ((χ.comp Θ.symm.toRingHom).comp MvPowerSeries.C) N)
        (List.ofFn fun i => χ (Θ.symm (MvPowerSeries.X i))) S := by
    intro χ hχ
    rw [← hr1 χ]
    have hfinχ : (χ.comp Θ.symm.toRingHom).Finite :=
      hχ.comp (RingHom.Finite.of_surjective _ Θ.symm.surjective)
    exact logRank_eq_symbol (χ.comp Θ.symm.toRingHom) _ (fun i => rfl) _ hfinχ
  have hCC : (ψ'.comp Θ.symm.toRingHom).comp MvPowerSeries.C =
      (ψ.comp Θ.symm.toRingHom).comp MvPowerSeries.C := by
    have hyl : ∀ a : Fin n, ψ (MvPowerSeries.X (Sum.inl a)) ∈ maximalIdeal S := fun a => hX _
    have hU := substitution_existsUnique (σ := Fin n) (k := κ) (ψ.comp MvPowerSeries.C)
      (maximalIdeal S) (fun a => ψ (MvPowerSeries.X (Sum.inl a))) hyl
    refine hU.unique ⟨?_, fun a => ?_, ?_⟩ ⟨?_, fun a => ?_, ?_⟩
    · ext b
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘC,
        hCeq]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘXl,
        hXl]
    · refine muUnits_map_pow_le _ _ fun a => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘXl,
        hXl]
      exact hX _
    · ext b
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘC]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘXl]
    · refine muUnits_map_pow_le _ _ fun a => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hΘXl]
      exact hX _
  have hunit : (fun i => ψ' (Θ.symm (MvPowerSeries.X i))) = fun i =>
      (u (τ.symm i) : S) * ψ (Θ.symm (MvPowerSeries.X i)) := by
    funext i
    have hi : (MvPowerSeries.X i : MvPowerSeries (Fin (Fintype.card T)) (MvPowerSeries (Fin n) κ)) =
        MvPowerSeries.X (τ (τ.symm i)) := by rw [Equiv.apply_symm_apply]
    rw [hi, hΘXr, hXr]
  have hrank : (letI := ψ'.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) =
      (letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) := by
    apply Nat.cast_injective (R := ℤ)
    rw [hsym ψ' hfin', hsym ψ hfin, hCC, hunit, muUnits_logSymbol_units]

  have hr0 : (letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ T) κ) S) ≠ 0 := by
    let := ψ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n ⊕ T) κ) S := hfin
    rw [Ne, genericRank_eq_zero_iff]
    rintro ⟨a, ha, hall⟩
    have h1 := hall 1
    rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at h1
    exact ha (hinj (by rw [h1, map_zero]))
  have hinj' : Function.Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    apply hr0
    rw [← hrank]
    let := ψ'.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n ⊕ T) κ) S := hfin'
    rw [genericRank_eq_zero_iff]
    exact ⟨a, hne, fun x => by rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ha, zero_mul]⟩
  exact ⟨ψ', hinj', hfin', hCeq, hXl, hXr, hrank⟩

private theorem muUnits_ranks_subset {D : Type u} [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D] {s : ℕ} {e e' : Fin s → D}
    (c : Fin s → Dˣ) (hem : ∀ k, e k ∈ maximalIdeal D) (he' : ∀ k, e' k = (c k : D) * e k) :
    logMuRanks D e ⊆ logMuRanks D e' := by
  rintro r ⟨j, κ, _, n, ψ, hdim, hinj, hfin, hcoef, ht, hz, ⟨t, htψ, M, hred⟩, rfl⟩
  have hj : Ideal.span {e' j} = Ideal.span {e j} := by
    rw [he']
    exact Ideal.span_singleton_mul_left_unit (c j).isUnit _
  have hS : Ideal.span (Set.range e') = Ideal.span (Set.range e) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [he']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have h := Ideal.mul_mem_left (Ideal.span (Set.range e')) (((c k)⁻¹ : Dˣ) : D)
        (Ideal.subset_span ⟨k, rfl⟩ : e' k ∈ Ideal.span (Set.range e'))
      rwa [he', Units.inv_mul_cancel_left] at h
  have hJ : Ideal.span {e j} ≠ ⊤ := fun h => (maximalIdeal.isMaximal D).ne_top
    (top_le_iff.1 (h ▸ Ideal.span_le.2 (Set.singleton_subset_iff.2 (hem j))))
  have hJ' : Ideal.span {e' j} ≠ ⊤ := by
    rw [hj]
    exact hJ
  let : IsLocalRing (D ⧸ Ideal.span {e j}) := sepFinite_quotient_isLocalRing _ hJ
  let : IsLocalRing (D ⧸ Ideal.span {e' j}) := sepFinite_quotient_isLocalRing _ hJ'
  have : IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e' j})) (D ⧸ Ideal.span {e' j}) :=
    sepFinite_quotient_isAdicComplete _ hJ'
  have hmS : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j})) =
      maximalIdeal (D ⧸ Ideal.span {e j}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmS' : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e' j})) =
      maximalIdeal (D ⧸ Ideal.span {e' j}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [hmS] at hcoef ht

  let q : (D ⧸ Ideal.span {e j}) ≃+* (D ⧸ Ideal.span {e' j}) := Ideal.quotEquivOfEq hj.symm
  have hq : ∀ x : D, q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := fun x =>
    Ideal.quotEquivOfEq_mk hj.symm x
  have hqm : ∀ x, q x ∈ maximalIdeal (D ⧸ Ideal.span {e' j}) ↔
      x ∈ maximalIdeal (D ⧸ Ideal.span {e j}) := fun x => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_map_iff q x]
  obtain ⟨ψ₀, hψ₀⟩ : ∃ f : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+*
      D ⧸ Ideal.span {e' j}, f = q.toRingHom.comp ψ := ⟨_, rfl⟩
  have hψ₀a : ∀ a, ψ₀ a = q (ψ a) := fun a => by rw [hψ₀]; rfl
  have hinj₀ : Function.Injective ψ₀ := by
    rw [hψ₀]
    exact q.injective.comp hinj
  have hfin₀ : ψ₀.Finite := by
    rw [hψ₀]
    exact (RingHom.Finite.of_surjective _ q.surjective).comp hfin
  have hz₀ : ∀ k : {k : Fin s // k ≠ j},
      ψ₀ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k.1) := fun k => by
    rw [hψ₀a, hz, hq]
  have hX₀ : ∀ v, ψ₀ (MvPowerSeries.X v) ∈ maximalIdeal (D ⧸ Ideal.span {e' j}) := by
    rintro (i | k)
    · rw [hψ₀a, hqm]
      exact ht i
    · rw [hz₀, ← hmS']
      exact Ideal.mem_map_of_mem _ (hem k.1)
  obtain ⟨ψ', hinj', hfin', hC', hl', hr', hrank'⟩ := muUnits_core ψ₀ hinj₀ hfin₀ hX₀
    (fun k => Units.map (Ideal.Quotient.mk (Ideal.span {e' j})).toMonoidHom (c k.1))
  have hrank₀ : (letI := ψ₀.toModule; genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ)
      (D ⧸ Ideal.span {e' j})) = (letI := ψ.toModule;
        genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ) (D ⧸ Ideal.span {e j})) := by
    let := ψ₀.toModule
    let := ψ.toModule
    symm
    refine muUnits_genericRank_congr (RingEquiv.refl _) q.toAddEquiv fun a x => ?_
    show q (ψ a * x) = ψ₀ a * q x
    rw [map_mul, hψ₀a]
  refine ⟨j, κ, inferInstance, n, ψ', hdim, hinj', hfin', fun z => ?_, fun i => ?_, fun k => ?_,
    ⟨t, fun i => ?_, M, ?_⟩, ?_⟩
  · rw [hmS']
    obtain ⟨b, hb, huniq⟩ := hcoef (q.symm z)
    have hiff : ∀ b' : κ, z - ψ' (MvPowerSeries.C b') ∈ maximalIdeal (D ⧸ Ideal.span {e' j}) ↔
        q.symm z - ψ (MvPowerSeries.C b') ∈ maximalIdeal (D ⧸ Ideal.span {e j}) := fun b' => by
      rw [← hqm, map_sub, RingEquiv.apply_symm_apply, hC', hψ₀a]
    exact ⟨b, (hiff b).2 hb, fun b' hb' => huniq b' ((hiff b').1 hb')⟩
  · rw [hmS', hl']
    exact hX₀ _
  · rw [hr', hz₀, he' k.1, map_mul]
    rfl
  · rw [hl', hψ₀a, ← htψ, hq]
  · exact muUnits_reduction_congr (J' := (Ideal.span (Set.range e)).radical) (by rw [hS]) t M hred
  · rw [hrank', hrank₀]

theorem logMu_unit_mul {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) (c : Fin s → Dˣ) :
    logMu D (fun j => (c j : D) * e j) = logMu D e := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  unfold logMu
  by_cases hs : s = 0
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs]
    congr 1
    refine Set.Subset.antisymm ?_ ?_
    · exact muUnits_ranks_subset (fun j => (c j)⁻¹)
        (fun k => Ideal.mul_mem_left _ _ (hD.mem_maximalIdeal k))
        (fun k => (Units.inv_mul_cancel_left (c k) (e k)).symm)
    · exact muUnits_ranks_subset c hD.mem_maximalIdeal fun k => rfl

end LargeCharacteristic.Mixed

end
