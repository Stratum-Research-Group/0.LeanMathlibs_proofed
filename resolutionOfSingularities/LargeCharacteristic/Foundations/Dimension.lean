import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem ringKrullDim_eq_of_isIntegral {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (h : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · refine iSup_le fun l ↦ ?_
    obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
      l.head.asIdeal (⊥ : Ideal B) (by
        change Ideal.comap (algebraMap A B) ⊥ ≤ l.head.asIdeal
        rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp h]; exact bot_le)
    have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
    intro P Q hPQ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPQ ⊢
    exact Ideal.IsIntegral.comap_lt_comap hPQ

private lemma mvPowerSeries_sub_C_mem_span (k : Type*) [Field k] :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin n) k),
      f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k))
  | 0, f => by
    have : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) = 0 := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp
    rw [this]
    exact Ideal.zero_mem _
  | n + 1, f => by
    let e := MvPowerSeries.finSuccEquiv k n
    let F := e f
    let c := PowerSeries.constantCoeff F
    let s := PowerSeries.mk fun p => PowerSeries.coeff (p + 1) F
    have hFeq : F = PowerSeries.X * s + PowerSeries.C c := PowerSeries.eq_X_mul_shift_add_const F
    let φ : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin (n + 1)) k :=
      e.symm.toRingHom.comp PowerSeries.C
    have hφC : ∀ a : k, φ (MvPowerSeries.C a) = MvPowerSeries.C a := fun a =>
      RingHom.congr_fun (MvPowerSeries.finSuccEquiv_comp_C (R := k) (n := n)) a
    have hφX : ∀ j : Fin n, φ (MvPowerSeries.X j) = MvPowerSeries.X j.succ := by
      intro j
      change e.symm (PowerSeries.C (MvPowerSeries.X j)) = MvPowerSeries.X j.succ
      rw [AlgEquiv.symm_apply_eq]
      exact (MvPowerSeries.finSuccEquiv_X_succ j).symm
    have hX0 : e.symm PowerSeries.X = MvPowerSeries.X 0 := by
      rw [AlgEquiv.symm_apply_eq]
      exact (MvPowerSeries.finSuccEquiv_X_zero).symm
    have hconst : MvPowerSeries.constantCoeff f = MvPowerSeries.constantCoeff c := by
      have h := MvPowerSeries.coeff_coeff_finSuccEquiv (R := k) f (k := 0) (x := 0)
      rw [Finsupp.cons_zero_zero] at h
      simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      exact h.symm
    have hf : f = MvPowerSeries.X 0 * e.symm s + φ c := by
      have h1 : f = e.symm F := (e.symm_apply_apply f).symm
      rw [h1, hFeq, map_add, map_mul, hX0]
      rfl
    have ih := mvPowerSeries_sub_C_mem_span k n c
    have hmap : φ (c - MvPowerSeries.C (MvPowerSeries.constantCoeff c)) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)) := by
      have h1 := Ideal.mem_map_of_mem φ ih
      rw [Ideal.map_span] at h1
      refine Ideal.span_mono ?_ h1
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.succ, (hφX j).symm⟩
    rw [map_sub, hφC] at hmap
    have h0 : MvPowerSeries.X 0 * e.symm s ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
    have h2 : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) =
        MvPowerSeries.X 0 * e.symm s + (φ c - MvPowerSeries.C (MvPowerSeries.constantCoeff c)) := by
      rw [hconst]
      nth_rewrite 1 [hf]
      ring
    rw [h2]
    exact Ideal.add_mem _ h0 hmap

lemma mvPowerSeries_maximalIdeal_eq (k : Type*) [Field k] (n : ℕ) :
    maximalIdeal (MvPowerSeries (Fin n) k) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)) := by
  apply le_antisymm
  · intro f hf
    have h0 : MvPowerSeries.constantCoeff f = 0 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not] at hf
      exact hf
    have h := mvPowerSeries_sub_C_mem_span k n f
    rwa [h0, map_zero, sub_zero] at h
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero

private lemma mvPowerSeries_spanFinrank_le (k : Type*) [Field k] (n : ℕ) :
    (maximalIdeal (MvPowerSeries (Fin n) k)).spanFinrank ≤ n := by
  rw [mvPowerSeries_maximalIdeal_eq]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp

private lemma mvPowerSeries_fin_ge (k : Type*) [Field k] :
    ∀ n : ℕ, (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) k)
  | 0 => by simpa using (ringKrullDim_nonneg_of_nontrivial (R := MvPowerSeries (Fin 0) k))
  | n + 1 => by
    have h1 := ringKrullDim_succ_le_ringKrullDim_powerseries (R := MvPowerSeries (Fin n) k)
    rw [← ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k n).toRingEquiv] at h1
    have h2 := mvPowerSeries_fin_ge k n
    calc ((n + 1 : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by norm_cast
      _ ≤ ringKrullDim (MvPowerSeries (Fin n) k) + 1 := add_le_add h2 le_rfl
      _ ≤ _ := h1

private lemma mvPowerSeries_fin_eq (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) = n := by
  refine le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_) (mvPowerSeries_fin_ge k n)
  exact_mod_cast mvPowerSeries_spanFinrank_le k n

private lemma mvPowerSeries_fin_regular (k : Type*) [Field k] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) k) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [mvPowerSeries_fin_eq]
  exact_mod_cast mvPowerSeries_spanFinrank_le k n

theorem ringKrullDim_mvPowerSeries (σ k : Type*) [Fintype σ] [Field k] :
    ringKrullDim (MvPowerSeries σ k) = Fintype.card σ := by
  rw [ringKrullDim_eq_of_ringEquiv
    (MvPowerSeries.renameEquiv k (Fintype.equivFin σ)).toRingEquiv]
  exact mvPowerSeries_fin_eq k _

theorem isRegularLocalRing_mvPowerSeries (σ k : Type*) [Fintype σ] [Field k] :
    IsRegularLocalRing (MvPowerSeries σ k) := by
  have : IsRegularLocalRing (MvPowerSeries (Fin (Fintype.card σ)) k) := mvPowerSeries_fin_regular k _
  exact IsRegularLocalRing.of_ringEquiv
    (MvPowerSeries.renameEquiv k (Fintype.equivFin σ)).symm.toRingEquiv

section Completion

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

private lemma completion_map_pow {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    (MvPolynomial.idealOfVars (Fin e) O ^ n).map (MvPolynomial.aeval t) = maximalIdeal O ^ n := by
  rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← ht, ← Set.range_comp]
  congr 3
  ext i
  simp

private lemma completion_le_comap {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    MvPolynomial.idealOfVars (Fin e) O ^ n ≤
      (maximalIdeal O ^ n).comap (MvPolynomial.aeval t).toRingHom := by
  intro x hx
  rw [Ideal.mem_comap]
  rw [← completion_map_pow O t ht n]
  exact Ideal.mem_map_of_mem _ hx

private def completionLevel {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    MvPowerSeries (Fin e) O →+* O ⧸ maximalIdeal O ^ n :=
  (Ideal.quotientMap (maximalIdeal O ^ n) (MvPolynomial.aeval t).toRingHom
    (completion_le_comap O t ht n)).comp (MvPowerSeries.truncTotalAlgHom (Fin e) O n).toRingHom

private lemma completionLevel_apply {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) (p : MvPowerSeries (Fin e) O) :
    completionLevel O t ht n p =
      Ideal.Quotient.mk _ (MvPolynomial.aeval t (MvPowerSeries.truncTotal n p)) := by
  simp [completionLevel]

private lemma completionLevel_compat {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal O) hle).comp (completionLevel O t ht n) =
      completionLevel O t ht k := by
  ext p
  rw [RingHom.comp_apply, completionLevel_apply, completionLevel_apply]
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact completion_le_comap O t ht k
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl p)

private def completionMap {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) :
    MvPowerSeries (Fin e) O →+* AdicCompletion (maximalIdeal O) O :=
  AdicCompletion.liftRingHom (maximalIdeal O) (completionLevel O t ht)
    (fun hle ↦ completionLevel_compat O t ht hle)

private lemma completionMap_surjective {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) :
    Function.Surjective (completionMap O t ht) := by
  intro a
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal O) O a
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := O) t) :=
    fun b ↦ ⟨MvPolynomial.C b, by simp⟩
  have hP : ∀ n, ∃ P ∈ MvPolynomial.idealOfVars (Fin e) O ^ n,
      MvPolynomial.aeval t P = c.val (n + 1) - c.val n := by
    intro n
    have h1 : c.val (n + 1) - c.val n ∈ maximalIdeal O ^ n := by
      have h2 := c.property (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h2
      rw [← neg_sub]
      exact neg_mem h2
    rw [← completion_map_pow O t ht n] at h1
    obtain ⟨P, hP, hPe⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    exact ⟨P, hP, hPe⟩
  choose P hPmem hPeval using hP
  let Q : ℕ → MvPolynomial (Fin e) O :=
    fun n ↦ MvPolynomial.C (c.val 0) + ∑ i ∈ Finset.range n, P i
  have hQsucc : ∀ n, Q (n + 1) = Q n + P n := by
    intro n
    simp only [Q, Finset.sum_range_succ, add_assoc]
  have hQeval : ∀ n, MvPolynomial.aeval t (Q n) = c.val n := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih => rw [hQsucc, map_add, ih, hPeval]; ring
  have hQ : ∀ n, Q n ≡ Q (n + 1)
      [SMOD (MvPolynomial.idealOfVars (Fin e) O ^ n • ⊤ : Submodule (MvPolynomial (Fin e) O)
        (MvPolynomial (Fin e) O))] := by
    intro n
    rw [SModEq.sub_mem, hQsucc, smul_eq_mul, Ideal.mul_top]
    have : Q n - (Q n + P n) = -P n := by ring
    rw [this]
    exact neg_mem (hPmem n)
  let q := AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ Q hQ)
  refine ⟨(MvPowerSeries.toAdicCompletionAlgEquiv (Fin e) O).symm q, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completionMap, AdicCompletion.evalₐ_liftRingHom, completionLevel_apply,
    AdicCompletion.evalₐ_mk, ← hQeval n, Ideal.Quotient.eq, ← map_sub]
  apply completion_le_comap O t ht n
  have h3 := congrArg (fun x ↦ x.val n)
    ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin e) O).apply_symm_apply q)
  simp only [MvPowerSeries.toAdicCompletionAlgEquiv_apply,
    MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal, q] at h3
  have h4 := (Submodule.Quotient.eq _).mp h3
  simpa [smul_eq_mul, Ideal.mul_top] using h4

theorem completion_isNoetherianRing (p : ℕ) [Fact p.Prime] [CharP O p] :
    IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := by
  obtain ⟨e, t, ht⟩ :=
    (Submodule.fg_iff_exists_fin_generating_family).mp (maximalIdeal O).fg_of_isNoetherianRing
  exact isNoetherianRing_of_surjective _ _ (completionMap O t ht) (completionMap_surjective O t ht)

theorem completion_isLocalRing (p : ℕ) [Fact p.Prime] [CharP O p] : IsLocalRing (AdicCompletion (maximalIdeal O) O) := by
  infer_instance

theorem completion_ringKrullDim (p : ℕ) [Fact p.Prime] [CharP O p] :
    ringKrullDim (AdicCompletion (maximalIdeal O) O) = ringKrullDim O := by
  have := completion_isNoetherianRing O p
  have hlo : (maximalIdeal (AdicCompletion (maximalIdeal O) O)).LiesOver (maximalIdeal O) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap O (AdicCompletion (maximalIdeal O) O))).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal O)
    (maximalIdeal (AdicCompletion (maximalIdeal O) O))
  rw [← AdicCompletion.maximalIdeal_eq_map, Ideal.map_quotient_self, Ideal.height_bot,
    add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

theorem completion_isRegularLocalRing_iff (p : ℕ) [Fact p.Prime] [CharP O p] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal O) O) ↔ IsRegularLocalRing O := by
  have := completion_isNoetherianRing O p
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, AdicCompletion.spanFinrank_maximalIdeal_eq,
    completion_ringKrullDim O p]

end Completion

section FiniteType

variable {k C : Type*} [Field k] [CommRing C] [IsDomain C] [Algebra k C]
  [Algebra.FiniteType k C]

private lemma finiteType_ringKrullDim_eq {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] C)
    (hinj : Function.Injective g) (hint : g.IsIntegral) : ringKrullDim C = s := by
  let _ : Algebra (MvPolynomial (Fin s) k) C := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) C := ⟨fun x => hint x⟩
  rw [← ringKrullDim_eq_of_isIntegral (A := MvPolynomial (Fin s) k) (B := C) (by exact hinj)]
  simp [ringKrullDim_eq_zero_of_field]

private lemma finiteType_trdeg_eq {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] C)
    (hinj : Function.Injective g) (hint : g.IsIntegral) :
    Algebra.trdeg k C = s := by
  let _ : Algebra (MvPolynomial (Fin s) k) C := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) C := ⟨fun x => hint x⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) C :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : FaithfulSMul k (MvPolynomial (Fin s) k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  have : FaithfulSMul (MvPolynomial (Fin s) k) C :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by exact hinj)
  have key := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) C
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := C)] at key
  simp only [Cardinal.lift_zero, add_zero, Cardinal.mk_fin, Cardinal.lift_natCast] at key
  exact Cardinal.lift_eq_nat_iff.mp key.symm

theorem ringKrullDim_le_of_algebraicIndependent (e : ℕ)
    (h : ∀ s : Finset C, AlgebraicIndependent k (Subtype.val : ↥(s : Set C) → C) → s.card ≤ e) :
    ringKrullDim C ≤ e := by
  classical
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k C
  rw [finiteType_ringKrullDim_eq g hinj hint]
  have hy : AlgebraicIndependent k (⇑g ∘ MvPolynomial.X) :=
    (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  let T : Finset C := Finset.univ.image (⇑g ∘ MvPolynomial.X)
  have hT : (T : Set C) = Set.range (⇑g ∘ MvPolynomial.X) := by ext; simp [T]
  have hind : AlgebraicIndependent k (Subtype.val : ↥(T : Set C) → C) := by
    rw [hT]; exact hy.to_subtype_range
  have hcard : T.card = s := by
    rw [Finset.card_image_of_injective _ hy.injective]; simp
  have := h T hind
  exact_mod_cast hcard ▸ this

theorem le_ringKrullDim_of_algebraicIndependent {r : ℕ} (x : Fin r → C)
    (hx : AlgebraicIndependent k x) : (r : WithBot ℕ∞) ≤ ringKrullDim C := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k C
  rw [finiteType_ringKrullDim_eq g hinj hint]
  have h1 := hx.lift_cardinalMk_le_trdeg
  rw [finiteType_trdeg_eq g hinj hint] at h1
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_le] at h1
  exact_mod_cast h1

theorem height_add_ringKrullDim_quotient_le (q : Ideal C) [q.IsPrime] :
    (q.height : WithBot ℕ∞) + ringKrullDim (C ⧸ q) ≤ ringKrullDim C := by
  let P : PrimeSpectrum C := ⟨q, inferInstance⟩
  have h1 : q.height = Order.height P := PrimeSpectrum.height_eq_orderHeight P
  have hZ : PrimeSpectrum.zeroLocus (q : Set C) = Set.Ici P := by
    ext y
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe,
      ← PrimeSpectrum.asIdeal_le_asIdeal, P]
  have h2 : ringKrullDim (C ⧸ q) = (Order.coheight P : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, hZ]
  rw [h1, h2, ← WithBot.coe_add, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) P)

end FiniteType

private lemma quotient_lt_of_add_one_le {x y : WithBot ℕ∞} (h : x + 1 ≤ y) (hy : y < ⊤)
    (hy0 : y ≠ ⊥) : x < y := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_lt_iff_ne_bot.mpr hy0
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd rfl hy0
    | coe b =>
      rw [← WithBot.coe_top, WithBot.coe_lt_coe] at hy
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h
      have ha : a ≠ ⊤ := by
        rintro rfl
        simp at h
        exact absurd h hy.ne
      exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (ENat.lt_add_one_iff ha |>.mpr le_rfl) h)

theorem ringKrullDim_quotient_lt {V : Type*} [CommRing V] [IsDomain V] (a : Ideal V)
    (ha : a ≠ ⊥) (hV : ringKrullDim V < ⊤) : ringKrullDim (V ⧸ a) < ringKrullDim V := by
  obtain ⟨r, hra, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  have hr : r ∈ nonZeroDivisors V := mem_nonZeroDivisors_of_ne_zero hr0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  have hle : Ideal.span {r} ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hra
  have h2 : ringKrullDim (V ⧸ a) ≤ ringKrullDim (V ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim V := ringKrullDim_nonneg_of_nontrivial
  refine quotient_lt_of_add_one_le (le_trans (by gcongr) h1) hV ?_
  intro hb
  rw [hb] at h0
  simp at h0

end LargeCharacteristic

end
