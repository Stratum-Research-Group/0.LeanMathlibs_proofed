import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.Specialization
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.LocalInvariant.LengthBounds

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

namespace LocalInvariant

theorem isCompletionAtPrime_map_ringEquiv {σ τ k κ κ' : Type*} [Fintype σ] [Fintype τ] [Field k]
    [Field κ] [Field κ'] {q : Ideal (MvPowerSeries σ k)} {θ : MvPowerSeries σ k →+* MvPowerSeries τ κ}
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) (e : κ ≃+* κ') :
    MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ') q
      ((MvPowerSeries.map (e : κ →+* κ')).comp θ) ∧
      (θ.Flat → ((MvPowerSeries.map (e : κ →+* κ')).comp θ).Flat) := by
  set M : MvPowerSeries τ κ →+* MvPowerSeries τ κ' := MvPowerSeries.map (e : κ →+* κ') with hM
  set M' : MvPowerSeries τ κ' →+* MvPowerSeries τ κ := MvPowerSeries.map (e.symm : κ' →+* κ)
    with hM'
  have hMM' : ∀ g, M' (M g) = g := fun g => by
    ext n
    simp [M, M']
  have hM'M : ∀ g, M (M' g) = g := fun g => by
    ext n
    simp [M, M']
  have hbij : Function.Bijective M :=
    ⟨Function.LeftInverse.injective hMM', Function.RightInverse.surjective hM'M⟩
  have hcomap : (seriesMaximalIdeal τ κ').comap M = seriesMaximalIdeal τ κ := by
    ext g
    simp [Ideal.mem_comap, mem_seriesMaximalIdeal, M, MvPowerSeries.constantCoeff_map]
  have hmap : (seriesMaximalIdeal τ κ).map M = seriesMaximalIdeal τ κ' := by
    rw [← hcomap]
    exact Ideal.map_comap_of_surjective M hbij.2 _
  have hpow : ∀ n : ℕ, ((seriesMaximalIdeal τ κ') ^ n).comap M = seriesMaximalIdeal τ κ ^ n :=
    fun n => by
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.comap_map_of_bijective M hbij
  obtain ⟨hc, hn⟩ := hθ
  refine ⟨⟨?_, fun n => ⟨fun y => ?_, fun a => ?_⟩⟩, fun hfl => ?_⟩
  · rw [← Ideal.comap_comap, hcomap, hc]
  · obtain ⟨a, s, hs, h⟩ := (hn n).1 (M' y)
    refine ⟨a, s, hs, ?_⟩
    have h' : M (θ s * M' y - θ a) ∈ seriesMaximalIdeal τ κ' ^ n := by
      rw [← Ideal.mem_comap, hpow]
      exact h
    rw [map_sub, map_mul, hM'M] at h'
    exact h'
  · rw [RingHom.comp_apply, ← Ideal.mem_comap, hpow]
    exact (hn n).2 a
  · exact RingHom.Flat.comp hfl (RingHom.Flat.of_bijective hbij)

private theorem semicontinuity_linearPart_sum {τ κ : Type*} [Fintype τ] [Field κ]
    {Z : τ → MvPowerSeries τ κ} (hZ : ∀ s, constantCoeff (Z s) = 0) (a : τ → MvPowerSeries τ κ) :
    linearPart (∑ s, a s * Z s) = ∑ s, constantCoeff (a s) • linearPart (Z s) := by
  have h := map_sum (linearPartMap τ κ) (fun s => a s * Z s) Finset.univ
  simp only [linearPartMap_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun s _ => specParams_linearPart_mul (a s) (Z s) (hZ s)

theorem isParameters_of_span_eq {τ κ : Type*} [Fintype τ] [Field κ] (Z : τ → MvPowerSeries τ κ)
    (hZ : Ideal.span (Set.range Z) = seriesMaximalIdeal τ κ) : IsParameters Z := by
  classical
  have hmem : ∀ s, Z s ∈ seriesMaximalIdeal τ κ := fun s => hZ ▸ Ideal.subset_span ⟨s, rfl⟩
  have hc : ∀ s, constantCoeff (Z s) = 0 := fun s => mem_seriesMaximalIdeal.1 (hmem s)
  refine ⟨hmem, ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro v _
    have hv : v = ∑ t, v t • linearPart (X t : MvPowerSeries τ κ) := by
      funext u
      simp [linearPart_X, Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    have hXt : (X t : MvPowerSeries τ κ) ∈ Ideal.span (Set.range Z) := hZ ▸ X_mem_seriesMaximalIdeal t
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hXt
    rw [← ha, semicontinuity_linearPart_sum hc]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · simp

theorem admissible_sub_mem_of_plusIdeal_le {D σ k ι : Type*} [CommRing D] [Fintype σ] [Field k]
    (φ : MvPowerSeries σ k →+* D) (x : ι → D) (f : MonicSystem (MvPowerSeries σ k) ι)
    (hroot : ∀ i, Polynomial.eval₂ φ (x i) (f.f i) = 0) {c : ι → MvPowerSeries σ k}
    {C : Centre σ k} (h : f.Admissible c C) (y : Ideal D) [y.IsPrime]
    (hy : C.plusIdeal.map φ ≤ y) (i : ι) : x i - φ (c i) ∈ y := by
  classical
  set z := x i - φ (c i) with hz
  set P := Polynomial.taylor (c i) (f.f i) with hP
  have hPdeg : P.natDegree = f.deg := by
    rw [hP, Polynomial.natDegree_taylor, f.natDegree_eq i]
  have hlead : P.coeff f.deg = 1 := by
    rw [← hPdeg]
    show P.leadingCoeff = 1
    rw [hP, Polynomial.leadingCoeff_taylor]
    exact f.monic i
  have heval : P.eval₂ φ z = 0 := by
    rw [← Polynomial.eval_map, hP, Polynomial.map_taylor, Polynomial.taylor_eval, hz,
      sub_add_cancel, Polynomial.eval_map]
    exact hroot i
  obtain ⟨a, ha0, ha1, hle⟩ := admissibleFacts_exists_small C.w
  have hsmall : ∀ j < f.deg, φ (P.coeff j) ∈ y := by
    intro j hj
    have hmem := h.2 i (f.deg - j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj.le] at hmem
    have h1 : (1 : ℝ) ≤ ((f.deg - j : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ f.deg - j by omega)
    have hplus : P.coeff j ∈ C.plusIdeal := by
      rw [← admissibleFacts_ideal_eq_plusIdeal C ha0 hle]
      exact C.ideal_antitone (ha1.trans h1) hmem
    exact hy (Ideal.mem_map_of_mem φ hplus)
  have hpow : z ^ f.deg ∈ y := by
    rw [Polynomial.eval₂_eq_sum_range, hPdeg, Finset.sum_range_succ, hlead, map_one, one_mul]
      at heval
    have hs : ∑ j ∈ Finset.range f.deg, φ (P.coeff j) * z ^ j ∈ y :=
      Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ (hsmall j (Finset.mem_range.1 hj))
    have e : z ^ f.deg = -(∑ j ∈ Finset.range f.deg, φ (P.coeff j) * z ^ j) :=
      eq_neg_of_add_eq_zero_right heval
    rw [e]
    exact y.neg_mem hs
  exact Ideal.IsPrime.mem_of_pow_mem ‹_› _ hpow

theorem exists_sub_mem_span_sub {V D ι : Type*} [CommRing V] [CommRing D] (φ : V →+* D)
    (x : ι → D) (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x)) (c : ι → V) (d : D) :
    ∃ v : V, d - φ v ∈ Ideal.span (Set.range fun i => x i - φ (c i)) := by
  obtain ⟨p, rfl⟩ := hx d
  set I := Ideal.span (Set.range fun i => x i - φ (c i)) with hI
  refine ⟨MvPolynomial.eval c p, ?_⟩
  rw [← Ideal.Quotient.eq]
  have h1 : (Ideal.Quotient.mk I).comp (MvPolynomial.eval₂Hom φ x) =
      (Ideal.Quotient.mk I).comp (φ.comp (MvPolynomial.eval c)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.eval_X]
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  exact congrArg (fun f => f p) h1

private theorem plusIdeal_linearPart_eq_zero {σ k : Type*} [Fintype σ] [Field k] (T : Set σ)
    {s : σ} (hs : s ∉ T) {g : MvPowerSeries σ k}
    (hg : g ∈ Ideal.span ((X : σ → MvPowerSeries σ k) '' T)) : linearPart g s = 0 := by
  classical
  have hle : Ideal.span ((X : σ → MvPowerSeries σ k) '' T) ≤ seriesMaximalIdeal σ k := by
    rw [Ideal.span_le]
    rintro _ ⟨t, -, rfl⟩
    exact X_mem_seriesMaximalIdeal t
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rw [linearPart_X, Pi.single_apply, if_neg]
    rintro rfl
    exact hs ht
  | zero =>
    have := map_zero (linearPartMap σ k)
    rw [linearPartMap_apply] at this
    rw [this]
    rfl
  | add x y _ _ hx hy =>
    have := map_add (linearPartMap σ k) x y
    simp only [linearPartMap_apply] at this
    rw [this, Pi.add_apply, hx, hy, add_zero]
  | smul a x hxm hx =>
    rw [smul_eq_mul, specParams_linearPart_mul a x (mem_seriesMaximalIdeal.1 (hle hxm)),
      Pi.smul_apply, hx, smul_zero]

private theorem plusIdeal_card_le_height {σ k : Type*} [Fintype σ] [Field k] (T : Finset σ) :
    (T.card : ℕ∞) ≤ (Ideal.span ((X : σ → MvPowerSeries σ k) '' (T : Set σ))).height := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert s T hsT ih =>
    have hP := admissibleFacts_span_X_isPrime (k := k) (T : Set σ)
    have hQ := admissibleFacts_span_X_isPrime (k := k) ((insert s T : Finset σ) : Set σ)
    have hlt : Ideal.span ((X : σ → MvPowerSeries σ k) '' (T : Set σ)) <
        Ideal.span ((X : σ → MvPowerSeries σ k) '' ((insert s T : Finset σ) : Set σ)) := by
      refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) fun heq => ?_
      have hmem : (X s : MvPowerSeries σ k) ∈
          Ideal.span ((X : σ → MvPowerSeries σ k) '' ((insert s T : Finset σ) : Set σ)) :=
        Ideal.subset_span ⟨s, by simp, rfl⟩
      rw [← heq] at hmem
      have h0 := plusIdeal_linearPart_eq_zero (T : Set σ) (by simpa using hsT) hmem
      rw [linearPart_X, Pi.single_eq_same] at h0
      exact one_ne_zero h0
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Finset.card_insert_of_notMem hsT, Nat.cast_add, Nat.cast_one]
    exact le_trans (add_le_add ih le_rfl) h

private theorem plusIdeal_span_X_dim {σ k : Type*} [Fintype σ] [Field k] (S : Set σ) :
    ringKrullDim (MvPowerSeries σ k ⧸ Ideal.span ((X : σ → MvPowerSeries σ k) '' S)) +
      Nat.card S = Fintype.card σ := by
  classical
  set I := Ideal.span ((X : σ → MvPowerSeries σ k) '' S) with hI
  have hprime : I.IsPrime := admissibleFacts_span_X_isPrime S
  have hS : (S.toFinset : Set σ) = S := Set.coe_toFinset S
  have hcardS : S.toFinset.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have hge : (Nat.card S : ℕ∞) ≤ I.height := by
    have := plusIdeal_card_le_height (k := k) S.toFinset
    rwa [hS, hcardS] at this
  have hle : I.height ≤ (Nat.card S : ℕ∞) := by
    refine (Ideal.height_le_spanFinrank I hprime.ne_top).trans ?_
    have h1 : I.spanFinrank ≤ ((X : σ → MvPowerSeries σ k) '' S).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
    have h2 : ((X : σ → MvPowerSeries σ k) '' S).ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite _)
    rw [Nat.card_coe_set_eq]
    exact_mod_cast h1.trans h2
  have hh : I.height = (Nat.card S : ℕ∞) := le_antisymm hle hge
  have key := mvPowerSeries_height_add_ringKrullDim_quotient (k := k) σ I
  rw [hh, add_comm] at key
  exact_mod_cast key

theorem plusIdeal_isPrime_ringKrullDim {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k) :
    C.plusIdeal.IsPrime ∧
      ringKrullDim (MvPowerSeries σ k ⧸ C.plusIdeal) + Nat.card C.plusIndices = Fintype.card σ := by
  classical
  obtain ⟨α, hα⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  set S := C.plusIndices
  have hmap : C.plusIdeal.map (α.toRingEquiv : MvPowerSeries σ k →+* MvPowerSeries σ k) =
      Ideal.span ((X : σ → MvPowerSeries σ k) '' S) := by
    rw [Centre.plusIdeal, Ideal.map_span, Set.image_image]
    congr 1
    exact Set.image_congr fun s _ => hα s
  have hbij : Function.Bijective (α.toRingEquiv : MvPowerSeries σ k →+* MvPowerSeries σ k) :=
    α.toRingEquiv.bijective
  have hcomap : C.plusIdeal = (Ideal.span ((X : σ → MvPowerSeries σ k) '' S)).comap
      (α.toRingEquiv : MvPowerSeries σ k →+* MvPowerSeries σ k) := by
    rw [← hmap, Ideal.comap_map_of_bijective _ hbij]
  have hprime := admissibleFacts_span_X_isPrime (k := k) S
  refine ⟨hcomap ▸ Ideal.comap_isPrime _ _, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv C.plusIdeal _ α.toRingEquiv hmap.symm)]
  exact plusIdeal_span_X_dim S

theorem comap_sub_sup_plusIdeal {D : Type*} [CommRing D] [IsLocalRing D] {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (htf : IsTorsionFreeVia D φ) {ι : Type*} [Fintype ι] {x : ι → D}
    (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) :
    (Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ C.plusIdeal.map φ).comap φ = C.plusIdeal := by
  classical
  apply le_antisymm
  · have hprime := (plusIdeal_isPrime_ringKrullDim C).1
    let _ := φ.toAlgebra
    have hfin : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
    have : Algebra.IsIntegral (MvPowerSeries σ (ResidueField D)) D := inferInstance
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := D) C.plusIdeal ⊥
      (by
        change Ideal.comap φ ⊥ ≤ _
        rw [← RingHom.ker_eq_comap_bot]
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hφ.injective]
        exact bot_le)
    have hQc' : Q.comap φ = C.plusIdeal := hQc
    have hroot : ∀ i, Polynomial.eval₂ φ (x i) (f.f i) = 0 := by
      intro i
      have hχ : projectionCharpoly D φ (x i) =
          genericCharpoly (MvPowerSeries σ (ResidueField D)) D (x i) := by
        unfold projectionCharpoly
        rw [dif_pos hfin]
      have := aeval_eq_zero_of_torsionFree
        (fun r e he => htf r e (by rwa [Algebra.smul_def] at he)) (x i) (f.f i)
        ((hf.map_eq i).trans hχ)
      rwa [Polynomial.aeval_def] at this
    have hle : C.plusIdeal.map φ ≤ Q := by
      rw [Ideal.map_le_iff_le_comap, hQc']
    have hsub : Ideal.span (Set.range fun i => x i - φ (c i)) ≤ Q := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact admissible_sub_mem_of_plusIdeal_le φ x f hroot h Q hle i
    calc _ ≤ Q.comap φ := Ideal.comap_mono (sup_le hsub hle)
      _ = C.plusIdeal := hQc'
  · exact le_trans Ideal.le_comap_map (Ideal.comap_mono le_sup_right)

theorem admissible_map_completion_plusIdeal {σ k κ ι : Type*} [Fintype σ] [Field k] [Field κ]
    {m : ℕ} (F : MonicSystem (MvPowerSeries σ k) ι) {c : ι → MvPowerSeries σ k} {C : Centre σ k}
    (h : F.Admissible c C) {θ : MvPowerSeries σ k →+* MvPowerSeries (Fin m) κ}
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) κ) C.plusIdeal θ)
    (hm : m = Nat.card C.plusIndices) :
    ∃ v₂ : Centre (Fin m) κ, (F.map θ).Admissible (fun i => θ (c i)) v₂ ∧
      (∀ a, v₂.ideal a = (C.ideal a).map θ) ∧
      ∀ {N : ℕ} (g : Gauge N), Fintype.card σ ≤ N → g.psi v₂.w ≤ g.psi C.w := by
  classical
  set P := C.plusIndices with hPdef
  have hprime : C.plusIdeal.IsPrime := (plusIdeal_isPrime_ringKrullDim C).1
  obtain ⟨hθc, hθn⟩ := hθ
  let E : Fin m ≃ P := (hm ▸ Finite.equivFin P).symm
  have hPq : ∀ s ∈ P, C.Y s ∈ C.plusIdeal := fun s hs => Ideal.subset_span ⟨s, hs, rfl⟩
  have hli := specParams_linearIndependent C.plusIdeal θ hθc (hθn 1).1
    (fun a ha => ((hθn 2).2 a).1 ha) C.isParameters P hPq
  have hmem : ∀ s ∈ P, θ (C.Y s) ∈ seriesMaximalIdeal (Fin m) κ := fun s hs => by
    have := hPq s hs
    rw [← hθc] at this
    exact this
  let Y₂ : Fin m → MvPowerSeries (Fin m) κ := fun j => θ (C.Y (E j))
  let w₂ : Fin m → ℝ := fun j => C.w (E j)
  have hpar : IsParameters Y₂ :=
    ⟨fun j => hmem _ (E j).2, hli.comp E E.injective⟩
  let v₂ : Centre (Fin m) κ := ⟨Y₂, w₂, hpar, fun j => C.nonneg _⟩
  have hP0 : ∀ s : σ, s ∉ P → C.w s = 0 := fun s hs => specParams_nonpos_of_not_plus C hs
  have hprodY : ∀ b' : Fin m →₀ ℕ, familyMonomial v₂.Y b' = ∏ s : P, θ (C.Y s) ^ b' (E.symm s) := by
    intro b'
    unfold familyMonomial
    show ∏ j, θ (C.Y (E j)) ^ b' j = _
    exact (Equiv.prod_comp E.symm (fun j => θ (C.Y (E j)) ^ b' j)).symm.trans
      (Finset.prod_congr rfl fun s _ => by simp)
  have hsumw : ∀ b' : Fin m →₀ ℕ, exponentWeight v₂.w b' = ∑ s : P, (b' (E.symm s) : ℝ) * C.w s := by
    intro b'
    unfold exponentWeight
    show ∑ j, (b' j : ℝ) * C.w (E j) = _
    exact (Equiv.sum_comp E.symm (fun j => (b' j : ℝ) * C.w (E j))).symm.trans
      (Finset.sum_congr rfl fun s _ => by simp)
  have hideal : ∀ a, v₂.ideal a = (C.ideal a).map θ := by
    intro a
    apply le_antisymm
    · rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨b', hb', rfl⟩
      let bσ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun s => if hs : s ∈ P then b' (E.symm ⟨s, hs⟩) else 0)
      have hbσ : ∀ s : P, bσ s = b' (E.symm s) := fun s => by
        simp [bσ, s.2]
      have hbσn : ∀ s : σ, s ∉ P → bσ s = 0 := fun s hs => by
        simp [bσ, hs]
      have hwt : exponentWeight v₂.w b' = exponentWeight C.w bσ := by
        rw [hsumw]
        unfold exponentWeight
        rw [← Fintype.sum_subtype_add_sum_subtype (fun s => s ∈ P)]
        have h2 : ∑ s : {s // ¬ s ∈ P}, (bσ s : ℝ) * C.w s = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hbσn s s.2, Nat.cast_zero, zero_mul]
        rw [h2, add_zero]
        exact Finset.sum_congr rfl fun s _ => by rw [hbσ]
      have hmono : familyMonomial v₂.Y b' = θ (familyMonomial C.Y bσ) := by
        rw [hprodY]
        unfold familyMonomial
        rw [map_prod, ← Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ P)]
        have h2 : ∏ s : {s // ¬ s ∈ P}, θ (C.Y s ^ bσ s) = 1 :=
          Finset.prod_eq_one fun s _ => by rw [hbσn s s.2, pow_zero, map_one]
        rw [h2, mul_one]
        exact Finset.prod_congr rfl fun s _ => by rw [map_pow, hbσ]
      rw [hmono]
      exact Ideal.mem_map_of_mem _ (C.familyMonomial_mem_ideal (by rw [← hwt]; exact hb'))
    · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨bσ, hbσ, rfl⟩, rfl⟩
      let b' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => bσ (E j))
      have hb' : ∀ s : P, b' (E.symm s) = bσ s := fun s => by simp [b']
      have hwt : exponentWeight v₂.w b' = exponentWeight C.w bσ := by
        rw [hsumw]
        unfold exponentWeight
        rw [← Fintype.sum_subtype_add_sum_subtype (fun s => s ∈ P)]
        have h2 : ∑ s : {s // ¬ s ∈ P}, (bσ s : ℝ) * C.w s = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hP0 s s.2, mul_zero]
        rw [h2, add_zero]
        exact Finset.sum_congr rfl fun s _ => by rw [hb']
      have hmono : θ (familyMonomial C.Y bσ) = familyMonomial v₂.Y b' *
          θ (∏ s : {s // ¬ s ∈ P}, C.Y s ^ bσ s) := by
        rw [hprodY]
        unfold familyMonomial
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ P), map_mul, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun s _ => by rw [map_pow, hb']
      rw [hmono]
      exact Ideal.mul_mem_right _ _ (v₂.familyMonomial_mem_ideal (by rw [hwt]; exact hbσ))
  refine ⟨v₂, ⟨fun j => h.1 _, fun i l hl1 hl => ?_⟩, hideal, fun {N} g hN => ?_⟩
  · simp only [MonicSystem.map_f, MonicSystem.map_deg] at hl ⊢
    rw [← Polynomial.map_taylor, Polynomial.coeff_map, hideal]
    exact Ideal.mem_map_of_mem _ (h.2 i l hl1 hl)
  · have hσsplit : g.psi C.w = g.psi (fun s : P => C.w s) := by
      rw [← g.psi_comp_equiv (Equiv.sumCompl (fun s => s ∈ P)) C.w]
      have e : C.w ∘ (Equiv.sumCompl (fun s => s ∈ P)) =
          Sum.elim (fun s : P => C.w s) (0 : {s // ¬ s ∈ P} → ℝ) := by
        funext x
        rcases x with x | x
        · rfl
        · simp [hP0 x.1 x.2]
      rw [e, g.psi_sum_elim_zero (fun s => C.nonneg _)]
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (fun s => s ∈ P))]
      exact hN
    have hR : (fun s : P => C.w s) ∘ E = v₂.w := rfl
    rw [hσsplit, ← hR, g.psi_comp_equiv]

private theorem semicontinuity_span_range_eq {σ k : Type*} [Fintype σ] [Field k]
    {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) :
    Ideal.span (Set.range Y) = seriesMaximalIdeal σ k := by
  obtain ⟨α, hα⟩ := (isParameters_iff_isStraightenable Y).1 hY
  let f : MvPowerSeries σ k ≃+* MvPowerSeries σ k := α.toRingEquiv
  have hf : ∀ g, f g = α g := fun _ => rfl
  have hmap : (Ideal.span (Set.range Y)).map f = seriesMaximalIdeal σ k := by
    rw [Ideal.map_span, ← Set.range_comp, seriesMaximalIdeal_eq, lengthBounds_maximalIdeal_eq_span]
    congr 1
    exact congrArg Set.range (funext fun s => by simp only [Function.comp_apply, hf, hα])
  have hcomap : (seriesMaximalIdeal σ k).comap f = seriesMaximalIdeal σ k := by
    ext g
    rw [Ideal.mem_comap, seriesMaximalIdeal_eq, mem_maximalIdeal, mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, MulEquiv.isUnit_map f]
  rw [← Ideal.comap_map_of_bijective f f.bijective (I := Ideal.span (Set.range Y)), hmap, hcomap]

private theorem semicontinuity_map_familyMonomial {σ τ k κ : Type*} [Fintype σ] [Fintype τ]
    [Field k] [Field κ] (β : MvPowerSeries σ k →+* MvPowerSeries τ κ) (e : σ ≃ τ)
    (Y : σ → MvPowerSeries σ k) (b : σ →₀ ℕ) :
    β (familyMonomial Y b) =
      familyMonomial (fun t => β (Y (e.symm t))) (Finsupp.equivMapDomain e b) := by
  unfold familyMonomial
  rw [map_prod]
  simp only [map_pow, Finsupp.equivMapDomain_apply]
  exact (Equiv.prod_comp e.symm (fun s => β (Y s) ^ b s)).symm

private theorem semicontinuity_exponentWeight_equivMapDomain {σ τ : Type*} [Fintype σ]
    [Fintype τ] (e : σ ≃ τ) (w : σ → ℝ) (b : σ →₀ ℕ) :
    exponentWeight (fun t => w (e.symm t)) (Finsupp.equivMapDomain e b) = exponentWeight w b := by
  unfold exponentWeight
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.sum_comp e.symm (fun s => (b s : ℝ) * w s)

theorem admissible_map_of_map_eq_X {σ τ k κ ι : Type*} [Fintype σ] [Fintype τ] [Field k] [Field κ]
    (F : MonicSystem (MvPowerSeries σ k) ι) (β : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    [IsLocalHom β] (e : σ ≃ τ) (Z : σ → MvPowerSeries σ k)
    (hZ : Ideal.span (Set.range Z) = seriesMaximalIdeal σ k) (hβZ : ∀ s, β (Z s) = X (e s))
    {c : ι → MvPowerSeries σ k} {C : Centre σ k} (h : F.Admissible c C) :
    ∃ C' : Centre τ κ, (F.map β).Admissible (fun i => β (c i)) C' ∧
      C'.w = (fun t => C.w (e.symm t)) ∧ ∀ a, C'.ideal a = (C.ideal a).map β := by
  classical
  set Y' : τ → MvPowerSeries τ κ := fun t => β (C.Y (e.symm t)) with hY'
  have hmapm : (seriesMaximalIdeal σ k).map β = seriesMaximalIdeal τ κ := by
    rw [← hZ, Ideal.map_span, ← Set.range_comp, seriesMaximalIdeal_eq,
      lengthBounds_maximalIdeal_eq_span]
    congr 1
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e s, (hβZ s).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by simp [hβZ]⟩
  have hspan : Ideal.span (Set.range Y') = seriesMaximalIdeal τ κ := by
    rw [← hmapm, ← semicontinuity_span_range_eq C.isParameters, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e s, by simp [hY']⟩
  let C' : Centre τ κ := ⟨Y', fun t => C.w (e.symm t), isParameters_of_span_eq Y' hspan,
    fun t => C.nonneg _⟩
  have hideal : ∀ a, C'.ideal a = (C.ideal a).map β := by
    intro a
    apply le_antisymm
    · rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨b', hb', rfl⟩
      have hb : b' = Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm b') := by
        ext t
        simp
      have hmono : familyMonomial C'.Y b' = β (familyMonomial C.Y (Finsupp.equivMapDomain e.symm b')) := by
        rw [semicontinuity_map_familyMonomial β e C.Y, ← hb]
      have hwt : exponentWeight C'.w b' = exponentWeight C.w (Finsupp.equivMapDomain e.symm b') := by
        conv_lhs => rw [hb]
        exact semicontinuity_exponentWeight_equivMapDomain e C.w _
      rw [hmono]
      exact Ideal.mem_map_of_mem _ (C.familyMonomial_mem_ideal (by rw [← hwt]; exact hb'))
    · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [semicontinuity_map_familyMonomial β e C.Y]
      exact C'.familyMonomial_mem_ideal
        (by rw [semicontinuity_exponentWeight_equivMapDomain e C.w b]; exact hb)
  refine ⟨C', ⟨fun t => h.1 _, fun i l hl1 hl => ?_⟩, rfl, hideal⟩
  simp only [MonicSystem.map_f, MonicSystem.map_deg] at hl ⊢
  rw [← Polynomial.map_taylor, Polynomial.coeff_map, hideal]
  exact Ideal.mem_map_of_mem _ (h.2 i l hl1 hl)

theorem ringKrullDim_quotient_comap {V D : Type*} [CommRing V] [CommRing D] (φ : V →+* D)
    (hφ : φ.Finite) (y : Ideal D) :
    ringKrullDim (V ⧸ y.comap φ) = ringKrullDim (D ⧸ y) := by
  let _ := φ.toAlgebra
  have : Module.Finite V D := hφ
  have : Algebra.IsIntegral V D := inferInstance
  exact ringKrullDim_eq_of_isIntegral (A := V ⧸ y.comap (algebraMap V D)) (B := D ⧸ y)
    Ideal.algebraMap_quotient_injective

end LocalInvariant

end LargeCharacteristic

end
