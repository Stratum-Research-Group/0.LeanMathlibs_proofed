import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.PurelyInseparableApproximation.SeriesEvaluation
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace RescaledRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

def monomialLtP {R : Type*} [CommRing R] {n p : ℕ} (u : Fin n → R) (I : Fin n → Fin p) : R :=
  ∏ i, u i ^ (I i : ℕ)

private theorem map_monomialLtP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n p : ℕ}
    (u : Fin n → R) (I : Fin n → Fin p) : f (monomialLtP u I) = monomialLtP (fun i => f (u i)) I := by
  simp [monomialLtP, map_prod, map_pow]

private theorem eq_sq_of_monomialLtP_expansion {C : Type*} [CommRing C] {p j m : ℕ} (hp : 2 ≤ p)
    (pp : Ideal C) [pp.IsPrime] (u : Fin j → C) (w : Fin m → C)
    (hexp : ∀ g : C, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → C,
      g = ∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c I J ^ p)
    (hind : ∀ c : (Fin j → Fin p) → (Fin m → Fin p) → C,
      Ideal.Quotient.mk pp (∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c I J ^ p) = 0 →
      ∀ I J, Ideal.Quotient.mk pp (c I J) ^ p = 0) :
    pp = pp ^ 2 := by
  refine le_antisymm ?_ (Ideal.pow_le_self two_ne_zero)
  intro g hg
  obtain ⟨c, rfl⟩ := hexp g
  have h0 := hind c (Ideal.Quotient.eq_zero_iff_mem.2 hg)
  refine Ideal.sum_mem _ fun I _ => Ideal.sum_mem _ fun J _ => ?_
  apply Ideal.mul_mem_left
  have hc : c I J ∈ pp := by
    have := h0 I J
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at this
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance p this
  exact Ideal.pow_le_pow_right hp (Ideal.pow_mem_pow hc p)

private theorem exists_sub_one_mem_and_mul_eq_zero_of_le_sq {C : Type*} [CommRing C] (I : Ideal C) (hfg : I.FG) (h : I ≤ I ^ 2) :
    ∃ e : C, e - 1 ∈ I ∧ ∀ g ∈ I, e * g = 0 := by
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I I hfg
    (by rw [smul_eq_mul, ← pow_two]; exact h)
  exact ⟨r, hr, fun g hg => by simpa [smul_eq_mul] using hr' g hg⟩

private theorem exists_eval_eq_one_mul_mem_of_monomialLtP_expansion {T S : Type*} [CommRing T] [CommRing S] [IsDomain S] {p j m : ℕ} (hp : 2 ≤ p)
    (aa : Ideal T) [IsNoetherianRing (T ⧸ aa)] (ev : T →+* S) (hev : aa ≤ RingHom.ker ev)
    (u : Fin j → T) (w : Fin m → T)
    (hexp : ∀ g : T, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → T,
      g - ∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c I J ^ p ∈ aa)
    (hind : ∀ c : (Fin j → Fin p) → (Fin m → Fin p) → T,
      ev (∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c I J ^ p) = 0 → ∀ I J, ev (c I J) ^ p = 0) :
    ∃ e : T, ev e = 1 ∧ ∀ G, ev G = 0 → e * G ∈ aa := by
  classical
  set q := Ideal.Quotient.mk aa
  have hk : ∀ a ∈ aa, ev a = 0 := fun a ha => hev ha
  let evC : T ⧸ aa →+* S := Ideal.Quotient.lift aa ev hk
  have hevC : ∀ t, evC (q t) = ev t := fun t => Ideal.Quotient.lift_mk aa ev hk
  let pp := RingHom.ker evC
  have : pp.IsPrime := RingHom.ker_isPrime evC
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hidem : pp = pp ^ 2 := by
    refine eq_sq_of_monomialLtP_expansion (C := T ⧸ aa) hp pp (fun i => q (u i)) (fun i => q (w i)) ?_ ?_
    · intro g
      obtain ⟨g', rfl⟩ := hsurj g
      obtain ⟨c, hc⟩ := hexp g'
      refine ⟨fun I J => q (c I J), ?_⟩
      have := (Ideal.Quotient.eq_zero_iff_mem (I := aa)).2 hc
      rw [map_sub, sub_eq_zero] at this
      rw [this]
      simp [map_sum, map_mul, map_pow, map_monomialLtP, q]
    · intro c hc I J
      choose c' hc' using fun I J => hsurj (c I J)
      have hc'' : c = fun I J => q (c' I J) := by funext I J; exact (hc' I J).symm
      subst hc''
      rw [Ideal.Quotient.eq_zero_iff_mem] at hc
      have h1 : ev (∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c' I J ^ p) = 0 := by
        have h3 : evC (q (∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c' I J ^ p)) = 0 := by
          have h4 : q (∑ I, ∑ J, monomialLtP u I * monomialLtP w J * c' I J ^ p) ∈ pp := by
            simpa [map_sum, map_mul, map_pow, map_monomialLtP, q] using hc
          exact h4
        rwa [hevC] at h3
      have h2 := hind c' h1 I J
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      show evC (q (c' I J) ^ p) = 0
      rw [map_pow, hevC, h2]
  have hfg : pp.FG := (IsNoetherian.noetherian pp)
  obtain ⟨e, he1, he⟩ := exists_sub_one_mem_and_mul_eq_zero_of_le_sq pp hfg hidem.le
  obtain ⟨e', rfl⟩ := hsurj e
  refine ⟨e', ?_, fun G hG => ?_⟩
  · have : evC (q e' - 1) = 0 := he1
    rw [map_sub, map_one, hevC, sub_eq_zero] at this
    exact this
  · have hGp : q G ∈ pp := by show evC (q G) = 0; rw [hevC]; exact hG
    have := he (q G) hGp
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m M1 : ℕ}

noncomputable def restrictedSeries (σ : Type) : Subring (MvPowerSeries σ E) where
  carrier := {f | Desingularization.NonarchimedeanAnalysis.IsRestricted f}
  mul_mem' := isRestricted_mul
  one_mem' := by
    have := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : E)
    rwa [map_one] at this
  add_mem' := isRestricted_add
  zero_mem' := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
  neg_mem' := isRestricted_neg

noncomputable def scaleVector (a b : E) : Fin m ⊕ Fin M1 → E := Sum.elim (fun _ => a) (fun _ => b)

noncomputable def rescaledRestrictedSeries (a b : E) : Subring (MvPowerSeries (Fin m ⊕ Fin M1) E) := (restrictedSeries _).comap (rescale (scaleVector a b))

private lemma norm_finsuppProd_scaleVector_pow (a b : E) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ‖I.prod fun s k => scaleVector a b s ^ k‖ = ‖a‖ ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ‖b‖ ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
  unfold Finsupp.prod Finsupp.sum
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases i with i | i <;> simp [scaleVector, norm_pow]

private lemma mem_rescaledRestrictedSeries_iff {R ε : ℝ} {a b : E} (ha : ‖a‖ = R) (hb : ‖b‖ = ε)
    (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : f ∈ rescaledRestrictedSeries a b ↔ IsWeightedRestricted R ε f := by
  have key : ∀ I, ‖coeff I (rescale (scaleVector a b) f)‖ = ‖f I‖ *
      R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
    intro I
    rw [coeff_rescale, norm_mul, norm_finsuppProd_scaleVector_pow, ha, hb, coeff_apply]; ring
  show Desingularization.NonarchimedeanAnalysis.IsRestricted _ ↔ _
  unfold IsWeightedRestricted Desingularization.NonarchimedeanAnalysis.IsRestricted
  simp only [key]

private lemma isWeightedRestricted_of_finite_support {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (s : Set (Fin m ⊕ Fin M1 →₀ ℕ))
    (hs : s.Finite) (h : ∀ I ∉ s, f I = 0) : IsWeightedRestricted R ε f := by
  intro δ hδ
  apply hs.subset
  intro I hI
  by_contra hn
  simp only [Set.mem_ofPred_eq, h I hn, norm_zero, zero_mul] at hI
  linarith

private lemma isWeightedRestricted_C {R ε : ℝ} (c : E) : IsWeightedRestricted R ε (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine isWeightedRestricted_of_finite_support {0} (Set.finite_singleton _) fun I hI => ?_
  exact (by rw [coeff_C, if_neg (Set.mem_singleton_iff.not.1 hI)] : coeff I (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0)

private lemma isWeightedRestricted_X {R ε : ℝ} (i : Fin m ⊕ Fin M1) : IsWeightedRestricted R ε (X i : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine isWeightedRestricted_of_finite_support {Finsupp.single i 1} (Set.finite_singleton _) fun I hI => ?_
  exact (by rw [coeff_X, if_neg (Set.mem_singleton_iff.not.1 hI)] : coeff I (X i : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0)

private lemma isRestricted_renameEquiv {σ τ : Type} (e : σ ≃ τ) {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (renameEquiv E e f) := by
  intro δ hδ
  apply ((hf δ hδ).image (Finsupp.embDomain e.toEmbedding)).subset
  intro J hJ
  have hJJ : Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding J) = J := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp only [Equiv.coe_toEmbedding, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  refine ⟨Finsupp.embDomain e.symm.toEmbedding J, ?_, hJJ⟩
  have h := coeff_embDomain_rename (R := E) e.toEmbedding f (Finsupp.embDomain e.symm.toEmbedding J)
  rw [hJJ] at h
  simp only [Set.mem_ofPred_eq] at hJ ⊢
  rw [← h]
  exact hJ

private lemma scaleVector_mul_inv {a b : E} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (scaleVector (m := m) (M1 := M1) a b) * scaleVector a⁻¹ b⁻¹ = 1 := by
  funext i; rcases i with i | i <;> simp [scaleVector, ha0, hb0]

private lemma scaleVector_inv_mul {a b : E} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (scaleVector (m := m) (M1 := M1) a⁻¹ b⁻¹) * scaleVector a b = 1 := by
  funext i; rcases i with i | i <;> simp [scaleVector, ha0, hb0]

private lemma isNoetherianRing_rescaledRestrictedSeries [CompleteSpace E] (a b : E) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsNoetherianRing (rescaledRestrictedSeries (m := m) (M1 := M1) a b) := by
  classical
  let e : Fin m ⊕ Fin M1 ≃ Fin (m + M1) := finSumFinEquiv
  let Ψ : MvPowerSeries (Fin m ⊕ Fin M1) E →+* MvPowerSeries (Fin (m + M1)) E :=
    (renameEquiv E e).toRingEquiv.toRingHom.comp (rescale (scaleVector a b))
  let Ψ' : MvPowerSeries (Fin (m + M1)) E →+* MvPowerSeries (Fin m ⊕ Fin M1) E :=
    (rescale (scaleVector a⁻¹ b⁻¹)).comp (renameEquiv E e.symm).toRingEquiv.toRingHom
  have hΨ'Ψ : ∀ f, Ψ' (Ψ f) = f := by
    intro f
    show rescale (scaleVector a⁻¹ b⁻¹) (renameEquiv E e.symm (renameEquiv E e (rescale (scaleVector a b) f))) = f
    rw [← renameEquiv_symm, AlgEquiv.symm_apply_apply, rescale_rescale, scaleVector_mul_inv ha0 hb0, rescale_one]
    rfl
  have hresc : ∀ g, rescale (scaleVector a b) (Ψ' g) = renameEquiv E e.symm g := by
    intro g
    show rescale (scaleVector a b) (rescale (scaleVector a⁻¹ b⁻¹) _) = _
    rw [rescale_rescale, scaleVector_inv_mul ha0 hb0, rescale_one]
    rfl
  have hΨmem : ∀ t : rescaledRestrictedSeries (m := m) (M1 := M1) a b, Desingularization.NonarchimedeanAnalysis.IsRestricted (Ψ t.1) := fun t => isRestricted_renameEquiv e t.2
  have hΨ'mem : ∀ g, Desingularization.NonarchimedeanAnalysis.IsRestricted g → Ψ' g ∈ rescaledRestrictedSeries (m := m) (M1 := M1) a b := by
    intro g hg
    show Desingularization.NonarchimedeanAnalysis.IsRestricted (rescale (scaleVector a b) (Ψ' g))
    rw [hresc]
    exact isRestricted_renameEquiv e.symm hg
  refine ⟨fun J => ?_⟩
  let M : Set (Fin 1 → MvPowerSeries (Fin (m + M1)) E) := {v | ∃ t ∈ J, Ψ t.1 = v 0}
  have hM : ∀ v ∈ M, ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (v i) := by
    intro v hv i
    obtain ⟨t, -, ht⟩ := hv
    rw [Subsingleton.elim i 0, ← ht]
    exact hΨmem t
  obtain ⟨n, g, hgM, hrep⟩ := tateSubmoduleNormedGenerators E (m + M1) 1 M hM ⟨0, J.zero_mem, by simp⟩
    (fun v hv v' hv' => by
      obtain ⟨t, htJ, ht⟩ := hv
      obtain ⟨t', htJ', ht'⟩ := hv'
      exact ⟨t + t', J.add_mem htJ htJ', by simp [ht, ht']⟩)
    (fun c hc v hv => by
      obtain ⟨t, htJ, ht⟩ := hv
      refine ⟨⟨Ψ' c, hΨ'mem c hc⟩ * t, Ideal.mul_mem_left J _ htJ, ?_⟩
      show Ψ (Ψ' c * t.1) = c * v 0
      rw [map_mul, ht]
      congr 1
      show renameEquiv E e (rescale (scaleVector a b) (Ψ' c)) = c
      rw [hresc, ← renameEquiv_symm, AlgEquiv.apply_symm_apply])
  choose tl htlJ htl using hgM
  rw [Submodule.fg_def]
  refine ⟨Set.range tl, Set.finite_range tl, le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 htlJ)) fun y hy => ?_⟩
  obtain ⟨c, hc, heq, -⟩ := hrep (fun _ => Ψ y.1) ⟨y, hy, rfl⟩
  have h0 : Ψ y.1 = ∑ l, c l * Ψ (tl l).1 := by
    have := congrFun heq 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun l _ => by rw [htl l]
  have hy' : y = ∑ l, (⟨Ψ' (c l), hΨ'mem _ (hc l)⟩ : rescaledRestrictedSeries (m := m) (M1 := M1) a b) * tl l := by
    apply Subtype.ext
    have h1 := congrArg Ψ' h0
    rw [hΨ'Ψ, map_sum] at h1
    simp only [map_mul, hΨ'Ψ] at h1
    rw [h1]
    show _ = (rescaledRestrictedSeries (m := m) (M1 := M1) a b).subtype (∑ l, _)
    rw [map_sum]
    rfl
  rw [hy']
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma coeff_restrictYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) (J : Fin m →₀ ℕ) :
    coeff J (restrictYZero f) = coeff (Finsupp.mapDomain Sum.inl J) f := rfl

private lemma restrictYZero_C (c : E) : restrictYZero (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) = C c := by
  classical
  ext J
  rw [coeff_restrictYZero, coeff_C, coeff_C]
  by_cases h : J = 0
  · subst h; simp
  · have : Finsupp.mapDomain Sum.inl J ≠ (0 : Fin m ⊕ Fin M1 →₀ ℕ) := by
      intro h'
      exact h (Finsupp.mapDomain_injective Sum.inl_injective (h'.trans Finsupp.mapDomain_zero.symm))
    rw [if_neg this, if_neg h]

private lemma restrictYZero_X_inl (l : Fin m) :
    restrictYZero (X (Sum.inl l) : MvPowerSeries (Fin m ⊕ Fin M1) E) = X l := by
  classical
  ext J
  rw [coeff_restrictYZero, coeff_X, coeff_X]
  by_cases h : J = Finsupp.single l 1
  · subst h; simp [Finsupp.mapDomain_single]
  · have : Finsupp.mapDomain Sum.inl J ≠ (Finsupp.single (Sum.inl l) 1 : Fin m ⊕ Fin M1 →₀ ℕ) := by
      intro h'
      exact h (Finsupp.mapDomain_injective Sum.inl_injective (h'.trans Finsupp.mapDomain_single.symm))
    rw [if_neg this, if_neg h]

private lemma restrictYZero_X_inr (r : Fin M1) :
    restrictYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  classical
  ext J
  rw [coeff_restrictYZero, coeff_X, map_zero]
  have : Finsupp.mapDomain Sum.inl J ≠ (Finsupp.single (Sum.inr r) 1 : Fin m ⊕ Fin M1 →₀ ℕ) := by
    intro h'
    have := DFunLike.congr_fun h' (Sum.inr r)
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_eq_same] at this
    exact zero_ne_one this
  rw [if_neg this]

private lemma isRestricted_restrictYZero {R ε : ℝ} (hR : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : IsWeightedRestricted R ε f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) := by
  intro δ hδ
  apply ((hf δ hδ).preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn).subset
  intro J hJ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hJ ⊢
  rw [coeff_restrictYZero, coeff_apply] at hJ
  have h0 : (Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin M1) J).sum (fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
    rw [Finsupp.sum_mapDomain_index (by intro i; rcases i <;> rfl) (by intro i m1 m2; rcases i <;> simp)]
    simp [Finsupp.sum]
  rw [h0, pow_zero, mul_one]
  exact hJ.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

end

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  {m M1 : ℕ}

private lemma evalFrame_eq_evalSeriesVia (ι : E →+* Pf) (x : Fin m → Pf) (G : MvPowerSeries (Fin m) E) :
    evalFrame ι x G = evalSeriesVia ι x G := by
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum evalSeriesVia monomialValue
  simp only [coeff_map]

private lemma evalFrame_zero (ι : E →+* Pf) (x : Fin m → Pf) : evalFrame ι x 0 = 0 := by
  rw [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_zero

private lemma evalFrame_C (ι : E →+* Pf) (x : Fin m → Pf) (c : E) : evalFrame ι x (C c) = ι c := by
  rw [evalFrame_eq_evalSeriesVia, ← MvPolynomial.coe_C, evalSeriesVia_coe, MvPolynomial.eval₂_C]

private lemma evalFrame_X (ι : E →+* Pf) (x : Fin m → Pf) (l : Fin m) : evalFrame ι x (X l) = x l := by
  rw [evalFrame_eq_evalSeriesVia, ← MvPolynomial.coe_X, evalSeriesVia_coe, MvPolynomial.eval₂_X]

noncomputable def scaledPoint (x : Fin m → Pf) (c : Pf) : Fin m ⊕ Fin M1 → Pf := Sum.elim (fun l => x l * c) (fun _ => 0)

private lemma evalSeriesVia_scaledPoint_rescale (ι : E →+* Pf) (x : Fin m → Pf) {a : E} (b : E) (ha0 : a ≠ 0)
    (f : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    evalSeriesVia ι (scaledPoint x (ι a⁻¹)) (rescale (scaleVector a b) f) = evalFrame ι x (restrictYZero f) := by
  classical
  rw [evalFrame_eq_evalSeriesVia]
  unfold evalSeriesVia
  symm
  rw [← (Finsupp.mapDomain_injective Sum.inl_injective).tsum_eq
    (f := fun I => ι (coeff I (rescale (scaleVector a b) f)) * monomialValue (scaledPoint x (ι a⁻¹)) I)]
  · congr 1
    funext J
    have hai : ι a * ι a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    have hpw : ∀ (n : ℕ) (y : Pf), ι a ^ n * (y * ι a⁻¹) ^ n = y ^ n := fun n y => by
      rw [← mul_pow, mul_left_comm, hai, mul_one]
    simp only [coeff_rescale, map_mul, coeff_restrictYZero]
    unfold monomialValue
    rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
      Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
    simp only [scaleVector, scaledPoint, Sum.elim_inl]
    unfold Finsupp.prod
    rw [map_prod]
    simp only [map_pow]
    rw [mul_comm (∏ l ∈ J.support, ι a ^ J l) (ι _), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun l _ => (hpw _ _).symm
  · intro I hI
    by_contra hn
    apply hI
    replace hn := mt (Finsupp.mem_range_mapDomain_iff Sum.inl Sum.inl_injective I).2 hn
    push Not at hn
    obtain ⟨s, hs, hIs⟩ := hn
    obtain ⟨r, rfl⟩ : ∃ r, s = Sum.inr r := by
      rcases s with s | r
      · exact absurd ⟨s, rfl⟩ hs
      · exact ⟨r, rfl⟩
    show _ * monomialValue _ I = 0
    rw [mul_eq_zero]; right
    unfold monomialValue Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hIs) (by simp [scaledPoint, zero_pow hIs])

variable [CompleteSpace Pf]

noncomputable def evalRescaled (ι : E →+* Pf) (x : Fin m → Pf) (a b : E) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (ha : 1 ≤ ‖a‖) : rescaledRestrictedSeries (m := m) (M1 := M1) a b →+* Pf where
  toFun t := evalSeriesVia ι (scaledPoint x (ι a⁻¹)) (rescale (scaleVector a b) t.1)
  map_one' := by
    simp only [OneMemClass.coe_one, map_one]
    rw [← MvPolynomial.coe_one, evalSeriesVia_coe, MvPolynomial.eval₂_one]
  map_mul' s t := by
    have hw : ∀ i, ‖scaledPoint (M1 := M1) x (ι a⁻¹) i‖ ≤ 1 := by
      intro i; rcases i with l | r
      · simp only [scaledPoint, Sum.elim_inl, norm_mul]
        have : ‖ι a⁻¹‖ ≤ 1 := (hι _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha)
        calc ‖x l‖ * ‖ι a⁻¹‖ ≤ 1 * 1 := mul_le_mul (hx l) this (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simp [scaledPoint]
    simp only [MulMemClass.coe_mul, map_mul]
    exact evalSeriesVia_mul hι (by rw [norm_one]) hw s.2 t.2
  map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero]; exact evalSeriesVia_zero
  map_add' s t := by
    have hw : ∀ i, ‖scaledPoint (M1 := M1) x (ι a⁻¹) i‖ ≤ 1 := by
      intro i; rcases i with l | r
      · simp only [scaledPoint, Sum.elim_inl, norm_mul]
        have : ‖ι a⁻¹‖ ≤ 1 := (hι _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha)
        calc ‖x l‖ * ‖ι a⁻¹‖ ≤ 1 * 1 := mul_le_mul (hx l) this (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simp [scaledPoint]
    simp only [AddMemClass.coe_add, map_add]
    exact evalSeriesVia_add hι (by rw [norm_one]) hw s.2 t.2

private lemma evalRescaled_apply (ι : E →+* Pf) (x : Fin m → Pf) (a b : E) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (ha : 1 ≤ ‖a‖) (ha0 : a ≠ 0) (t : rescaledRestrictedSeries (m := m) (M1 := M1) a b) :
    evalRescaled ι x a b hι hx ha t = evalFrame ι x (restrictYZero t.1) := evalSeriesVia_scaledPoint_rescale ι x b ha0 t.1

end

end RescaledRestrictedSeries

variable (p : ℕ)

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RescaledRestrictedSeries in
theorem existsIdempotentPIndepValues_of_existsPthPowerComponents (hC : ExistsPthPowerComponentsModRelationsAndUnit.{u} p) : ExistsIdempotentPIndepValues.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x R ε hι hfv hR hε hε1 hρ hind hF0
  classical
  obtain ⟨a, -, ha⟩ := F.onto R (by linarith)
  obtain ⟨b, -, hb⟩ := F.onto ε hε.le
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; linarith
  let T := rescaledRestrictedSeries (m := F.m) (M1 := F.M1) a b
  have memT : ∀ f, f ∈ T ↔ IsWeightedRestricted R ε f := fun f => mem_rescaledRestrictedSeries_iff ha hb f
  have : IsNoetherianRing T := isNoetherianRing_rescaledRestrictedSeries a b ha0 hb0
  let aa : Ideal T :=
    { carrier := {t | F.MemRelationIdealWithUnit R ε t.1}
      add_mem' := by
        intro s t hs ht
        obtain ⟨q1, q1', q01, h1, h1', h01, e1⟩ := hs
        obtain ⟨q2, q2', q02, h2, h2', h02, e2⟩ := ht
        refine ⟨q1 + q2, q1' + q2', q01 + q02, fun i => ?_, fun i => ?_, ?_, ?_⟩
        · exact (memT _).1 (T.add_mem ((memT _).2 (h1 i)) ((memT _).2 (h2 i)))
        · exact (memT _).1 (T.add_mem ((memT _).2 (h1' i)) ((memT _).2 (h2' i)))
        · exact (memT _).1 (T.add_mem ((memT _).2 h01) ((memT _).2 h02))
        · show s.1 + t.1 = _
          rw [e1, e2]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
      zero_mem' := by
        have h0 : IsWeightedRestricted R ε (0 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) := (memT _).1 T.zero_mem
        refine ⟨0, 0, 0, fun _ => h0, fun _ => h0, h0, ?_⟩
        simp
      smul_mem' := by
        intro c t ht
        obtain ⟨q, q', q0, h, h', h0, e⟩ := ht
        refine ⟨fun i => c.1 * q i, fun i => c.1 * q' i, c.1 * q0, fun i => ?_, fun i => ?_, ?_, ?_⟩
        · exact (memT _).1 (T.mul_mem c.2 ((memT _).2 (h i)))
        · exact (memT _).1 (T.mul_mem c.2 ((memT _).2 (h' i)))
        · exact (memT _).1 (T.mul_mem c.2 ((memT _).2 h0))
        · show c.1 * t.1 = _
          rw [e]
          simp only [mul_add, Finset.mul_sum, mul_assoc] }
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  have ha1 : 1 ≤ ‖a‖ := by rw [ha]; exact hR
  let ev : T →+* Pf := evalRescaled ι x a b hι' hfv.2.1 ha1
  have hbr : ∀ t : T, ev t = evalFrame ι x (restrictYZero t.1) := evalRescaled_apply ι x a b hι' hfv.2.1 ha1 ha0
  have hCm : ∀ c : E, (C c : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) ∈ T := fun c => (memT _).2 (isWeightedRestricted_C c)
  have hXm : ∀ i, (X i : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) ∈ T := fun i => (memT _).2 (isWeightedRestricted_X i)
  have hXcL : ∀ l, (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) ∈ T := by
    intro l; unfold frameCoordInl; split_ifs
    · exact T.one_mem
    · exact hXm _
  have hhXY : ∀ i, frameLinearForms F.M F.a i ∈ T := by
    intro i; rcases i with l | r
    · show (∑ l', C (F.M⁻¹ l l') * frameCoordInl l') ∈ T
      exact T.sum_mem fun l' _ => T.mul_mem (hCm _) (hXcL l')
    · show X (Sum.inr r) + ∑ l, C (F.a r l) * ∑ l', C (F.M⁻¹ l l') * frameCoordInl l' ∈ T
      exact T.add_mem (hXm _) (T.sum_mem fun l _ => T.mul_mem (hCm _)
        (T.sum_mem fun l' _ => T.mul_mem (hCm _) (hXcL l')))
  let alT' : κ →+* T := F.alT.codRestrict T fun c => (memT _).2 (F.alT_in R ε hR hε.le hε1 hρ c)
  let hXY' : Fin F.m ⊕ Fin F.M1 → T := fun i => ⟨frameLinearForms F.M F.a i, hhXY i⟩
  have hpoly : ∀ P, (MvPolynomial.eval₂ alT' hXY' P).1 = MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) P := by
    intro P
    have := MvPolynomial.eval₂_comp_left T.subtype alT' hXY' P
    rw [show T.subtype.comp alT' = F.alT from RingHom.ext fun _ => rfl,
      show (T.subtype ∘ hXY') = frameLinearForms F.M F.a from funext fun _ => rfl] at this
    exact this
  have hsub : ∀ y : T, (y : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = T.subtype y := fun _ => rfl
  let u' : Fin F.j → T := fun s => ⟨C (F.u s), hCm _⟩
  let w' : Fin F.mτ → T := fun b => MvPolynomial.eval₂ alT' hXY' (F.Tpol b)
  have hev : aa ≤ RingHom.ker ev := by
    intro t ht
    obtain ⟨q, q', q0, hq, hq', hq0, e⟩ := ht
    rw [RingHom.mem_ker]
    have ht' : t = ∑ i, (⟨q i, (memT _).2 (hq i)⟩ : T) * MvPolynomial.eval₂ alT' hXY' (F.f i) +
        ∑ i, (⟨q' i, (memT _).2 (hq' i)⟩ : T) * ⟨X (Sum.inr (F.tIdx i)), hXm _⟩ +
        (⟨q0, (memT _).2 hq0⟩ : T) * (⟨X (Sum.inl ⟨0, F.m_pos⟩), hXm _⟩ - 1) := by
      apply Subtype.ext
      rw [e]
      conv_rhs => rw [hsub]
      simp only [map_add, map_sum, map_mul, map_sub, map_one]
      simp only [Subring.coe_subtype, hpoly]
      rfl
    rw [ht']
    simp only [map_add, map_sum, map_mul, map_sub, map_one]
    have e1 : ∀ i, ev (MvPolynomial.eval₂ alT' hXY' (F.f i)) = 0 := by
      intro i; rw [hbr, hpoly]; exact hF0 i
    have e2 : ∀ i, ev ⟨X (Sum.inr (F.tIdx i)), hXm _⟩ = 0 := by
      intro i; rw [hbr]; show evalFrame ι x (restrictYZero (X (Sum.inr (F.tIdx i)))) = 0
      rw [restrictYZero_X_inr, evalFrame_zero]
    have e3 : ev ⟨X (Sum.inl ⟨0, F.m_pos⟩), hXm _⟩ = 1 := by
      rw [hbr]; show evalFrame ι x (restrictYZero (X (Sum.inl ⟨0, F.m_pos⟩))) = 1
      rw [restrictYZero_X_inl, evalFrame_X]; exact hfv.1
    simp [e1, e2, e3]
  obtain ⟨C₁, hC₁⟩ := hC E κ F R ε hR hε hε1 hρ
  have hexp : ∀ g : T, ∃ c : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → T,
      g - ∑ I, ∑ J, monomialLtP u' I * monomialLtP w' J * c I J ^ p ∈ aa := by
    intro g
    obtain ⟨gs, hgs, hA⟩ := hC₁ g.1 ((memT _).1 g.2)
    refine ⟨fun I J => ⟨gs I J, (memT _).2 (hgs I J).1⟩, ?_⟩
    show F.MemRelationIdealWithUnit R ε _
    convert hA using 2
    conv_lhs => rw [hsub]
    have hu : ∀ s, ((u' s : T) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = C (F.u s) := fun _ => rfl
    have hw : ∀ b, ((w' b : T) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = F.extraPBasisSeries b := fun b => hpoly _
    simp only [map_sub, map_sum, map_mul, map_pow, monomialLtP, map_prod, Subring.coe_subtype, hu, hw]
  rcases CharP.char_is_prime_or_zero E p with hp | hp0
  · have hind' : ∀ c : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → T,
        ev (∑ I, ∑ J, monomialLtP u' I * monomialLtP w' J * c I J ^ p) = 0 → ∀ I J, ev (c I J) ^ p = 0 := by
      intro c hc I J
      have e1 : ∀ s, ev (u' s) = ι (F.u s) := by
        intro s; rw [hbr]; show evalFrame ι x (restrictYZero (C (F.u s))) = _; rw [restrictYZero_C, evalFrame_C]
      have e2 : ∀ b, ev (w' b) = evalFrame ι x (restrictYZero (F.extraPBasisSeries b)) := by
        intro b; rw [hbr, hpoly]; rfl
      simp only [map_sum, map_mul, map_pow, monomialLtP, map_prod, e1, e2] at hc
      simp only [hbr] at hc
      have key := hind (fun I J => restrictYZero (c I J).1)
        (fun I J => isRestricted_restrictYZero hR ((memT _).1 (c I J).2)) hc I J
      rw [hbr, key, zero_pow hp.ne_zero]
    obtain ⟨e, he1, he⟩ := exists_eval_eq_one_mul_mem_of_monomialLtP_expansion hp.two_le aa ev hev u' w' hexp hind'
    refine ⟨e.1, (memT _).1 e.2, by rw [← hbr]; exact he1, fun G hG hG0 => ?_⟩
    exact he ⟨G, (memT G).2 hG⟩ (by rw [hbr]; exact hG0)
  · exfalso
    subst hp0
    obtain ⟨c0, h0⟩ := hexp 0
    obtain ⟨c1, h1⟩ := hexp 1
    simp only [pow_zero] at h0 h1
    have h2 := aa.sub_mem h1 h0
    rw [sub_sub_sub_cancel_right, sub_zero] at h2
    have := hev h2
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
