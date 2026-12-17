import LargeCharacteristic.Foundations.SeparableGaugeSummary
import LargeCharacteristic.Foundations.SeparablePoint
import LargeCharacteristic.Foundations.SeparableTensor
import LargeCharacteristic.UncountableClosedField

noncomputable section

universe u

open MvPolynomial

open scoped TensorProduct

namespace LargeCharacteristic.CharZero

theorem exists_isSaturatedField (k : Type u) [Field k] [CharZero k] :
    ∃ (Ω : Type u) (_ : Field Ω), CharZero Ω ∧ Nonempty (k →+* Ω) ∧ IsSaturatedField Ω := by
  let R := MvPolynomial ℝ k
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  have hF : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  let f : k →+* Ω := (algebraMap F Ω).comp ((algebraMap R F).comp MvPolynomial.C)
  have hf : Function.Injective f :=
    (algebraMap F Ω).injective.comp (hF.comp (MvPolynomial.C_injective ℝ k))
  let g : ℝ → Ω := fun r => algebraMap F Ω (algebraMap R F (MvPolynomial.X r))
  have hg : Function.Injective g :=
    (algebraMap F Ω).injective.comp (hF.comp MvPolynomial.X_injective)
  have h1 : Cardinal.lift.{u} (Cardinal.mk ℝ) ≤ Cardinal.lift.{0} (Cardinal.mk Ω) :=
    Cardinal.lift_mk_le_lift_mk_of_injective hg
  have h2 : Cardinal.aleph0 < Cardinal.lift.{u} (Cardinal.mk ℝ) := by
    rw [Cardinal.mk_real, Cardinal.lift_continuum]
    exact Cardinal.aleph0_lt_continuum
  have hΩ : Cardinal.aleph0 < Cardinal.mk Ω := by
    have h3 := h2.trans_le h1
    simpa using h3
  have : CharZero Ω := charZero_of_injective_ringHom hf
  exact ⟨Ω, inferInstance, inferInstance, ⟨f⟩, isSaturatedField_of_isAlgClosed Ω hΩ⟩

theorem exists_common_zero_of_isSepClosed {k K : Type*} [Field k] [Field K] [CharZero k] [IsSepClosed k]
    (j : k →+* K) {τ : Type*} [Finite τ] (S : Set (MvPolynomial τ k))
    (h : ∃ z : τ → K, ∀ E ∈ S, MvPolynomial.eval₂ j z E = 0) :
    ∃ z : τ → k, ∀ E ∈ S, MvPolynomial.eval z E = 0 := by
  classical
  have : IsAlgClosed k := IsSepClosed.isAlgClosed_of_perfectField k
  obtain ⟨z, hz⟩ := h
  have hI : Ideal.span S ≠ ⊤ := by
    intro htop
    have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval₂Hom j z) :=
      Ideal.span_le.2 fun E hE => RingHom.mem_ker.2 (hz E hE)
    have h1 : (1 : MvPolynomial τ k) ∈ RingHom.ker (MvPolynomial.eval₂Hom j z) :=
      hle (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hM
  refine ⟨x, fun E hE => ?_⟩
  have hEM : E ∈ M := hIM (Ideal.subset_span hE)
  rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hEM
  simpa [MvPolynomial.aeval_eq_eval₂Hom] using hEM

section Descent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [CharZero k]

private theorem charZeroDescent_tmul_eq {A : Type*} [CommRing A] [Algebra k A] [IsReduced (A ⊗[k] A)]
    (φ : A →ₐ[k] Ω) (hφ : Function.Injective φ) (a : A)
    (hnil : IsNilpotent (φ a ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] φ a)) :
    φ a ⊗ₜ[k] (1 : Ω) = (1 : Ω) ⊗ₜ[k] φ a := by
  let Φ : A ⊗[k] A →ₐ[k] Ω ⊗[k] Ω := Algebra.TensorProduct.map φ φ
  have hΦ : Function.Injective Φ :=
    TensorProduct.map_injective_of_flat_flat φ.toLinearMap φ.toLinearMap hφ hφ
  have he : Φ (a ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] a) = φ a ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] φ a := by
    simp [Φ]
  have h0 : a ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] a = 0 :=
    IsReduced.eq_zero _ ((IsNilpotent.map_iff hΦ).mp (he ▸ hnil))
  rw [← sub_eq_zero, ← he, h0, map_zero]

private theorem charZeroDescent_not_isNilpotent {c : Ω} (hc : c ∉ (algebraMap k Ω).range) :
    ¬ IsNilpotent (c ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] c) := by
  classical
  intro hnil
  apply hc
  apply tensor_mem_range_of_tmul_one_eq
  by_cases halg : IsIntegral k c
  · let K := IntermediateField.adjoin k ({c} : Set Ω)
    have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional halg
    have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
    have : IsReduced (K ⊗[k] K) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] K)
    exact charZeroDescent_tmul_eq K.val K.val.injective
      ⟨c, IntermediateField.mem_adjoin_simple_self k c⟩ hnil
  · have htr : Transcendental k c := fun h => halg h.isIntegral
    have hψ : Function.Injective (Polynomial.aeval (R := k) c) :=
      (transcendental_iff_injective).mp htr
    have : IsReduced (Polynomial k ⊗[k] Polynomial k) :=
      isReduced_of_injective (polyEquivTensor k (Polynomial k)).symm
        (polyEquivTensor k (Polynomial k)).symm.injective
    have key := charZeroDescent_tmul_eq (Polynomial.aeval (R := k) c) hψ Polynomial.X
      (by simpa using hnil)
    simpa using key

private theorem charZeroDescent_mem_range (a : Ω)
    (h : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L),
      i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) → i₁ a = i₂ a) :
    a ∈ (algebraMap k Ω).range := by
  classical
  by_contra ha
  have hn := charZeroDescent_not_isNilpotent (k := k) ha
  rw [nilpotent_iff_mem_prime] at hn
  push Not at hn
  obtain ⟨P, hP, haP⟩ := hn
  let R := Ω ⊗[k] Ω ⧸ P
  let L := FractionRing R
  let f : Ω ⊗[k] Ω →+* L := (algebraMap R L).comp (Ideal.Quotient.mk P)
  have hagree : (f.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap k Ω) =
      (f.comp (Algebra.TensorProduct.includeRight : Ω →ₐ[k] Ω ⊗[k] Ω).toRingHom).comp
        (algebraMap k Ω) := by
    ext x
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have heq := h L inferInstance _ _ hagree
  have hf0 : f (a ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] a) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa using heq
  have h2 : Ideal.Quotient.mk P (a ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] a) = 0 :=
    IsFractionRing.injective R L (by rw [map_zero]; exact hf0)
  exact haP (Ideal.Quotient.eq_zero_iff_mem.mp h2)

private theorem charZeroDescent_graph {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Fin n → K)) :
    ∃ (J : Finset (Fin n)) (w : Fin n → Fin n → K), (∀ j ∈ J, w j ∈ V) ∧
      (∀ j ∈ J, ∀ j' ∈ J, w j j' = if j = j' then 1 else 0) ∧
      ∀ x ∈ V, x = ∑ j ∈ J, x j • w j := by
  classical
  let P : Finset (Fin n) → Prop := fun J => ∀ y : Fin n → K, ∃ v ∈ V, ∀ j ∈ J, v j = y j
  have hP0 : P ∅ := fun y => ⟨0, V.zero_mem, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  have hPJ : P J := (Finset.mem_filter.mp hJ).2
  have hinj : ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0 := by
    intro x hx hxJ
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hne
    have hiJ : i ∉ J := fun h => hi (hxJ i h)
    have hPi : P (insert i J) := by
      intro y
      obtain ⟨v, hv, hvy⟩ := hPJ y
      refine ⟨v + ((y i - v i) / x i) • x, V.add_mem hv (V.smul_mem _ hx), fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [hvy j hj, hxJ j hj]
    have := hmax (insert i J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
    rw [Finset.card_insert_of_notMem hiJ] at this
    omega
  choose w hwV hw using hPJ
  refine ⟨J, fun j => w (fun j' => if j = j' then 1 else 0), fun j _ => hwV _,
    fun j _ j' hj' => hw _ j' hj', ?_⟩
  intro x hx
  have hz := hinj (x - ∑ j ∈ J, x j • w (fun j' => if j = j' then 1 else 0))
    (V.sub_mem hx (V.sum_mem fun j _ => V.smul_mem _ (hwV _))) ?_
  · exact sub_eq_zero.mp hz
  · intro j' hj'
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · rw [hw _ j' hj', if_pos rfl, mul_one, sub_self]
    · intro j _ hne
      rw [hw _ j' hj', if_neg hne, mul_zero]
    · intro h
      exact absurd hj' h

private theorem charZeroDescent_map_span {n : ℕ} (V : Submodule Ω (Fin n → Ω))
    (T : Set (Fin n → k)) (hT : ∀ z ∈ T, ⇑(algebraMap k Ω) ∘ z ∈ V) :
    ∀ z ∈ Submodule.span k T, ⇑(algebraMap k Ω) ∘ z ∈ V := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hT z hz
  | zero =>
    have : ⇑(algebraMap k Ω) ∘ (0 : Fin n → k) = 0 := by
      funext m
      simp
    rw [this]
    exact V.zero_mem
  | add y z _ _ hy hz =>
    have : ⇑(algebraMap k Ω) ∘ (y + z) = ⇑(algebraMap k Ω) ∘ y + ⇑(algebraMap k Ω) ∘ z := by
      funext m
      simp
    rw [this]
    exact V.add_mem hy hz
  | smul c y _ hy =>
    have : ⇑(algebraMap k Ω) ∘ (c • y) = algebraMap k Ω c • (⇑(algebraMap k Ω) ∘ y) := by
      funext m
      simp
    rw [this]
    exact V.smul_mem _ hy

end Descent

theorem descent_submodule {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [CharZero k] {n : ℕ}
    (W : Submodule Ω (Fin n → Ω))
    (h : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L),
      i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) →
      Submodule.span L ((fun x => ⇑i₁ ∘ x) '' (W : Set (Fin n → Ω))) =
        Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω)))) :
    ∃ W₀ : Submodule k (Fin n → k),
      W = Submodule.span Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) '' (W₀ : Set (Fin n → k))) := by
  classical
  obtain ⟨J, w, hwW, hwδ, hrepr⟩ := charZeroDescent_graph W
  have hent : ∀ j ∈ J, ∀ m, w j m ∈ (algebraMap k Ω).range := by
    intro j hj m
    refine charZeroDescent_mem_range _ fun L _ i₁ i₂ hagree => ?_
    have hspan := h L _ i₁ i₂ hagree
    have key : ∀ y ∈ Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω))),
        y = ∑ j' ∈ J, y j' • (⇑i₂ ∘ w j') := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        conv_lhs => rw [hrepr x hx]
        funext m'
        simp [Finset.sum_apply, map_sum]
      | zero => simp
      | add y z _ _ hy hz =>
        conv_lhs => rw [hy, hz]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      | smul c y _ hy =>
        conv_lhs => rw [hy]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    have h1 : ⇑i₁ ∘ w j ∈ Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω))) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨w j, hwW j hj, rfl⟩
    have h3 : ∑ j' ∈ J, (⇑i₁ ∘ w j) j' • (⇑i₂ ∘ w j') = ⇑i₂ ∘ w j := by
      rw [Finset.sum_eq_single j]
      · simp [hwδ j hj j hj]
      · intro j' hj' hne
        simp [hwδ j hj j' hj', Ne.symm hne]
      · intro hn
        exact absurd hj hn
    exact congrFun ((key _ h1).trans h3) m
  have hent' : ∀ j ∈ J, ∀ m, ∃ c : k, algebraMap k Ω c = w j m :=
    fun j hj m => RingHom.mem_range.mp (hent j hj m)
  choose! w₀ hw₀ using hent'
  have hw₀' : ∀ j ∈ J, ⇑(algebraMap k Ω) ∘ w₀ j = w j := fun j hj => funext (hw₀ j hj)
  refine ⟨Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n))), le_antisymm ?_ ?_⟩
  · intro x hx
    rw [hrepr x hx]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨w₀ j, Submodule.subset_span ⟨j, hj, rfl⟩, hw₀' j hj⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine charZeroDescent_map_span W _ ?_ z hz
    rintro _ ⟨j, hj, rfl⟩
    rw [hw₀' j hj]
    exact hwW j hj

end LargeCharacteristic.CharZero

end
