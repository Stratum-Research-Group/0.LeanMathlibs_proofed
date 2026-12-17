import Desingularization.LogResolution.ThickLocalUniformization.BoundedSeriesSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] {P : K →+* Ω} {σ σ' : Type}

theorem HasValueAt.rename [Finite σ] {b' : σ' → Ω} (hb : ∀ i, ‖b' i‖ ≤ 1) (e : σ ↪ σ') {F : MvPowerSeries σ K} {z : Ω}
    (h : HasValueAt P (fun i => b' (e i)) F z) : HasValueAt P b' (MvPowerSeries.rename e F) z := by
  rw [rename_eq_subst]
  exact HasValueAt.subst hb (fun i => by simp) (fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X _) (fun i => HasValueAt.hasValueAt_X _) h

structure IsBoundedConstantCoeffSection (P : K →+* Ω) (τ : K →+* MvPowerSeries σ K) : Prop where
  id0 : ∀ f, constantCoeff (τ f) = f
  bounded_apply : ∀ f, CoeffsBoundedBy P (τ f) ‖P f‖

variable {τ : K →+* MvPowerSeries σ K} {b : σ → Ω}

theorem IsBoundedConstantCoeffSection.comp_rename [Finite σ] (h : IsBoundedConstantCoeffSection P τ) (e : σ ↪ σ') : IsBoundedConstantCoeffSection P ((rename (R := K) e).toRingHom.comp τ) :=
  ⟨fun f => by simp [h.id0], fun f => by
    show CoeffsBoundedBy P (MvPowerSeries.rename e (τ f)) _
    rw [rename_eq_subst]; exact (h.bounded_apply f).subst (fun i => by simp) fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X _⟩

theorem IsBoundedConstantCoeffSection.exists_ringHom_hasValueAt [CompleteSpace Ω] (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b)
    (hS : ∀ f : K, ∃ x y : K, y ≠ 0 ∧ f = x / y ∧ (∃ z, HasValueAt P b (τ x) z) ∧ ∃ z, HasValueAt P b (τ y) z) :
    ∃ χ : K →+* Ω, ∀ f, HasValueAt P b (τ f) (χ f) := by
  have hex : ∀ f, ∃ z, HasValueAt P b (τ f) z := fun f => by
    obtain ⟨x, y, hy, rfl, ⟨zx, hx⟩, zy, hzy⟩ := hS f
    have hPy : ‖P y‖ ≠ 0 := by simpa using hy
    refine exists_hasValueAt_of_approx_quotients hg ⟨_, h.bounded_apply _⟩ fun ε hε => ⟨C y⁻¹ * τ y, C y⁻¹ * τ x, _, _, (HasValueAt.hasValueAt_C _).mul hg.1 hzy,
      (HasValueAt.hasValueAt_C _).mul hg.1 hx, ?_, by rw [map_mul, constantCoeff_C, h.id0, inv_mul_cancel₀ hy], ?_⟩
    · have := (CoeffsBoundedBy.of_norm_C_le (σ := σ) y⁻¹ (le_refl ‖P y⁻¹‖)).mul (h.bounded_apply y)
      rwa [map_inv₀ P y, norm_inv, inv_mul_cancel₀ hPy] at this
    · rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hy, sub_self]; exact CoeffsBoundedBy.zero hε.le
  choose χ hχ using hex
  have h1 : HasValueAt P b (τ 1) 1 := by simpa using HasValueAt.hasValueAt_C (P := P) (b := b) 1
  have h0 : HasValueAt P b (τ 0) 0 := by simpa using HasValueAt.hasValueAt_C (P := P) (b := b) 0
  exact ⟨{ toFun := χ, map_one' := (hχ 1).unique hg h1, map_zero' := (hχ 0).unique hg h0
           map_mul' := fun x y => (hχ _).unique hg (by rw [map_mul]; exact (hχ x).mul hg.1 (hχ y))
           map_add' := fun x y => (hχ _).unique hg (by rw [map_add]; exact (hχ x).add hg.1 (hχ y)) }, hχ⟩

theorem coeff_eval₂_X (τ : K →+* MvPowerSeries σ K) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (MvPolynomial.eval₂ τ X Q) =
      ∑ d ∈ Q.support, if d ≤ m then coeff (m - d) (τ (Q.coeff d)) else 0 := by
  classical
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : (∏ i ∈ d.support, (X i : MvPowerSeries σ K) ^ d i) = monomial d 1 := by
    rw [MvPowerSeries.monomial_one_eq]; rfl
  rw [this, coeff_mul_monomial, mul_one]

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_eval₂ (h : IsBoundedConstantCoeffSection P τ) (Q : MvPolynomial σ K) {m : ℝ} (hQ : CoeffsBoundedBy P (Q : MvPowerSeries σ K) m) :
    CoeffsBoundedBy P (MvPolynomial.eval₂ τ X Q) m := fun x => by
  rw [coeff_eval₂_X, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hQ.nonneg fun d _ => ?_
  split_ifs
  · exact (h.bounded_apply _ _).trans (by simpa [MvPolynomial.coeff_coe] using hQ d)
  · rw [map_zero, norm_zero]; exact hQ.nonneg

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_of_eval₂ (h : IsBoundedConstantCoeffSection P τ) (Q : MvPolynomial σ K) {m : ℝ} (hm : CoeffsBoundedBy P (MvPolynomial.eval₂ τ X Q) m) :
    CoeffsBoundedBy P (Q : MvPowerSeries σ K) m := fun d => by
  classical
  rw [MvPolynomial.coeff_coe]
  by_cases hne : Q.support.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
    simpa [hne] using hm.nonneg
  obtain ⟨d₁, hd₁, hmax⟩ := Q.support.exists_max_image (fun d => ‖P (Q.coeff d)‖) hne
  set M := ‖P (Q.coeff d₁)‖
  have hM : 0 < M := norm_pos_iff.2 ((_root_.map_ne_zero P).2 (MvPolynomial.mem_support_iff.1 hd₁))
  have hle : ∀ d, ‖P (Q.coeff d)‖ ≤ M := by
    intro d
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, norm_zero]; exact hM.le
  set S' := Q.support.filter (fun d => ‖P (Q.coeff d)‖ = M)
  obtain ⟨d₀, hmin⟩ := Finset.exists_minimal (s := S') ⟨d₁, Finset.mem_filter.2 ⟨hd₁, rfl⟩⟩
  have hd₀ := Finset.mem_filter.1 hmin.1
  refine (hle d).trans (le_trans (le_of_eq ?_) (hm d₀))
  rw [coeff_eval₂_X, ← Finset.add_sum_erase _ _ hd₀.1, if_pos le_rfl, tsub_self,
    coeff_zero_eq_constantCoeff_apply, h.id0, map_add]
  have hrest : ‖P (∑ x ∈ Q.support.erase d₀, if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0)‖ < M := by
    rw [map_sum]
    have hterm : ∀ x ∈ Q.support.erase d₀,
        ‖P (if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0)‖ < M := by
      intro x hx
      obtain ⟨hxd, hxs⟩ := Finset.mem_erase.1 hx
      split_ifs with hx'
      · refine (h.bounded_apply _ _).trans_lt (lt_of_le_of_ne (hle x) fun heq => hxd ?_)
        have hxS : x ∈ S' := Finset.mem_filter.2 ⟨hxs, heq⟩
        exact le_antisymm hx' (hmin.2 hxS hx')
      · rw [map_zero, norm_zero]; exact hM
    by_cases hn : (Q.support.erase d₀).Nonempty
    · obtain ⟨i, hi, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Q.support.erase d₀)
        (fun x => P (if x ≤ d₀ then coeff (d₀ - x) (τ (Q.coeff x)) else 0))
      exact hle'.trans_lt (hterm i (hi hn))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty, norm_zero]; exact hM
  have hx : ‖P (Q.coeff d₀)‖ = M := hd₀.2
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx]; exact hrest.ne'), hx, max_eq_left hrest.le]

theorem IsBoundedConstantCoeffSection.norm_evalHom_eq (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b) {χ : K →+* Ω} (hχ : ∀ f, HasValueAt P b (τ f) (χ f)) (Q : MvPolynomial σ K) :
    ‖evalHom χ b Q‖ = ‖evalHom P b Q‖ := by
  have hv : HasValueAt P b (MvPolynomial.eval₂ τ X Q) (evalHom χ b Q) :=
    HasValueAt.of_ringHom_mvPolynomial hg.1 (MvPolynomial.eval₂Hom τ X) (evalHom χ b) (fun c => by simpa [evalHom] using hχ c)
      (fun i => by simpa [evalHom] using HasValueAt.hasValueAt_X i) Q
  exact le_antisymm (hv.norm_le hg (h.coeffsBoundedBy_eval₂ Q (hg.coeffsBoundedBy_norm_evalHom Q))) (norm_evalHom_le_of_coeffsBoundedBy hg.1 (h.coeffsBoundedBy_of_eval₂ Q (hv.coeffsBoundedBy_norm hg)))

omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.inj (hg : IsGaussPoint P b) : Function.Injective (evalHom P b) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  ext d
  have := hg.2 Q d
  rw [hQ, norm_zero, norm_le_zero_iff, _root_.map_eq_zero] at this
  simpa using this

omit [IsUltrametricDist Ω] in
theorem exists_small_subfield_isometry_extension [Finite σ] (hg : IsGaussPoint P b) {χ : K →+* Ω} (hχ : ∀ Q, ‖evalHom χ b Q‖ = ‖evalHom P b Q‖) :
    ∃ (M : Subfield Ω) (s : M →+* Ω), Cardinal.mk M ≤ max (Cardinal.mk K) Cardinal.aleph0 ∧ (∀ z : M, ‖s z‖ = ‖(z : Ω)‖) ∧
      ∀ Q, ∃ h : evalHom P b Q ∈ M, s ⟨_, h⟩ = evalHom χ b Q := by
  have h1 := hg.inj
  have h2 : Function.Injective (evalHom χ b) := by
    rw [injective_iff_map_eq_zero] at h1 ⊢
    exact fun Q hQ => h1 Q (by rw [← norm_eq_zero, ← hχ, hQ, norm_zero])
  let A := MvPolynomial σ K
  let l1 : FractionRing A →+* Ω := IsFractionRing.lift h1
  let l2 : FractionRing A →+* Ω := IsFractionRing.lift h2
  have hl1 : ∀ Q, l1 (algebraMap A _ Q) = evalHom P b Q := fun Q => IsFractionRing.lift_algebraMap h1 Q
  have hl2 : ∀ Q, l2 (algebraMap A _ Q) = evalHom χ b Q := fun Q => IsFractionRing.lift_algebraMap h2 Q
  let e := l1.rangeRestrictFieldEquiv
  refine ⟨l1.fieldRange, l2.comp e.symm.toRingHom, ?_, fun z => ?_, fun Q => ⟨⟨algebraMap A _ Q, hl1 Q⟩, ?_⟩⟩
  · rw [← Cardinal.mk_congr e.toEquiv, Cardinal.mk_fractionRing]
    refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
    have : Cardinal.lift.{u} (Cardinal.mk σ) ≤ Cardinal.aleph0 := by
      rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0
    rw [Cardinal.lift_uzero]
    exact max_le (max_le (le_max_left _ _) (this.trans (le_max_right _ _))) (le_max_right _ _)
  · obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have e1 : ((e (algebraMap A _ n / algebraMap A _ d) : l1.fieldRange) : Ω) = l1 (algebraMap A _ n / algebraMap A _ d) := rfl
    rw [e1]
    show ‖l2 (e.symm (e _))‖ = _
    rw [RingEquiv.symm_apply_apply, map_div₀, map_div₀, hl1, hl1, hl2, hl2, norm_div, norm_div, hχ, hχ]
  · have e1 : (⟨evalHom P b Q, ⟨algebraMap A _ Q, hl1 Q⟩⟩ : l1.fieldRange) = e (algebraMap A _ Q) :=
      Subtype.ext (hl1 Q).symm
    rw [e1]
    show l2 (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply, hl2]

theorem IsBoundedConstantCoeffSection.coeffsBoundedBy_mapCoeffsToSumHom {σ₂ : Type} (h : IsBoundedConstantCoeffSection P τ) (F : MvPowerSeries σ₂ K) (t : ℝ) (hF : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (mapCoeffsToSumHom τ F) t :=
  fun d => by rw [mapCoeffsToSumHom_apply, coeff_mapCoeffsToSumFun]; exact (h.bounded_apply _ _).trans (hF _)

theorem IsBoundedConstantCoeffSection.isBoundedSeriesHomWithValues_mapCoeffsToSumHom [Finite σ] {σ₂ : Type} (h : IsBoundedConstantCoeffSection P τ) {b₂ : σ₂ → Ω} (hb : ∀ i, ‖Sum.elim b b₂ i‖ ≤ 1) {χ : K →+* Ω}
    (hχ : ∀ f, HasValueAt P b (τ f) (χ f)) : IsBoundedSeriesHomWithValues P (Sum.elim b b₂) (mapCoeffsToSumHom τ) (evalHom χ b₂) :=
  IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hb h.coeffsBoundedBy_mapCoeffsToSumHom (fun c => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_C, constantCoeff_rename, h.id0])
    (fun i => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_X, constantCoeff_X])
    (fun c => by
      rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_C]
      simpa [evalHom] using HasValueAt.rename hb Function.Embedding.inl (hχ c))
    (fun i => by rw [mapCoeffsToSumHom_apply, mapCoeffsToSumFun_X]; simpa [evalHom] using HasValueAt.hasValueAt_X (P := P) (b := Sum.elim b b₂) (Sum.inr i))

noncomputable def formalGroupLaw (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries (σ ⊕ σ) K :=
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)
noncomputable def formalGroupInverse (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries σ K := if ε i then -X i * (1 + C T * X i)⁻¹ else -X i

variable {T : K} {ε : σ → Bool}
theorem constantCoeff_formalGroupLaw (i : σ) : constantCoeff (formalGroupLaw T ε i) = 0 := by unfold formalGroupLaw; split_ifs <;> simp
theorem constantCoeff_formalGroupInverse (i : σ) : constantCoeff (formalGroupInverse T ε i) = 0 := by unfold formalGroupInverse; split_ifs <;> simp
theorem formalGroupLaw_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (formalGroupLaw T ε i) 1 := by
  unfold formalGroupLaw
  refine ((CoeffsBoundedBy.coeffsBoundedBy_one_X _).add (CoeffsBoundedBy.coeffsBoundedBy_one_X _)).add ?_
  split_ifs
  exacts [((CoeffsBoundedBy.of_norm_C_le T hT).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _)).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _), CoeffsBoundedBy.zero zero_le_one]
theorem one_add_C_mul_X_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (1 + C T * X i : MvPowerSeries σ K) 1 := CoeffsBoundedBy.one.add ((CoeffsBoundedBy.of_norm_C_le T hT).mul_of_coeffsBoundedBy_one_right (CoeffsBoundedBy.coeffsBoundedBy_one_X _))
theorem formalGroupInverse_coeffsBoundedBy_one (hT : ‖P T‖ ≤ 1) (i : σ) : CoeffsBoundedBy P (formalGroupInverse T ε i) 1 := by
  unfold formalGroupInverse
  split_ifs
  exacts [(CoeffsBoundedBy.coeffsBoundedBy_one_X _).neg.mul_of_coeffsBoundedBy_one_right ((one_add_C_mul_X_coeffsBoundedBy_one hT i).inv (by simp)), (CoeffsBoundedBy.coeffsBoundedBy_one_X _).neg]
theorem formalGroupLaw_hasValueAt {b₂ : σ → Ω} (hb : ∀ i, ‖Sum.elim b b₂ i‖ ≤ 1) (i : σ) :
    HasValueAt P (Sum.elim b b₂) (formalGroupLaw T ε i) (b i + b₂ i + (if ε i then P T else 0) * b i * b₂ i) := by
  unfold formalGroupLaw
  refine ((HasValueAt.hasValueAt_X (Sum.inl i)).add hb (HasValueAt.hasValueAt_X (Sum.inr i))).add hb ?_
  split_ifs
  · exact ((HasValueAt.hasValueAt_C T).mul hb (HasValueAt.hasValueAt_X (Sum.inl i))).mul hb (HasValueAt.hasValueAt_X (Sum.inr i))
  · simpa using HasValueAt.hasValueAt_C (P := P) (b := Sum.elim b b₂) 0
theorem formalGroupInverse_hasValueAt (hg : IsGaussPoint P b) (hT : ‖P T‖ ≤ 1) (i : σ) :
    HasValueAt P b (formalGroupInverse T ε i) (if ε i then -b i / (1 + P T * b i) else -b i) := by
  have hu : HasValueAt P b (1 + C T * X i) (1 + P T * b i) := by
    simpa using (HasValueAt.hasValueAt_C (P := P) (b := b) 1).add hg.1 ((HasValueAt.hasValueAt_C T).mul hg.1 (HasValueAt.hasValueAt_X i))
  have hn := hu.norm_eq_one hg (one_add_C_mul_X_coeffsBoundedBy_one hT i) (by simp)
  have h0 : 1 + P T * b i ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
  by_cases he : ε i = true
  · refine hasValueAt_of_approx_quotients hg.1 ⟨1, formalGroupInverse_coeffsBoundedBy_one hT i⟩ fun δ hδ => ⟨_, _, _, _, hu, (HasValueAt.hasValueAt_X i).neg, one_add_C_mul_X_coeffsBoundedBy_one hT i, by simp, ?_, ?_⟩
    · rw [formalGroupInverse, if_pos he, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp), mul_one, sub_self]; exact CoeffsBoundedBy.zero hδ.le
    · rw [if_pos he, div_mul_cancel₀ _ h0, sub_self, norm_zero]; exact hδ.le
  · rw [formalGroupInverse, if_neg he, if_neg he]; exact (HasValueAt.hasValueAt_X i).neg

theorem subst_formalGroupLaw_formalGroupInverse [Finite σ] (i : σ) : subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) (formalGroupLaw T ε i) = 0 := by
  have hc : ∀ j, constantCoeff ((Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) j) = 0 := by
    rintro (j | j); exacts [by simp, constantCoeff_formalGroupInverse j]
  rw [← substRingHom_apply _ hc, formalGroupLaw]
  by_cases he : ε i = true
  · have hu := MvPowerSeries.inv_mul_cancel (1 + C T * X i : MvPowerSeries σ K) (by simp)
    rw [if_pos he]
    simp only [map_add, map_mul, substRingHom_X, substRingHom_C, Sum.elim_inl, Sum.elim_inr, formalGroupInverse, if_pos he]
    linear_combination (-X i) * hu
  · rw [if_neg he]
    simp only [map_add, map_zero, substRingHom_X, Sum.elim_inl, Sum.elim_inr, formalGroupInverse, if_neg he]; ring

theorem IsBoundedConstantCoeffSection.exists_hasValueAt_subst_formalGroupInverse [Finite σ] [CompleteSpace Ω] (h : IsBoundedConstantCoeffSection P τ) (hg : IsGaussPoint P b) (hT : ‖P T‖ ≤ 1)
    (hgrp : ∀ f, mapCoeffsToSumHom τ (τ f) = subst (formalGroupLaw T ε) (τ f)) (g : Ω →+* Ω) (hgi : ∀ x, ‖g x‖ = ‖x‖) (hgb : ∀ i, g (b i) = b i)
    (hgT : g (P T) = P T) (hv : ∀ f, HasValueAt P b (τ f) (g (P f))) (f : K) :
    ∃ z, g z = P f ∧ HasValueAt P b (subst (formalGroupInverse T ε) (τ f)) z := by
  set w : σ → Ω := fun i => if ε i then -b i / (1 + P T * b i) else -b i with hw
  have T1 := isBoundedSeriesHomWithValues_substRingHom hg.1 constantCoeff_formalGroupInverse (formalGroupInverse_coeffsBoundedBy_one (ε := ε) hT) (w := w) (formalGroupInverse_hasValueAt hg hT)
  obtain ⟨z, hz⟩ := T1.exists_hasValueAt hg (hv f)
  refine ⟨z, ?_, by rwa [substRingHom_apply] at hz⟩
  have hc : ∀ j, constantCoeff ((Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) j) = 0 := by
    rintro (j | j); exacts [by simp, constantCoeff_formalGroupInverse j]
  have hcs := hasSubst_of_constantCoeff_zero hc
  let U : MvPowerSeries σ K →+* MvPowerSeries σ K := (substRingHom _ hc).comp (mapCoeffsToSumHom τ)
  have UC : ∀ c, U (C c) = τ c := fun c => by
    show substRingHom _ hc (mapCoeffsToSumFun τ (C c)) = _
    rw [mapCoeffsToSumFun_C, rename_eq_subst, substRingHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i => by simp) hcs]
    have : (fun s => subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K)
        (((X : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) K) ∘ (Function.Embedding.inl : σ ↪ σ ⊕ σ)) s)) = (X : σ → MvPowerSeries σ K) :=
      funext fun s => by rw [Function.comp_apply, subst_X hcs]; rfl
    rw [this]; exact congrFun subst_self _
  have UX : ∀ i, U (X i) = formalGroupInverse T ε i := fun i => by
    show substRingHom _ hc (mapCoeffsToSumFun τ (X i)) = _
    rw [mapCoeffsToSumFun_X, substRingHom_X]; rfl
  have Uτ : U (τ f) = C f := by
    show substRingHom _ hc (mapCoeffsToSumHom τ (τ f)) = _
    rw [hgrp, substRingHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_formalGroupLaw) hcs]
    have : (fun s => subst (Sum.elim X (formalGroupInverse T ε) : σ ⊕ σ → MvPowerSeries σ K) (formalGroupLaw T ε s)) = 0 := funext subst_formalGroupLaw_formalGroupInverse
    rw [this, subst_zero_eq_C_constantCoeff, h.id0]; simp
  have hgw : ∀ i, g (w i) = w i := fun i => by simp only [hw]; split_ifs <;> simp [hgb, hgT]
  have T2 : IsBoundedSeriesHomWithValues P b U (g.comp (evalHom P w)) := IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hg.1
    (fun F t hF => by
      show CoeffsBoundedBy P (substRingHom _ hc (mapCoeffsToSumHom τ F)) t
      rw [substRingHom_apply]
      exact (h.coeffsBoundedBy_mapCoeffsToSumHom F t hF).subst hc (by rintro (j | j); exacts [CoeffsBoundedBy.coeffsBoundedBy_one_X j, formalGroupInverse_coeffsBoundedBy_one hT j]))
    (fun c => by rw [UC, h.id0]) (fun i => by rw [UX, constantCoeff_formalGroupInverse]) (fun c => by rw [UC]; simpa [evalHom] using hv c)
    (fun i => by rw [UX]; simpa [evalHom, hgw] using formalGroupInverse_hasValueAt (ε := ε) hg hT i)
  have h2 : HasValueAt P b (U (τ f)) (g z) := T2.hasValueAt_of_approx hg.1 ⟨_, h.bounded_apply f⟩ fun δ hδ => by
    obtain ⟨N, Q, h1, h2, h3, -⟩ := (hv f).2 δ hδ
    refine ⟨N, Q, h1, h2, h3, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, hgi]
    exact ((hz.mul hg.1 (T1.val Q)).sub hg.1 (T1.val N)).norm_le hg (by rw [← map_mul, ← map_sub]; exact T1.bd _ _ h3)
  rw [Uτ] at h2
  exact h2.unique hg (HasValueAt.hasValueAt_C f)
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
