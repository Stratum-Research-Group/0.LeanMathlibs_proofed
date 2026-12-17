import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

section JetsAux

variable {σ K : Type*} [Fintype σ] [Field K]

private theorem jets_map_mem_pow (χ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hχ : ∀ x, x ∈ seriesMaximalIdeal σ K → χ x ∈ seriesMaximalIdeal σ K)
    {g : MvPowerSeries σ K} {n : ℕ} (hg : g ∈ seriesMaximalIdeal σ K ^ n) :
    χ g ∈ seriesMaximalIdeal σ K ^ n := by
  have hle : Ideal.map χ (seriesMaximalIdeal σ K ^ n) ≤ seriesMaximalIdeal σ K ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono
      (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (hχ x hx)) n
  exact hle (Ideal.mem_map_of_mem χ hg)

private theorem jets_algEquiv_X_mem (φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K) (s : σ) :
    φ (X s) ∈ seriesMaximalIdeal σ K := by
  have h := FormalInverseFunction.algEquiv_mem_pow φ (n := 1) (g := X s)
    (by rw [pow_one]; exact X_mem_seriesMaximalIdeal s)
  rwa [pow_one] at h

private theorem jets_algEquiv_eq_subst (φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K)
    (g : MvPowerSeries σ K) : φ g = subst (fun s => φ (X s)) g := by
  have ham := jets_algEquiv_X_mem φ
  have ha : HasSubst (fun s => φ (X s)) :=
    hasSubst_of_constantCoeff_zero fun s => mem_seriesMaximalIdeal.1 (ham s)
  have hpoly : ∀ P : MvPolynomial σ K,
      φ (P : MvPowerSeries σ K) = subst (fun s => φ (X s)) (P : MvPowerSeries σ K) := by
    intro P
    rw [subst_coe]
    have hext : φ.toAlgHom.comp (MvPolynomial.coeToMvPowerSeries.algHom K) =
        MvPolynomial.aeval (fun s => φ (X s)) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
    have h2 := congrArg (fun Φ => Φ P) hext
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using h2
  have hψm : ∀ x, x ∈ seriesMaximalIdeal σ K →
      (substAlgHom (R := K) ha).toRingHom x ∈ seriesMaximalIdeal σ K := by
    intro x hx
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, mem_seriesMaximalIdeal]
    exact constantCoeff_subst_eq_zero ha (fun s => mem_seriesMaximalIdeal.1 (ham s))
      (mem_seriesMaximalIdeal.1 hx)
  rw [← sub_eq_zero]
  refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun n => ?_
  have hr : g - ((MvPowerSeries.truncTotal n g : MvPolynomial σ K) : MvPowerSeries σ K) ∈
      seriesMaximalIdeal σ K ^ n := by
    rw [← le_seriesOrder_iff_mem_pow]
    refine nat_le_order fun e he => ?_
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ he, sub_self]
  have hψ := jets_map_mem_pow (substAlgHom (R := K) ha).toRingHom hψm hr
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] at hψ
  have e : φ g - subst (fun s => φ (X s)) g =
      (φ (g - (MvPowerSeries.truncTotal n g : MvPowerSeries σ K)) -
        subst (fun s => φ (X s)) (g - (MvPowerSeries.truncTotal n g : MvPowerSeries σ K))) +
      (φ (MvPowerSeries.truncTotal n g : MvPowerSeries σ K) -
        subst (fun s => φ (X s)) (MvPowerSeries.truncTotal n g : MvPowerSeries σ K)) := by
    rw [map_sub, subst_sub ha]
    ring
  rw [e, ← hpoly, sub_self, add_zero]
  exact Ideal.sub_mem _ (FormalInverseFunction.algEquiv_mem_pow φ hr) hψ

end JetsAux

private theorem jets_map_subst {σ k J k' : Type*} [Field k] [CommRing J] [Algebra k J] [Field k']
    [Algebra k k'] (ρ : J →ₐ[k] k') {a : σ → MvPowerSeries σ J} (ha : HasSubst a)
    (g : MvPowerSeries σ k) :
    map (ρ : J →+* k') (subst a g) = subst (fun s => map (ρ : J →+* k') (a s)) g := by
  ext e
  rw [coeff_map, coeff_subst ha, coeff_subst (ha.map (ρ : J →+* k'))]
  rw [show ((ρ : J →+* k') (finsum fun d => coeff d g • coeff e (d.prod fun s e => a s ^ e))) =
      (ρ : J →+* k').toAddMonoidHom (finsum fun d => coeff d g • coeff e (d.prod fun s e => a s ^ e))
      from rfl]
  rw [AddMonoidHom.map_finsum _ (coeff_subst_finite ha g e)]
  refine finsum_congr fun d => ?_
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.coe_coe, map_smul]
  congr 1
  rw [← RingHom.coe_coe ρ, ← coeff_map, map_finsuppProd]
  simp only [map_pow]

private theorem jets_subst_map_algebraMap {σ k k' : Type*} [Field k] [Field k'] [Algebra k k']
    {b : σ → MvPowerSeries σ k'} (hb : HasSubst b) (g : MvPowerSeries σ k) :
    subst b (map (algebraMap k k') g) = subst b g := by
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X hb]
  congr 1
  funext s
  exact subst_X hb s

namespace MonicSystem

open scoped ENNReal

variable {σ k ι : Type*} [Fintype σ] [DecidableEq σ] [Field k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem jets_equation_eq {k' : Type*} [Field k'] [Algebra k k']
    (ρ : JetRing σ ι k →ₐ[k] k') (φ : MvPowerSeries σ k' ≃ₐ[k'] MvPowerSeries σ k')
    (c : ι → MvPowerSeries σ k')
    (hH : ∀ s, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetH s) = φ (X s))
    (hC : ∀ i, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetC i) = φ (c i)) (i : ι) (l : ℕ)
    (b : σ →₀ ℕ) :
    ρ (jetEquation F i l b) = coeff b (φ ((Polynomial.taylor (c i)
      ((F.f i).map (MvPowerSeries.map (σ := σ) (algebraMap k k')))).coeff (F.deg - l))) := by
  have hsub : HasSubst (fun s => φ (X s)) :=
    hasSubst_of_constantCoeff_zero fun s => mem_seriesMaximalIdeal.1 (jets_algEquiv_X_mem φ s)
  have hring : (MvPowerSeries.map (ρ : JetRing σ ι k →+* k')).comp (jetSubst (σ := σ) (ι := ι) (k := k)) =
      (φ : MvPowerSeries σ k' →+* MvPowerSeries σ k').comp (MvPowerSeries.map (algebraMap k k')) := by
    ext1 g
    have hj : jetSubst (σ := σ) (ι := ι) (k := k) g =
        subst (R := k) (fun s => (jetH (ι := ι) (k := k) s)) g := by
      simp [jetSubst]
    rw [RingHom.comp_apply, RingHom.comp_apply, hj, jets_map_subst ρ
      (hasSubst_of_constantCoeff_zero (jetH_constantCoeff (ι := ι) (k := k))) g]
    simp only [hH, RingHom.coe_coe]
    rw [jets_algEquiv_eq_subst φ, jets_subst_map_algebraMap hsub]
  have h1 : ρ (jetEquation F i l b) = coeff b ((MvPowerSeries.map (ρ : JetRing σ ι k →+* k'))
      ((Polynomial.taylor (jetC i) ((F.f i).map jetSubst)).coeff (F.deg - l))) := by
    rw [coeff_map]
    rfl
  rw [h1, ← Polynomial.coeff_map, Polynomial.map_taylor, Polynomial.map_map, hring, hC,
    ← Polynomial.map_map, ← RingHom.coe_coe φ, ← Polynomial.map_taylor, Polynomial.coeff_map]

private theorem jets_admissible_iff {k' : Type*} [Field k'] [Algebra k k']
    (ρ : JetRing σ ι k →ₐ[k] k') (φ : MvPowerSeries σ k' ≃ₐ[k'] MvPowerSeries σ k')
    (c : ι → MvPowerSeries σ k')
    (hH : ∀ s, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetH s) = φ (X s))
    (hC : ∀ i, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetC i) = φ (c i))
    (v : Centre σ k') (hv : ∀ s, φ (v.Y s) = X s) :
    (F.map (MvPowerSeries.map (σ := σ) (algebraMap k k'))).Admissible c v ↔
      JetAdmissible F ρ v.w := by
  simp only [Admissible, JetAdmissible, map_deg, map_f, v.mem_ideal_iff hv,
    jets_equation_eq F ρ φ c hH hC]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨fun s => ⟨v.nonneg s, hw s⟩, fun i l b hl hlμ hb => ?_⟩
    by_contra hne
    exact absurd (h i l hl hlμ b hne) (not_le.2 hb)
  · rintro ⟨hw, h⟩
    refine ⟨fun s => (hw s).2, fun i l hl hlμ b hne => ?_⟩
    by_contra hlt
    exact hne (h i l b hl hlμ (not_le.1 hlt))

theorem jets_exists_point {k' : Type*} [Field k'] [Algebra k k'] (c : ι → MvPowerSeries σ k')
    (Y : σ → MvPowerSeries σ k') (hY : IsParameters Y) :
    ∃ ρ : JetRing σ ι k →ₐ[k] k', ρ jetDetEquation = 0 ∧
      ∀ v : Centre σ k', v.Y = Y →
        ((F.map (MvPowerSeries.map (σ := σ) (algebraMap k k'))).Admissible c v ↔
          JetAdmissible F ρ v.w) := by
  classical
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters hY
  set M : Matrix σ σ k' := Matrix.of fun s t => MvPowerSeries.coeff (Finsupp.single t 1) (φ (X s))
    with hM
  have hdet : M.det ≠ 0 := by
    have hpar : IsParameters (fun s => φ (X s)) :=
      FormalInverseFunction.isParameters_of_isStraightenable ⟨φ.symm, fun s => by simp⟩
    have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hpar.linearIndependent
    exact ((Matrix.isUnit_iff_isUnit_det M).1 hu).ne_zero
  let vals : JetVar σ ι → k' := fun v => match v with
    | Sum.inl (s, b) => MvPowerSeries.coeff b.1 (φ (X s))
    | Sum.inr (Sum.inl (i, b)) => MvPowerSeries.coeff b (φ (c i))
    | Sum.inr (Sum.inr _) => M.det⁻¹
  let ρ : JetRing σ ι k →ₐ[k] k' := MvPolynomial.aeval vals
  have hH : ∀ s, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetH s) = φ (X s) := by
    intro s
    ext b
    rw [MvPowerSeries.coeff_map]
    by_cases hb : b = 0
    · subst hb
      have h0 : MvPowerSeries.coeff 0 (jetH (ι := ι) (k := k) s) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact jetH_constantCoeff s
      rw [h0, map_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (mem_seriesMaximalIdeal.1 (jets_algEquiv_X_mem φ s)).symm
    · have h1 : MvPowerSeries.coeff b (jetH (ι := ι) (k := k) s) =
          MvPolynomial.X (Sum.inl (s, ⟨b, hb⟩)) := by
        change jetH s b = _
        simp [jetH, hb]
      rw [h1]
      simp [ρ, vals]
  have hC : ∀ i, MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetC i) = φ (c i) := by
    intro i
    ext b
    rw [MvPowerSeries.coeff_map]
    change ρ (MvPolynomial.X (Sum.inr (Sum.inl (i, b)))) = _
    simp [ρ, vals]
  have hE0 : ρ jetDetEquation = 0 := by
    have hent : (Matrix.of fun s t : σ => MvPowerSeries.coeff (Finsupp.single t 1)
        (jetH (ι := ι) (k := k) s)).map ρ = M := by
      ext s t
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single t 1)) (hH s)
      rw [MvPowerSeries.coeff_map] at h
      simpa [hM] using h
    have hδ : ρ (MvPolynomial.X (Sum.inr (Sum.inr ()))) = M.det⁻¹ := by
      simp [ρ, vals]
    rw [jetDetEquation, map_sub, map_mul, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply, hent, hδ,
      inv_mul_cancel₀ hdet, sub_self]
  exact ⟨ρ, hE0, fun v hv => jets_admissible_iff F ρ φ c hH hC v (fun s => by rw [hv]; exact hφ s)⟩

theorem jets_exists_pair {k' : Type*} [Field k'] [Algebra k k']
    (ρ : JetRing σ ι k →ₐ[k] k') (hρ : ρ jetDetEquation = 0) :
    ∃ (c : ι → MvPowerSeries σ k') (Y : σ → MvPowerSeries σ k'), IsParameters Y ∧
      ∀ v : Centre σ k', v.Y = Y →
        ((F.map (MvPowerSeries.map (σ := σ) (algebraMap k k'))).Admissible c v ↔
          JetAdmissible F ρ v.w) := by
  classical
  set H : σ → MvPowerSeries σ k' := fun s => MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetH s)
    with hHdef
  set M : Matrix σ σ k' := Matrix.of fun s t => MvPowerSeries.coeff (Finsupp.single t 1) (H s)
    with hM
  have hent : (Matrix.of fun s t : σ => MvPowerSeries.coeff (Finsupp.single t 1)
      (jetH (ι := ι) (k := k) s)).map ρ = M := by
    ext s t
    simp [hM, hHdef, MvPowerSeries.coeff_map]
  have hdet : M.det ≠ 0 := by
    intro h0
    have h := hρ
    rw [jetDetEquation, map_sub, map_mul, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply, hent, h0,
      mul_zero, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  have hpar : IsParameters H := by
    refine ⟨fun s => mem_seriesMaximalIdeal.2 ?_, ?_⟩
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hHdef, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, jetH_constantCoeff, map_zero]
    · exact Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet))
  obtain ⟨χ, hχ⟩ := FormalInverseFunction.isStraightenable_of_isParameters hpar
  refine ⟨fun i => χ (MvPowerSeries.map (ρ : JetRing σ ι k →+* k') (jetC i)), fun s => χ (X s),
    FormalInverseFunction.isParameters_of_isStraightenable ⟨χ.symm, fun s => by simp⟩,
    fun v hv => ?_⟩
  refine jets_admissible_iff F ρ χ.symm _ (fun s => ?_) (fun i => by simp) v
    (fun s => by rw [hv]; simp)
  rw [← hχ s, AlgEquiv.symm_apply_apply]

end MonicSystem

end LargeCharacteristic

end
