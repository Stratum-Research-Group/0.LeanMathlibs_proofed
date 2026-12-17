import LargeCharacteristic.CentreFacts
import LargeCharacteristic.Foundations.SeparablePoint

noncomputable section

namespace LargeCharacteristic

namespace SeriesDescent

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

theorem mem_pow_of_coeff {g : MvPowerSeries σ k} {N : ℕ}
    (h : ∀ e : σ →₀ ℕ, e.degree < N → coeff e g = 0) : g ∈ seriesMaximalIdeal σ k ^ N :=
  (le_seriesOrder_iff_mem_pow g N).1 (nat_le_order h)

theorem coeff_eq_zero_of_mem_pow {g : MvPowerSeries σ k} {N : ℕ}
    (hg : g ∈ seriesMaximalIdeal σ k ^ N) {e : σ →₀ ℕ} (he : e.degree < N) : coeff e g = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) ((le_seriesOrder_iff_mem_pow g N).2 hg))

theorem hasSubst_of_mem {a : σ → MvPowerSeries σ k} (ha : ∀ s, a s ∈ seriesMaximalIdeal σ k) :
    HasSubst a :=
  hasSubst_of_constantCoeff_zero fun s => mem_seriesMaximalIdeal.1 (ha s)

theorem subst_mem_pow {a : σ → MvPowerSeries σ k} (ha : ∀ s, a s ∈ seriesMaximalIdeal σ k)
    {g : MvPowerSeries σ k} {N : ℕ} (hg : g ∈ seriesMaximalIdeal σ k ^ N) :
    subst a g ∈ seriesMaximalIdeal σ k ^ N := by
  rw [← le_seriesOrder_iff_mem_pow] at hg ⊢
  have h1 := le_order_subst (hasSubst_of_mem ha) g
  have h2 : (1 : ℕ∞) ≤ ⨅ s, (a s).order := by
    refine le_iInf fun s => ?_
    have h3 := (le_seriesOrder_iff_mem_pow (a s) 1).2 (by rw [pow_one]; exact ha s)
    exact_mod_cast h3
  calc ((N : ℕ) : ℕ∞) ≤ 1 * g.order := by rw [one_mul]; exact hg
    _ ≤ (⨅ s, (a s).order) * g.order := by gcongr
    _ ≤ _ := h1

theorem subst_sub_subst_mem_pow {a b : σ → MvPowerSeries σ k}
    (ha : ∀ s, a s ∈ seriesMaximalIdeal σ k) (hb : ∀ s, b s ∈ seriesMaximalIdeal σ k) {M : ℕ}
    (hab : ∀ s, a s - b s ∈ seriesMaximalIdeal σ k ^ M) (g : MvPowerSeries σ k) :
    subst a g - subst b g ∈ seriesMaximalIdeal σ k ^ M := by
  refine mem_pow_of_coeff fun e he => ?_
  rw [map_sub, sub_eq_zero, coeff_subst (hasSubst_of_mem ha), coeff_subst (hasSubst_of_mem hb)]
  refine finsum_congr fun d => ?_
  congr 1
  have hq : Ideal.Quotient.mk (seriesMaximalIdeal σ k ^ M) (d.prod fun s e => a s ^ e) =
      Ideal.Quotient.mk (seriesMaximalIdeal σ k ^ M) (d.prod fun s e => b s ^ e) := by
    rw [map_finsuppProd, map_finsuppProd]
    refine Finset.prod_congr rfl fun s _ => ?_
    show Ideal.Quotient.mk _ (a s ^ d s) = Ideal.Quotient.mk _ (b s ^ d s)
    rw [map_pow, map_pow, Ideal.Quotient.eq.2 (hab s)]
  have hmem := Ideal.Quotient.eq.1 hq
  have h0 := coeff_eq_zero_of_mem_pow hmem he
  rwa [map_sub, sub_eq_zero] at h0

theorem algEquiv_eq_subst (α : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    (g : MvPowerSeries σ k) : α g = subst (fun s => α (X s)) g := by
  classical
  have hm : ∀ s, α (X s) ∈ seriesMaximalIdeal σ k := fun s => by
    have h := FormalInverseFunction.algEquiv_mem_pow α (n := 1)
      (g := (X s : MvPowerSeries σ k)) (by rw [pow_one]; exact X_mem_seriesMaximalIdeal s)
    rwa [pow_one] at h
  have ha := hasSubst_of_mem hm
  rw [← sub_eq_zero]
  refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun N => ?_
  set P : MvPolynomial σ k := truncTotal N g with hP
  have hgP : g - (P : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k ^ N := by
    refine mem_pow_of_coeff fun e he => ?_
    rw [map_sub, MvPolynomial.coeff_coe, hP, coeff_truncTotal _ he, sub_self]
  have hpoly : α (P : MvPowerSeries σ k) = subst (fun s => α (X s)) (P : MvPowerSeries σ k) := by
    rw [subst_coe]
    have hext : (α.toAlgHom.comp (MvPolynomial.coeToMvPowerSeries.algHom k)) =
        MvPolynomial.aeval (fun s => α (X s)) := by
      refine MvPolynomial.algHom_ext fun s => ?_
      simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
    have h := congrArg (fun F => F P) hext
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using h
  have e : α g - subst (fun s => α (X s)) g =
      α (g - (P : MvPowerSeries σ k)) - subst (fun s => α (X s)) (g - (P : MvPowerSeries σ k)) := by
    rw [map_sub, subst_sub ha, hpoly]
    ring
  rw [e]
  exact Ideal.sub_mem _ (FormalInverseFunction.algEquiv_mem_pow α hgP) (subst_mem_pow hm hgP)

theorem isParameters_algEquiv (α : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k)
    {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) : IsParameters (fun s => α (Y s)) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Y).1 hY
  exact (isParameters_iff_isStraightenable _).2 ⟨α.symm.trans φ, fun s => by simp [hφ]⟩

def centreMap (α : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (C : Centre σ k) : Centre σ k :=
  ⟨fun s => α (C.Y s), C.w, isParameters_algEquiv α C.isParameters, C.nonneg⟩

theorem ideal_centreMap (α : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (C : Centre σ k)
    (a : ℝ) : (centreMap α C).ideal a = Ideal.map α (C.ideal a) := by
  rw [Centre.ideal, Centre.ideal, Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨familyMonomial C.Y b, ⟨b, hb, rfl⟩, by simp [familyMonomial, centreMap, map_prod]⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simp [familyMonomial, centreMap, map_prod]⟩

theorem exponentWeight_nonneg (C : Centre σ k) (b : σ →₀ ℕ) : 0 ≤ exponentWeight C.w b :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)

theorem mem_ideal_of_le_value (C : Centre σ k) {a : ℝ} {g : MvPowerSeries σ k}
    (h : ENNReal.ofReal a ≤ C.value g) : g ∈ C.ideal a := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.value_eq_iInf hφ] at h
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have h1 := h.trans (iInf₂_le b hb)
  rcases le_total a 0 with ha | ha
  · exact ha.trans (exponentWeight_nonneg C b)
  · exact (ENNReal.ofReal_le_ofReal_iff (exponentWeight_nonneg C b)).1 h1

theorem pow_mem_ideal (C : Centre σ k) {x : MvPowerSeries σ k} {c : ℝ} (hx : x ∈ C.ideal c) :
    ∀ m : ℕ, x ^ m ∈ C.ideal (m * c)
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
    exact Submodule.mem_top
  | m + 1 => by
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (pow_mem_ideal C hx m) hx)

theorem ideal_le_of_mem (C C' : Centre σ k) (hw : C'.w = C.w)
    (h : ∀ s, C'.Y s ∈ C.ideal (C.w s)) (a : ℝ) : C'.ideal a ≤ C.ideal a := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have key : ∀ t : Finset σ, ∏ s ∈ t, C'.Y s ^ b s ∈ C.ideal (∑ s ∈ t, (b s : ℝ) * C.w s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (pow_mem_ideal C (h s) (b s)) ih)
  have hb' : a ≤ ∑ s, (b s : ℝ) * C.w s := by
    have := hb
    rw [hw] at this
    exact this
  exact C.ideal_antitone hb' (key Finset.univ)

theorem pow_le_ideal (C : Centre σ k) {μ : ℝ} (hμ : 0 ≤ μ) (hw : ∀ s, μ ≤ C.w s) (M : ℕ)
    {g : MvPowerSeries σ k} (hg : g ∈ seriesMaximalIdeal σ k ^ M) : g ∈ C.ideal (M * μ) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hφg := FormalInverseFunction.algEquiv_mem_pow φ hg
  have hdeg : M ≤ b.degree := by
    by_contra hlt
    exact hb (coeff_eq_zero_of_mem_pow hφg (not_le.1 hlt))
  calc (M : ℝ) * μ ≤ (b.degree : ℝ) * μ := by gcongr
    _ = ∑ s, (b s : ℝ) * μ := by rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ s, (b s : ℝ) * C.w s := Finset.sum_le_sum fun s _ => by gcongr; exact hw s

section Specialise

variable {p : ℕ}

theorem specialise [Fact p.Prime] {k₀ k₁ : Type*} [Field k₀] [Field k₁] [CharP k₀ p]
    [IsSepClosed k₀] [Algebra k₀ k₁] (hj : IsPSeparable p (algebraMap k₀ k₁))
    {ι : Type*} [Finite ι] (M : ℕ) (U : σ → MvPowerSeries σ k₁) (hU : IsParameters U)
    (hUM : ∀ s (e : σ →₀ ℕ), M ≤ e.degree → coeff e (U s) = 0)
    (G : ι → MvPowerSeries σ k₁) (hGM : ∀ i (e : σ →₀ ℕ), M ≤ e.degree → coeff e (G i) = 0) :
    ∃ (U₀ : σ → MvPowerSeries σ k₀) (G₀ : ι → MvPowerSeries σ k₀) (ℓ : k₁ →ₗ[k₀] k₀),
      IsParameters U₀ ∧ (∀ i e, coeff e (G₀ i) = ℓ (coeff e (G i))) ∧
      (∀ (h : MvPowerSeries σ k₀) (b : σ →₀ ℕ) (c : k₀),
        coeff b (subst U (map (algebraMap k₀ k₁) h)) = algebraMap k₀ k₁ c →
          coeff b (subst U₀ h) = c) ∧
      (∀ i (b : σ →₀ ℕ) (c : k₀), coeff b (subst U (G i)) = algebraMap k₀ k₁ c →
        coeff b (subst U₀ (G₀ i)) = c) := by
  classical
  set A : Matrix σ σ k₁ := Matrix.of fun s t => coeff (Finsupp.single t 1) (U s) with hA
  have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hU.linearIndependent
  have hAd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hAu).ne_zero
  have hEf : {e : σ →₀ ℕ | e.degree < M}.Finite := Finsupp.finite_of_degree_lt M
  set gens : Set k₁ :=
    ((fun q : σ × (σ →₀ ℕ) => coeff q.2 (U q.1)) '' (Set.univ ×ˢ {e | e.degree < M})) ∪
      ((fun q : ι × (σ →₀ ℕ) => coeff q.2 (G q.1)) '' (Set.univ ×ˢ {e | e.degree < M})) ∪
        {A.det⁻¹} with hgens
  have hgf : gens.Finite :=
    (((Set.finite_univ.prod hEf).image _).union ((Set.finite_univ.prod hEf).image _)).union
      (Set.finite_singleton _)
  set C : Subalgebra k₀ k₁ := Algebra.adjoin k₀ gens with hC
  have : Algebra.FiniteType k₀ C := Algebra.FiniteType.adjoin_of_finite hgf
  have hUC : ∀ s e, coeff e (U s) ∈ C := by
    intro s e
    by_cases he : e.degree < M
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨(s, e), ⟨trivial, he⟩, rfl⟩))
    · rw [hUM s e (not_lt.1 he)]
      exact C.zero_mem
  have hGC : ∀ i e, coeff e (G i) ∈ C := by
    intro i e
    by_cases he : e.degree < M
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(i, e), ⟨trivial, he⟩, rfl⟩))
    · rw [hGM i e (not_lt.1 he)]
      exact C.zero_mem
  have hdC : A.det⁻¹ ∈ C := Algebra.subset_adjoin (Or.inr rfl)
  let v : C →+* k₁ := C.val
  have hv : Function.Injective v := Subtype.val_injective
  have hvalg : ∀ x : k₀, v (algebraMap k₀ C x) = algebraMap k₀ k₁ x := fun x => C.val.commutes x
  let UC : σ → MvPowerSeries σ C := fun s e => ⟨coeff e (U s), hUC s e⟩
  let GC : ι → MvPowerSeries σ C := fun i e => ⟨coeff e (G i), hGC i e⟩
  have hUCv : ∀ s, map v (UC s) = U s := fun s => by ext e; rfl
  have hGCv : ∀ i, map v (GC i) = G i := fun i => by ext e; rfl
  have hU0 : ∀ s, constantCoeff (U s) = 0 := fun s => mem_seriesMaximalIdeal.1 (hU.mem_maximalIdeal s)
  have hUC0 : ∀ s, constantCoeff (UC s) = 0 := by
    intro s
    apply hv
    rw [map_zero, ← hU0 s, ← hUCv s, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map]
  have hsubC : HasSubst UC := hasSubst_of_constantCoeff_zero hUC0
  have htrans : ∀ f : MvPowerSeries σ C, map v (subst UC f) = subst U (map v f) := by
    intro f
    rw [map_subst hsubC]
    simp only [hUCv]

  have hsepC : IsPSeparable p (algebraMap k₀ (FractionRing C)) := by
    let L : FractionRing C →+* k₁ := IsFractionRing.lift (K := FractionRing C) hv
    have hL : L.comp (algebraMap k₀ (FractionRing C)) = algebraMap k₀ k₁ := by
      ext x
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k₀ C (FractionRing C),
        IsFractionRing.lift_algebraMap, hvalg]
    apply IsPSeparable.of_comp (j₂ := L)
    rw [hL]
    exact hj
  obtain ⟨χ⟩ := separable_exists_algHom (p := p) (k := k₀) (C := C) hsepC
  let χr : C →+* k₀ := χ
  have hχalg : ∀ x : k₀, χr (algebraMap k₀ C x) = x := fun x => χ.commutes x

  let χ' : Subalgebra.toSubmodule C →ₗ[k₀] k₀ :=
    { toFun := fun x => χ ⟨x.1, x.2⟩
      map_add' := fun x y => by
        rw [← map_add]
        rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        rfl }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend χ'
  have hℓv : ∀ x : C, ℓ (v x) = χr x := fun x => by
    have h1 := LinearMap.congr_fun hℓ ⟨x.1, x.2⟩
    exact h1
  refine ⟨fun s => map χr (UC s), fun i => map χr (GC i), ℓ, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨fun s => ?_, ?_⟩
    · rw [mem_seriesMaximalIdeal, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hUC0 s, map_zero]
    · set AC : Matrix σ σ C := Matrix.of fun s t => coeff (Finsupp.single t 1) (UC s) with hAC
      have hACv : v.mapMatrix AC = A := by
        ext s t
        rfl
      have hdet : IsUnit AC.det := by
        have hmul : AC.det * ⟨A.det⁻¹, hdC⟩ = 1 := by
          apply hv
          rw [map_mul, map_one, RingHom.map_det, hACv]
          exact mul_inv_cancel₀ hAd
        exact IsUnit.of_mul_eq_one _ hmul
      have hdet0 : IsUnit (χr.mapMatrix AC).det := by
        rw [← RingHom.map_det]
        exact hdet.map χr
      have hrows := Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 hdet0)
      convert hrows using 1
      funext s t
      simp [linearPart, AC, Matrix.row, coeff_map]
  · intro i e
    rw [coeff_map]
    exact (hℓv _).symm
  · intro h b c hbc
    have hhC : map v (map (algebraMap k₀ C) h) = map (algebraMap k₀ k₁) h := by
      ext e
      rw [coeff_map, coeff_map, coeff_map, hvalg]
    have hhχ : map χr (map (algebraMap k₀ C) h) = h := by
      ext e
      rw [coeff_map, coeff_map, hχalg]
    rw [← hhC, ← htrans, coeff_map, ← hvalg] at hbc
    have h1 := hv hbc
    rw [← hhχ, ← map_subst hsubC, coeff_map, h1, hχalg]
  · intro i b c hbc
    rw [← hGCv, ← htrans, coeff_map, ← hvalg] at hbc
    have h1 := hv hbc
    rw [← map_subst hsubC, coeff_map, h1, hχalg]

end Specialise

end SeriesDescent

end LargeCharacteristic

end
