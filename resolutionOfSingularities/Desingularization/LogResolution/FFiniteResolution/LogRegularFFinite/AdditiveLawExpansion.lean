import Mathlib
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw

section
variable {K σ : Type*} [CommRing K]

theorem coeff_mul_pow_eq_zero (P h : MvPowerSeries σ K) (p n : ℕ)
    (hn : ∀ d : σ →₀ ℕ, d.degree < n → coeff d h = 0) (d : σ →₀ ℕ) (hd : d.degree < p * n) :
    coeff d (P * h ^ p) = 0 := by
  apply coeff_of_lt_order
  have h1 : (n : ℕ∞) ≤ h.order := nat_le_order hn
  calc (d.degree : ℕ∞) < ((p * n : ℕ) : ℕ∞) := by exact_mod_cast hd
    _ = p • (n : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ p • h.order := by gcongr
    _ ≤ (h ^ p).order := le_order_pow p
    _ ≤ P.order + (h ^ p).order := le_add_self
    _ ≤ (P * h ^ p).order := le_order_mul

theorem ringHom_ext_of_pBasis (p : ℕ) [hp : Fact p.Prime] [CharP K p] {D : ℕ} (t : Fin D → K)
    (ht : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p)
    (φ ψ : K →+* MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (φ f) = constantCoeff (ψ f))
    (ht' : ∀ i, φ (t i) = ψ (t i)) : φ = ψ := by
  have : CharP (MvPowerSeries σ K) p := charP_of_injective_ringHom (C_injective (σ := σ) (R := K)) p
  have key : ∀ n : ℕ, ∀ f : K, ∀ d : σ →₀ ℕ, d.degree < n + 1 → coeff d (φ f - ψ f) = 0 := by
    intro n
    induction n with
    | zero =>
      intro f d hd
      have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst this
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
    | succ n ih =>
      intro f d hd
      obtain ⟨a, ha, -⟩ := ht f
      have hexp : φ f - ψ f = ∑ I, (∏ i, ψ (t i) ^ (I i : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
        conv_lhs => rw [ha]
        simp only [map_sum, map_mul, map_prod, map_pow, ht']
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [hexp, map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      refine coeff_mul_pow_eq_zero _ _ p (n + 1) (fun d' hd' => ih (a I) d' hd') d ?_
      have := hp.out.two_le
      nlinarith
  ext f d
  have := key d.degree f d (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

end

section
variable {A : Type*} [CommRing A] {σ σ' : Type*}

noncomputable abbrev sumFinsuppEquiv (σ σ' : Type*) : ((σ ⊕ σ') →₀ ℕ) ≃+ (σ →₀ ℕ) × (σ' →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

theorem eq_zero_iff_sumFinsuppEquiv_eq_zero (d : (σ ⊕ σ') →₀ ℕ) : d = 0 ↔ (sumFinsuppEquiv σ σ' d).1 = 0 ∧ (sumFinsuppEquiv σ σ' d).2 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2⟩
    apply (sumFinsuppEquiv σ σ').injective
    rw [map_zero]
    exact Prod.ext h1 h2

noncomputable def flatten (F : MvPowerSeries σ' (MvPowerSeries σ A)) : MvPowerSeries (σ ⊕ σ') A :=
  fun d => coeff (sumFinsuppEquiv σ σ' d).1 (coeff (sumFinsuppEquiv σ σ' d).2 F)

theorem coeff_flatten (F : MvPowerSeries σ' (MvPowerSeries σ A)) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (flatten F) = coeff (sumFinsuppEquiv σ σ' d).1 (coeff (sumFinsuppEquiv σ σ' d).2 F) := rfl

theorem constantCoeff_flatten (F : MvPowerSeries σ' (MvPowerSeries σ A)) :
    constantCoeff (flatten F) = constantCoeff (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_flatten, map_zero]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem flatten_add (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flatten (F + G) = flatten F + flatten G := by
  ext d
  simp only [coeff_flatten, map_add]

theorem flatten_zero : flatten (0 : MvPowerSeries σ' (MvPowerSeries σ A)) = 0 := by
  ext d
  simp only [coeff_flatten, map_zero]

theorem flatten_C_C (a : A) : flatten (C (C a) : MvPowerSeries σ' (MvPowerSeries σ A)) = C a := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_C]
  have := eq_zero_iff_sumFinsuppEquiv_eq_zero d
  by_cases h2 : (sumFinsuppEquiv σ σ' d).2 = 0 <;> by_cases h1 : (sumFinsuppEquiv σ σ' d).1 = 0 <;> simp_all [coeff_C]

theorem flatten_one : flatten (1 : MvPowerSeries σ' (MvPowerSeries σ A)) = 1 := by
  have := flatten_C_C (σ := σ) (σ' := σ') (1 : A)
  simpa using this

theorem flatten_mul (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flatten (F * G) = flatten F * flatten G := by
  classical
  ext d
  rw [coeff_flatten]
  conv_rhs => rw [coeff_mul]
  conv_lhs => rw [coeff_mul, map_sum]
  simp_rw [coeff_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((sumFinsuppEquiv σ σ').symm (x.2.1, x.1.1), (sumFinsuppEquiv σ σ').symm (x.2.2, x.1.2)))
    (fun r => (((sumFinsuppEquiv σ σ' r.1).2, (sumFinsuppEquiv σ σ' r.2).2), ((sumFinsuppEquiv σ σ' r.1).1, (sumFinsuppEquiv σ σ' r.2).1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← map_add, Prod.mk_add_mk, hx.1, hx.2, Prod.mk.eta, AddEquiv.symm_apply_apply]
  · rintro ⟨r1, r2⟩ hr
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hr ⊢
    have := congrArg (sumFinsuppEquiv σ σ') hr
    rw [map_add] at this
    rw [← this]
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp
  · rintro ⟨r1, r2⟩ _
    simp
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp [coeff_flatten]

noncomputable def flattenHom (σ σ' : Type*) (A : Type*) [CommRing A] :
    MvPowerSeries σ' (MvPowerSeries σ A) →+* MvPowerSeries (σ ⊕ σ') A where
  toFun := flatten
  map_one' := flatten_one
  map_mul' := flatten_mul
  map_zero' := flatten_zero
  map_add' := flatten_add

theorem flattenHom_apply (F : MvPowerSeries σ' (MvPowerSeries σ A)) : flattenHom σ σ' A F = flatten F := rfl

theorem flatten_C_X (j : σ) : flatten (C (X j) : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inl j) := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (sumFinsuppEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (sumFinsuppEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumFinsuppEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp
  by_cases h2 : (sumFinsuppEquiv σ σ' d).2 = 0
  · by_cases h1 : (sumFinsuppEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h2, coeff_X, if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_pos h2, coeff_X, if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

theorem flatten_X (i : σ') : flatten (X i : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inr i) := by
  classical
  ext d
  rw [coeff_flatten, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr i) 1 ↔
      (sumFinsuppEquiv σ σ' d).1 = 0 ∧ (sumFinsuppEquiv σ σ' d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumFinsuppEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumFinsuppEquiv σ σ' d).2 = Finsupp.single i 1
  · by_cases h1 : (sumFinsuppEquiv σ σ' d).1 = 0
    · rw [if_pos h2, coeff_one, if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_pos h2, coeff_one, if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

end

section
variable {K : Type*} [CommRing K]

noncomputable def doubleExpansion {σ₁ σ₂ : Type*} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

noncomputable def additiveLaw (N : ℕ) : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K :=
  fun i => X (Sum.inl i) + X (Sum.inr i)

theorem hasSubst_additiveLaw (N : ℕ) : HasSubst (additiveLaw (K := K) N) :=
  hasSubst_of_constantCoeff_zero (fun i => by simp [additiveLaw])

theorem substAlgHom_additiveLaw_C {N : ℕ} (r : K) : substAlgHom (hasSubst_additiveLaw (K := K) N) (C r) = C r := by
  rw [substAlgHom_apply, subst_C]

theorem constantCoeff_subst_additiveLaw {N : ℕ} (g : MvPowerSeries (Fin N) K) :
    constantCoeff (subst (additiveLaw N) g) = constantCoeff g := by
  have hg : g = C (constantCoeff g) + (g - C (constantCoeff g)) := by ring
  have hz : constantCoeff (g - C (constantCoeff g)) = 0 := by simp
  conv_lhs => rw [hg]
  rw [subst_add (hasSubst_additiveLaw N), subst_C, map_add,
    constantCoeff_subst_eq_zero (hasSubst_additiveLaw N) (fun i => by simp [additiveLaw]) hz]
  simp

noncomputable def doubleExpansionHom {N : ℕ} (τ : K →+* MvPowerSeries (Fin N) K) : K →+* MvPowerSeries (Fin N ⊕ Fin N) K :=
  (flattenHom (Fin N) (Fin N) K).comp ((MvPowerSeries.map τ).comp τ)

noncomputable def additiveLawHom {N : ℕ} (τ : K →+* MvPowerSeries (Fin N) K) : K →+* MvPowerSeries (Fin N ⊕ Fin N) K :=
  (substAlgHom (hasSubst_additiveLaw (K := K) N)).toRingHom.comp τ

theorem doubleExpansionHom_apply {N : ℕ} (τ : K →+* MvPowerSeries (Fin N) K) (f : K) :
    doubleExpansionHom τ f = flattenHom (Fin N) (Fin N) K (MvPowerSeries.map τ (τ f)) := rfl

theorem additiveLawHom_apply {N : ℕ} (τ : K →+* MvPowerSeries (Fin N) K) (f : K) :
    additiveLawHom τ f = substAlgHom (hasSubst_additiveLaw (K := K) N) (τ f) := rfl

theorem doubleExpansion_eq_doubleExpansionHom {N : ℕ} (τ : K →+* MvPowerSeries (Fin N) K) (f : K) : doubleExpansion τ τ f = doubleExpansionHom τ f := by
  ext d
  rw [doubleExpansionHom_apply, flattenHom_apply, coeff_flatten, coeff_map]
  rfl

theorem doubleExpansion_eq_subst_add_of_pBasis (p : ℕ) [Fact p.Prime] [CharP K p] {D N : ℕ} (t : Fin D → K)
    (ht : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p)
    (lam : K) (τ : K →+* MvPowerSeries (Fin N) K)
    (h0 : ∀ f, constantCoeff (τ f) = f)
    (hmv : ∀ (i : Fin D) (h : (i : ℕ) < N), τ (t i) = C (t i) + C lam * X (⟨i, h⟩ : Fin N))
    (hfix : ∀ i : Fin D, N ≤ (i : ℕ) → τ (t i) = C (t i))
    (hlam : τ lam = C lam) (f : K) :
    doubleExpansion τ τ f = subst (fun i : Fin N => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin N ⊕ Fin N) K))
      (τ f) := by
  have hAB : doubleExpansionHom τ = additiveLawHom τ := by
    refine ringHom_ext_of_pBasis p t ht _ _ ?_ ?_
    · intro g
      rw [doubleExpansionHom_apply, additiveLawHom_apply, flattenHom_apply, constantCoeff_flatten, constantCoeff_map, h0, h0,
        substAlgHom_apply, constantCoeff_subst_additiveLaw, h0]
    · intro i
      rw [doubleExpansionHom_apply, additiveLawHom_apply]
      by_cases h : (i : ℕ) < N
      · simp only [hmv i h, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, hlam, flattenHom_apply,
          flatten_C_C, flatten_C_X, flatten_X, substAlgHom_additiveLaw_C, substAlgHom_X, additiveLaw]
        ring
      · simp only [hfix i (not_lt.1 h), MvPowerSeries.map_C, flattenHom_apply, flatten_C_C, substAlgHom_additiveLaw_C]
  rw [doubleExpansion_eq_doubleExpansionHom, RingHom.congr_fun hAB f, additiveLawHom_apply, substAlgHom_apply]
  rfl

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.AdditiveFormalGroupLaw
