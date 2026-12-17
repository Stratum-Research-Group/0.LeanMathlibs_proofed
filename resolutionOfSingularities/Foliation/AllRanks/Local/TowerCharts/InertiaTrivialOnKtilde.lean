import Foliation.AllRanks.Local.TowerCharts.RationalChartLocalStructure

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts TowerCharts IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {C : RationalChart D}

theorem aut_laurentMonomial_eq_of_monomialParam_fixed (τ : E ≃ₐ[D.K] E) (hx : ∀ i, τ (C.xPrimeE i) = C.xPrimeE i) (b : Fin C.r → ℤ) :
    τ (C.laurentMonomial b) = C.laurentMonomial b := by
  unfold RationalChart.laurentMonomial
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀]; exact congrArg (· ^ b j) (hx j)

theorem aut_n_eq_of_monomialParam_sigma_fixed (hA : C.MonomialCondition) (τ : E ≃ₐ[D.K] E) (hx : ∀ i, τ (C.xPrimeE i) = C.xPrimeE i)
    (hs : ∀ i, τ (C.sigmaE i) = C.sigmaE i) (i : Fin D.numBoundary) : τ (D.n i) = D.n i := by
  rw [hA.2.2.2.2.2.2.2.2.2 i, map_mul, aut_laurentMonomial_eq_of_monomialParam_fixed τ hx]
  exact congrArg (· * _) (hs i)

theorem aut_eq_of_isHomog_of_monomialParam_sigma_fixed (hA : C.MonomialCondition) (τ : E ≃ₐ[D.K] E) (hx : ∀ i, τ (C.xPrimeE i) = C.xPrimeE i)
    (hs : ∀ i, τ (C.sigmaE i) = C.sigmaE i) {y : E} (hy : D.IsHomogeneous y) : τ y = y := by
  obtain ⟨k₀, hk₀, al, rfl⟩ := hy
  rw [map_mul, map_prod]
  congr 1
  · exact τ.commutes ⟨k₀, hk₀⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, aut_n_eq_of_monomialParam_sigma_fixed hA τ hx hs]

theorem laurentMonomial_div_laurentMonomial (hA : C.MonomialCondition) (b c : Fin C.r → ℤ) : C.laurentMonomial b / C.laurentMonomial c = C.laurentMonomial (b - c) := by
  unfold RationalChart.laurentMonomial
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => by
    rw [Pi.sub_apply, zpow_sub₀ (show ((C.monomialParam j : C.R) : E) ≠ 0 from xPrimeE_ne_zero hA j)]

theorem monomial_zero_eq_one : C.monomial 0 = 1 := by
  simp [RationalChart.monomial]

theorem mem_R_monomial (b : Fin C.r → ℕ) : C.monomial b ∈ C.R :=
  C.R.prod_mem fun j _ => C.R.pow_mem (C.monomialParam j).2 _

theorem monomial_eq_xPrimeE_mul_monomial_update (b : Fin C.r → ℕ) (i0 : Fin C.r) (hi : b i0 ≠ 0) :
    C.monomial b = C.xPrimeE i0 * C.monomial (Function.update b i0 (b i0 - 1)) := by
  classical
  unfold RationalChart.monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  rw [Function.update_self]
  have hrest : ∏ x ∈ Finset.univ.erase i0, ((C.monomialParam x : C.R) : E) ^ Function.update b i0 (b i0 - 1) x =
      ∏ x ∈ Finset.univ.erase i0, ((C.monomialParam x : C.R) : E) ^ b x :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, ← mul_assoc]
  congr 1
  show _ = ((C.monomialParam i0 : C.R) : E) * ((C.monomialParam i0 : C.R) : E) ^ (b i0 - 1)
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)]

theorem aut_uE_sub_mem_monomialParam_mul_S [CharZero k] (hR : C.IsOfRationalType) (τ : E ≃ₐ[D.K] E)
    (hτS : ∀ z ∈ C.S, τ z ∈ C.S) (hτI : ∀ z ∈ C.S, τ z - z ∈ C.maximalIdealSet) (hx : ∀ i, τ (C.xPrimeE i) = C.xPrimeE i)
    (hs : ∀ i, τ (C.sigmaE i) = C.sigmaE i) (p : Fin C.c) :
    τ (C.uE p) - C.uE p = 0 ∨ ∃ i0 : Fin C.r, ∃ s ∈ C.S, τ (C.uE p) - C.uE p = s * C.xPrimeE i0 := by
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR
  have hBp := hB p
  obtain ⟨hu, hy, hrest⟩ := hBp
  have hu' : C.uE p * C.laurentMonomial (C.radiusExponent p) = C.y p - C.center p := hu
  have hxne := laurentMonomial_ne_zero hA (C.radiusExponent p)
  have h1 : τ (C.uE p) * C.laurentMonomial (C.radiusExponent p) = C.y p - τ (C.center p) := by
    have := congrArg τ hu'
    rw [map_mul, map_sub, aut_laurentMonomial_eq_of_monomialParam_fixed τ hx, aut_eq_of_isHomog_of_monomialParam_sigma_fixed hA τ hx hs hy] at this
    exact this
  have hcc : (τ (C.uE p) - C.uE p) * C.laurentMonomial (C.radiusExponent p) = C.center p - τ (C.center p) := by
    rw [sub_mul, h1, hu']; ring
  have huS : C.uE p ∈ C.S := vars_mem_S hA hB (.inr (.inr p))
  have hccS : τ (C.uE p) - C.uE p ∈ C.S := C.S.sub_mem (hτS _ huS) huS
  have hccM := hτI _ huS
  by_cases hfix : τ (C.center p) = C.center p
  · left
    rw [hfix, sub_self] at hcc
    exact (mul_eq_zero.1 hcc).resolve_right hxne
  · right
    have ha0 : C.center p ≠ 0 := fun h => hfix (by rw [h, map_zero])
    rcases hrest with h0 | ⟨-, -, -, -, hroot, -, -, hdiff⟩
    · exact absurd h0 ha0
    obtain ⟨Q, hQ0, hQe⟩ := exists_polynomial_K_map_eq_P hB p ha0
    have hQne : Q.map (algebraMap D.K E) ≠ 0 := Polynomial.map_ne_zero hQ0
    have hra : (Q.map (algebraMap D.K E)).IsRoot (C.center p) := by
      rw [hQe, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hroot
    have hrta : (Q.map (algebraMap D.K E)).IsRoot (τ (C.center p)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      have := Polynomial.aeval_algHom_apply (τ : E →ₐ[D.K] E) (C.center p) Q
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hra
      simp only [AlgEquiv.coe_toAlgHom] at this
      rw [this, hra, map_zero]
    have hmem_a : C.center p ∈ ((C.centerPoly p).map (algebraMap _ E)).roots := by
      rw [← hQe]; exact (Polynomial.mem_roots hQne).2 hra
    have hmem_ta : τ (C.center p) ∈ ((C.centerPoly p).map (algebraMap _ E)).roots := by
      rw [← hQe]; exact (Polynomial.mem_roots hQne).2 hrta
    obtain ⟨⟨w, hw, b, hwb⟩, -⟩ := hdiff _ hmem_a _ hmem_ta (Ne.symm hfix)
    have hcc2 : (τ (C.uE p) - C.uE p) ^ 1 = (w : E) * C.laurentMonomial (b - C.radiusExponent p) := by
      rw [pow_one, ← laurentMonomial_div_laurentMonomial hA, ← mul_div_assoc, ← hwb, ← hcc, mul_div_cancel_right₀ _ hxne]
    obtain ⟨b', -, w', hw', hcc3⟩ := isUnitMulMonomial_of_pow_eq_unit_mul_monomial hCh.isHenselizationAtOrigin hA hccS.1 one_pos hw _ hcc2
    by_cases hb0 : ∀ i, b' i = 0
    · exfalso
      have hb0' : b' = 0 := funext hb0
      rw [hb0', monomial_zero_eq_one, mul_one] at hcc3
      obtain ⟨hmR, hnu⟩ := hccM
      apply hnu
      have e : (⟨τ (C.uE p) - C.uE p, hmR⟩ : C.R) = w' := Subtype.ext hcc3
      rw [e]; exact hw'
    · push Not at hb0
      obtain ⟨i0, hi0⟩ := hb0
      have hsplit := monomial_eq_xPrimeE_mul_monomial_update b' i0 hi0
      refine ⟨i0, (w' : E) * C.monomial (Function.update b' i0 (b' i0 - 1)), ⟨C.R.mul_mem w'.2 (mem_R_monomial _), ?_⟩, ?_⟩
      · have e : (w' : E) * C.monomial (Function.update b' i0 (b' i0 - 1)) = (τ (C.uE p) - C.uE p) / C.xPrimeE i0 := by
          rw [hcc3, hsplit, eq_div_iff (xPrimeE_ne_zero hA i0)]; ring
        show _ ∈ C.chartGaloisExtension
        rw [e]; exact C.chartGaloisExtension.div_mem hccS.2 (xPrimeE_mem_Ktil i0)
      · rw [hcc3, hsplit]; ring

end Chart

section Main

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

noncomputable def boundaryIndices : Finset (Fin (C.r + (D.numBoundary + C.c))) := by
  classical
  exact Finset.univ.filter (fun j => ¬ ∃ p, coordIndexEquiv C j = Sum.inr (Sum.inr p))

theorem mem_boundaryIndices_iff (j : Fin (C.r + (D.numBoundary + C.c))) : j ∈ boundaryIndices C ↔ ¬ ∃ p, coordIndexEquiv C j = Sum.inr (Sum.inr p) := by
  classical
  unfold boundaryIndices
  simp

theorem inertiaFixingBoundaryTrivial_of_localEtaleStructure [CharZero k] {n ρ : ℕ} (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) (hC : RationalChartSetting n ρ D C) : InertiaFixingBoundaryTrivial D C := by
  classical
  intro τ hτS hτI hx hs z hz
  have hG := isHenselizationChartData_of_rationalChartSetting C hC
  obtain ⟨hV, -, hR⟩ := hC
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  obtain ⟨-, -, -, -, h5, -, h7, -, -⟩ := hL2 k E D.K _ _ C.transcendenceBasis C.κ (coordinateOfIndex C) C.maximalIdealSet C.R _ hG
  have hSint : GradedData.chartRingInterField C.R (C.chartGaloisExtension.restrictScalars k) = C.S := rfl
  rw [hSint] at h5 h7
  have := isLocalRing_S hCh.isHenselizationAtOrigin

  have hmap : ∀ (f : E ≃ₐ[D.K] E), ∀ x ∈ C.chartGaloisExtension, f x ∈ C.chartGaloisExtension := by
    intro f x hx'
    refine mem_Ktil_of_aeval_minpoly_eq_zero C hV hA hB hS4 x hx' (f x) ?_
    have := Polynomial.aeval_algHom_apply (f : E →ₐ[D.K] E) x (minpoly D.K x)
    simp only [AlgEquiv.coe_toAlgHom] at this
    rw [this, minpoly.aeval, map_zero]

  let σ : (C.chartGaloisExtension.restrictScalars k) ≃ₐ[k] (C.chartGaloisExtension.restrictScalars k) :=
    { toFun := fun x => ⟨τ x, hmap τ x x.2⟩
      invFun := fun x => ⟨τ.symm x, hmap τ.symm x x.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply (x : E))
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply (x : E))
      map_mul' := fun x y => Subtype.ext (map_mul τ (x : E) (y : E))
      map_add' := fun x y => Subtype.ext (map_add τ (x : E) (y : E))
      commutes' := fun c => Subtype.ext (by
        show τ (algebraMap k E c) = algebraMap k E c
        rw [IsScalarTower.algebraMap_apply k D.K E]
        exact τ.commutes _) }
  let τ' : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension :=
    { toFun := fun x => ⟨τ x, hmap τ x x.2⟩
      invFun := fun x => ⟨τ.symm x, hmap τ.symm x x.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply (x : E))
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply (x : E))
      map_mul' := fun x y => Subtype.ext (map_mul τ (x : E) (y : E))
      map_add' := fun x y => Subtype.ext (map_add τ (x : E) (y : E))
      commutes' := fun c => Subtype.ext (τ.commutes c) }
  have hσpow : ∀ (m : ℕ) (x : C.chartGaloisExtension.restrictScalars k), (((σ ^ m) x : C.chartGaloisExtension.restrictScalars k) : E) = (τ ^ m) x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl
  have hτpow : ∀ (m : ℕ) (x : C.chartGaloisExtension), (((τ' ^ m) x : C.chartGaloisExtension) : E) = (τ ^ m) x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl
  have := ktil_finiteDimensional hV hA hB
  have hfo : IsOfFinOrder τ' := isOfFinOrder_of_finite τ'
  have hfin : ∃ m : ℕ, 0 < m ∧ σ ^ m = 1 := by
    refine ⟨orderOf τ', hfo.orderOf_pos, ?_⟩
    ext x
    rw [hσpow, ← hτpow (orderOf τ') ⟨x, x.2⟩, pow_orderOf_eq_one]
    rfl

  have hinert : ∀ x : C.chartGaloisExtension.restrictScalars k, (x : E) ∈ C.S →
      ((σ x : C.chartGaloisExtension.restrictScalars k) : E) ∈ C.S ∧
        Statement.CompleteModels.IsNonunitIn ((C.S : Subalgebra k E) : Set E) (((σ x : C.chartGaloisExtension.restrictScalars k) : E) - x) := by
    intro x hxS
    refine ⟨hτS _ hxS, ?_⟩
    have hdS : τ x - x ∈ C.S := C.S.sub_mem (hτS _ hxS) hxS
    obtain ⟨hdR, hdnu⟩ := hτI _ hxS
    refine (GradedData.isNonunitIn_iff_mem_maximalIdeal C.S ⟨τ x - x, hdS⟩).2 ?_
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => hdnu ((isUnit_S_iff_isUnit_R hdS).1 h)

  have hfix : ∀ j ∈ boundaryIndices C, ∀ hzK : coordinateOfIndex C j ∈ C.chartGaloisExtension.restrictScalars k,
      ((σ ⟨coordinateOfIndex C j, hzK⟩ : C.chartGaloisExtension.restrictScalars k) : E) = coordinateOfIndex C j := by
    intro j hj _
    rw [mem_boundaryIndices_iff] at hj
    show τ (coordinateOfIndex C j) = coordinateOfIndex C j
    unfold coordinateOfIndex
    rcases h : coordIndexEquiv C j with i | i | p
    · exact hx i
    · exact hs i
    · exact absurd ⟨p, h⟩ hj

  have hmove : ∀ j ∉ boundaryIndices C, ∀ hzK : coordinateOfIndex C j ∈ C.chartGaloisExtension.restrictScalars k, ∃ c : Fin (C.r + (D.numBoundary + C.c)) → E,
      (∀ i, c i ∈ C.S) ∧ ((σ ⟨coordinateOfIndex C j, hzK⟩ : C.chartGaloisExtension.restrictScalars k) : E) - coordinateOfIndex C j =
        ∑ i, if i ∈ boundaryIndices C then c i * coordinateOfIndex C i else 0 := by
    intro j hj _
    rw [mem_boundaryIndices_iff, not_not] at hj
    obtain ⟨p, hp⟩ := hj
    show ∃ c : Fin (C.r + (D.numBoundary + C.c)) → E, (∀ i, c i ∈ C.S) ∧ τ (coordinateOfIndex C j) - coordinateOfIndex C j = _
    have hzj : coordinateOfIndex C j = C.uE p := by unfold coordinateOfIndex; rw [hp]; rfl
    rw [hzj]
    rcases aut_uE_sub_mem_monomialParam_mul_S hR τ hτS hτI hx hs p with h0 | ⟨i0, s, hsS, hcs⟩
    · refine ⟨0, fun _ => C.S.zero_mem, ?_⟩
      rw [h0]; simp
    · let j0 := (coordIndexEquiv C).symm (Sum.inl i0)
      have hj0 : j0 ∈ boundaryIndices C := by
        rw [mem_boundaryIndices_iff]; rintro ⟨q, hq⟩; simp [j0] at hq
      refine ⟨fun i => if i = j0 then s else 0, fun i => ?_, ?_⟩
      · by_cases h : i = j0
        · simp only [h, if_true]; exact hsS
        · simp only [h, if_false]; exact C.S.zero_mem
      · rw [Finset.sum_eq_single j0]
        · simp only [hj0, if_true]
          have : coordinateOfIndex C j0 = C.xPrimeE i0 := by simp [coordinateOfIndex, j0]; rfl
          rw [this, hcs]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j0) h
  have key := GradedData.finiteOrderAutomorphismParameters k E C.S (C.chartGaloisExtension.restrictScalars k) _ (coordinateOfIndex C) (boundaryIndices C) h5
    (fun x hx' => hx'.2) (exists_div_S_of_mem_Ktil hV hR) (fun j => vars_mem_S hA hB _) h7 σ hfin hinert hfix hmove
  have := congrArg (fun f => ((f ⟨z, hz⟩ : C.chartGaloisExtension.restrictScalars k) : E)) key
  exact this

end Main

theorem inertiaFixingBoundaryTrivialHolds_of_localEtaleStructure (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) : InertiaFixingBoundaryTrivialHolds.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ C hC => inertiaFixingBoundaryTrivial_of_localEtaleStructure C hL2 hC

theorem inertiaFixingBoundaryTrivialHoldsDense_of_localEtaleStructure (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) : InertiaFixingBoundaryTrivialHoldsDense.{u} := inertiaFixingBoundaryTrivialHoldsDense_of_holds (inertiaFixingBoundaryTrivialHolds_of_localEtaleStructure hL2)

end Foliation.AllRanks.Local.TowerCharts
