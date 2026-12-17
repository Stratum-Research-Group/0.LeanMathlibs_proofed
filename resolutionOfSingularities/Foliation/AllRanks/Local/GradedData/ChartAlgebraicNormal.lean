import Foliation.AllRanks.Local.GradedData.ChartEssentiallyEtale
import Foliation.AllRanks.Local.GradedData.HenselizationIndEtale

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal GradedData Foliation.AllRanks.Local.GradedData Algebra

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Alg

theorem isAlgebraic_iff_mem_algebraicClosure (P : Subalgebra k E) {K : Type u} [Field K] [Algebra P K] [IsFractionRing P K]
    [Algebra K E] [IsScalarTower P K E] (x : E) : IsAlgebraic P x ↔ x ∈ algebraicClosure K E := by
  rw [IsFractionRing.isAlgebraic_iff P K E, mem_algebraicClosure_iff]

theorem mem_algebraicClosure_of_isAlgebraic {K : Type u} [Field K] [Algebra K E] {C : Subalgebra k E}
    (hC : ∀ c ∈ C, c ∈ algebraicClosure K E) {x : E} (hx : IsAlgebraic C x) : x ∈ algebraicClosure K E := by
  let f : C →+* algebraicClosure K E :=
    { toFun := fun c => ⟨c, hC c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra C (algebraicClosure K E) := f.toAlgebra
  haveI : IsScalarTower C (algebraicClosure K E) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinjf : Function.Injective (algebraMap C (algebraicClosure K E)) := fun a b hab =>
    Subtype.ext (congrArg (fun w : algebraicClosure K E => (w : E)) hab)
  have hx' : IsAlgebraic (algebraicClosure K E) x :=
    IsAlgebraic.extendScalars (R := C) (S := algebraicClosure K E) hinjf hx
  have hint : IsIntegral (algebraicClosure K E) x := hx'.isIntegral
  haveI : Algebra.IsIntegral K (algebraicClosure K E) :=
    ⟨fun y => isAlgebraic_iff_isIntegral.1 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  exact (mem_algebraicClosure_iff' (F := K)).2 (isIntegral_trans (R := K) (A := algebraicClosure K E) x hint)

end Alg

section Chart

variable [CharZero k] {K : IntermediateField k E} {d N : ℕ} {t : Fin d → E} {κ' : IntermediateField k E}
  {z : Fin N → E} {Pm : Set E} {R : Subalgebra k E} {Kt : IntermediateField k E}
  [IsLocalRing R] (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

theorem localizationAdjoin_local_normal_noetherian (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    IsLocalRing (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) ∧ IsIntegrallyClosed (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) ∧
      IsNoetherianRing (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := by
  have hQR := Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h
  have hzi : AlgebraicIndependent κ' z := h.2.2.2.2.1
  haveI : IsIntegrallyClosed (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) := Foliation.AllRanks.Local.GradedData.isIntegrallyClosed_restrictScalars_adjoin hzi
  haveI : IsNoetherianRing (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) := Foliation.AllRanks.Local.GradedData.isNoetherianRing_restrictScalars_adjoin hzi
  exact ⟨isLocalRing_localizationAt hPm hQR, isIntegrallyClosed_localizationAt hPm hQR, isNoetherianRing_localizationAt hPm hQR⟩

theorem ploc_local_normal_noetherian_regular (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    IsLocalRing (polynomialLocalization (k := k) t z Pm) ∧ IsIntegrallyClosed (polynomialLocalization (k := k) t z Pm) ∧
      IsNoetherianRing (polynomialLocalization (k := k) t z Pm) ∧ IsRegularLocalRing (polynomialLocalization (k := k) t z Pm) := by
  have hQ0R := Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h
  have hz0 := Foliation.AllRanks.Local.GradedData.algebraicIndependent_rationalChartBaseField h.2.1 (h.2.2.2.2.1 : AlgebraicIndependent κ' z)
  haveI : IsIntegrallyClosed ((Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z)).restrictScalars k) :=
    Foliation.AllRanks.Local.GradedData.isIntegrallyClosed_restrictScalars_adjoin hz0
  haveI : IsNoetherianRing ((Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z)).restrictScalars k) :=
    Foliation.AllRanks.Local.GradedData.isNoetherianRing_restrictScalars_adjoin hz0
  haveI : IsRegularRing ((Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z)).restrictScalars k) :=
    Foliation.AllRanks.Local.GradedData.isRegularRing_restrictScalars_adjoin hz0
  exact ⟨isLocalRing_localizationAt hPm hQ0R, isIntegrallyClosed_localizationAt hPm hQ0R, isNoetherianRing_localizationAt hPm hQ0R,
    isRegularLocalRing_localizationAt hPm hQ0R⟩

theorem localization_chartRing_localIndEtale_algebraic (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    @LocalIndEtale (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) R _ _ (Subalgebra.inclusion (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h)).toRingHom.toAlgebra ∧
      ∀ x : R, @IsAlgebraic (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) R _ _ (Subalgebra.inclusion (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h)).toRingHom.toAlgebra x := by
  obtain ⟨i1, i2, -⟩ := localizationAdjoin_local_normal_noetherian hPm h
  exact henselization_localIndEtale (le_localizationAt hPm (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z)) (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h) (mem_maximalIdeal_localizationAt_iff hPm (Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h))
    (fun c hc => exists_div_of_mem_localizationAt hPm (Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h) hc) h.2.2.2.2.2.2.1

omit [CharZero k] in

theorem subalgebra_algebraMap_isLocalHom {T T' : Subalgebra k E} (hTT : T ≤ T') (hTR : T ≤ R) (hinv : ∀ x ∈ T, x ∉ Pm → x⁻¹ ∈ T)
    (hT'R : T' ≤ R) (hinv' : ∀ x ∈ T', x ∉ Pm → x⁻¹ ∈ T') :
    @IsLocalHom T T' _ _ _ _ (@algebraMap T T' _ _ (Subalgebra.inclusion hTT).toRingHom.toAlgebra) :=
  ⟨fun x hx => (subalgebra_isUnit_iff_not_mem_Pm hPm hTR hinv x).2 ((subalgebra_isUnit_iff_not_mem_Pm hPm hT'R hinv' _).1 hx)⟩

omit [CharZero k] [IsLocalRing R] hPm in

theorem localIndEtale_of_essentiallyEtale_of_localIndEtale_inclusion {T1 T2 T3 : Subalgebra k E} (h12 : T1 ≤ T2) (h23 : T2 ≤ T3)
    (hess : @EssentiallyEtale T1 T2 _ _ (Subalgebra.inclusion h12).toRingHom.toAlgebra)
    (hl : @IsLocalHom T1 T2 _ _ _ _ (@algebraMap T1 T2 _ _ (Subalgebra.inclusion h12).toRingHom.toAlgebra))
    (hind : @LocalIndEtale T2 T3 _ _ (Subalgebra.inclusion h23).toRingHom.toAlgebra) :
    @LocalIndEtale T1 T3 _ _ (Subalgebra.inclusion (h12.trans h23)).toRingHom.toAlgebra := by
  letI i12 : Algebra T1 T2 := (Subalgebra.inclusion h12).toRingHom.toAlgebra
  letI i23 : Algebra T2 T3 := (Subalgebra.inclusion h23).toRingHom.toAlgebra
  letI i13 : Algebra T1 T3 := (Subalgebra.inclusion (h12.trans h23)).toRingHom.toAlgebra
  haveI : IsScalarTower T1 T2 T3 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact localIndEtale_comp hess hl hind

theorem ploc_chartRing_localIndEtale_and_normal (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    ∃ hPR : polynomialLocalization (k := k) t z Pm ≤ R,
      @LocalIndEtale (polynomialLocalization (k := k) t z Pm) R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra ∧
      IsIntegrallyClosed R := by
  have hQR := Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h
  have hQ0R := Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h
  have hPC := Foliation.AllRanks.Local.GradedData.rationalChart_polynomialLocalization_le_localizationAt hPm h
  have hCR := Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h
  have hPR := Foliation.AllRanks.Local.GradedData.rationalChart_polynomialLocalization_le_ring hPm h
  obtain ⟨iCl, iCn, iCnoe⟩ := localizationAdjoin_local_normal_noetherian hPm h
  obtain ⟨iPl, iPn, iPnoe, -⟩ := ploc_local_normal_noetherian_regular hPm h
  haveI : FiniteDimensional (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (IntermediateField.extendScalars h.2.1) :=
    kapF_finite h.2.1 h.2.2.1 h.2.2.2.1
  have hPloc : ∀ x ∈ polynomialLocalization (k := k) t z Pm, x ∉ Pm → x⁻¹ ∈ polynomialLocalization (k := k) t z Pm :=
    fun _ hx hxP => inv_mem_localizationAt hPm hQ0R hx hxP
  have hCinv : ∀ x ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm, x ∉ Pm → x⁻¹ ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm :=
    fun _ hx hxP => inv_mem_localizationAt hPm hQR hx hxP
  have hF0P : ∀ x ∈ Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t, x ∈ polynomialLocalization (k := k) t z Pm :=
    fun x hx => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.mem_restrictScalars_adjoin_of_mem _ _ hx)
  have hzP : ∀ j, z j ∈ polynomialLocalization (k := k) t z Pm := fun j => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.apply_mem_restrictScalars_adjoin_range _ z j)
  have hEss := essentiallyEtale_localization_adjoin hPm h.2.1 z hQR (polynomialLocalization (k := k) t z Pm) hPC hF0P hzP hPloc
  have hRind := (localization_chartRing_localIndEtale_algebraic hPm h).1
  have hlocPC := subalgebra_algebraMap_isLocalHom hPm hPC (localizationAt_le_of_le hPm hQ0R) hPloc (localizationAt_le_of_le hPm hQR) hCinv
  letI := (Subalgebra.inclusion (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h)).toRingHom.toAlgebra
  exact ⟨hPC.trans (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h), localIndEtale_of_essentiallyEtale_of_localIndEtale_inclusion hPC (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h) hEss hlocPC hRind,
    isIntegrallyClosed_of_localIndEtale R hRind⟩

theorem chartRing_mem_algebraicClosure_fractionField (h : IsRationalTypeChart K t κ' z Pm R Kt) {FK : Type u} [Field FK]
    [Algebra (polynomialLocalization (k := k) t z Pm) FK] [IsFractionRing (polynomialLocalization (k := k) t z Pm) FK]
    [Algebra FK E] [IsScalarTower (polynomialLocalization (k := k) t z Pm) FK E] :
    ∀ x ∈ R, x ∈ algebraicClosure FK E := by
  have hQR := Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h
  have hF0P : ∀ x ∈ Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t, x ∈ polynomialLocalization (k := k) t z Pm :=
    fun x hx => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.mem_restrictScalars_adjoin_of_mem _ _ hx)
  have hzP : ∀ j, z j ∈ polynomialLocalization (k := k) t z Pm := fun j => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.apply_mem_restrictScalars_adjoin_range _ z j)
  let f0 : Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t →+* polynomialLocalization (k := k) t z Pm :=
    { toFun := fun x => ⟨x, hF0P x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (polynomialLocalization (k := k) t z Pm) := f0.toAlgebra
  haveI : IsScalarTower (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (polynomialLocalization (k := k) t z Pm) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hQint : ∀ a ∈ Algebra.adjoin κ' (Set.range z), IsIntegral (polynomialLocalization (k := k) t z Pm) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact isIntegral_algebraMap (x := (⟨z j, hzP j⟩ : polynomialLocalization (k := k) t z Pm))
    | algebraMap r => exact (h.2.2.1 _ r.2).tower_top
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hQal : ∀ a ∈ Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z, a ∈ algebraicClosure FK E := fun a ha =>
    (isAlgebraic_iff_mem_algebraicClosure _ a).1 (hQint a ha).isAlgebraic
  have hCal : ∀ c ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm, c ∈ algebraicClosure FK E := by
    intro c hc
    obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_div_of_mem_localizationAt hPm hQR hc
    exact div_mem (hQal a ha) (hQal b hb)
  intro x hx
  refine mem_algebraicClosure_of_isAlgebraic hCal ?_
  letI := (Subalgebra.inclusion (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h)).toRingHom.toAlgebra
  let g : R →ₐ[localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm] E := { (R.val : R →+* E) with commutes' := fun _ => rfl }
  exact ((localization_chartRing_localIndEtale_algebraic hPm h).2 ⟨x, hx⟩).algHom g

theorem isAlgebraic_Ploc_of_mem_Kt (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    ∀ x ∈ Kt, IsAlgebraic (polynomialLocalization (k := k) t z Pm) x := by
  have hinjP : Function.Injective (algebraMap (polynomialLocalization (k := k) t z Pm) E) := Subtype.val_injective
  letI : Algebra (FractionRing (polynomialLocalization (k := k) t z Pm)) E := (IsFractionRing.lift hinjP).toAlgebra
  haveI : IsScalarTower (polynomialLocalization (k := k) t z Pm) (FractionRing (polynomialLocalization (k := k) t z Pm)) E :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinjP p).symm
  have hRal := chartRing_mem_algebraicClosure_fractionField hPm h (FK := FractionRing (polynomialLocalization (k := k) t z Pm))
  intro x hx
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx
  exact (isAlgebraic_iff_mem_algebraicClosure _ _).2 (div_mem (hRal a ha) (hRal b hb))

end Chart

end Foliation.AllRanks.Local.GradedData
