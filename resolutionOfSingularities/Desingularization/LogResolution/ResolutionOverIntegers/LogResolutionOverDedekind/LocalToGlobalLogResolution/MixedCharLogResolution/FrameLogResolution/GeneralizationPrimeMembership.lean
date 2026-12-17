import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GeneralizationPrimeSnc
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

namespace DiscreteValuationPointsOffClosed

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}}
  [IsIntegral S] [IsIntegral S']

theorem stalkToField_mem_point (M : FunctionFieldModel S k K) (x : S) (a : S.presheaf.stalk x) : stalkToField M x a ∈ M.point x :=
  (mem_point M).mpr ⟨a, rfl⟩

theorem mem_generalizationPrime_iff (hB : ChartAxioms k) (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) (a : S.presheaf.stalk x) :
    a ∈ generalizationPrime h ↔ ¬ IsUnitIn (M.point y) (stalkToField M x a) := by
  have e : (stalkToFunctionField x).hom a = (stalkToFunctionField y).hom ((S.presheaf.stalkSpecializes h).hom a) := by
    rw [← CommRingCat.comp_apply, stalkToFunctionField, stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]
  have e' : stalkToField M x a = stalkToField M y ((S.presheaf.stalkSpecializes h).hom a) := congrArg M.φ e
  rw [e', isUnitIn_point_stalkToField_iff M hB, generalizationPrime, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem generalizationPrime_isPrime {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : (generalizationPrime h).IsPrime :=
  Ideal.comap_isPrime _ _

theorem spanIn_subset_nonUnitsIn (hB : ChartAxioms k) (M : FunctionFieldModel S k K) (x : S) {T : Set K} (hT : T ⊆ nonUnitsIn (M.point x)) :
    spanIn (M.point x) T ⊆ nonUnitsIn (M.point x) := by
  rw [← hB.nonU_add (hB.loc_iff.2 (StrictNormalCrossings.isLocalRing_point M x))]
  exact Submodule.span_mono hT

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem exists_specializes_isDVRSubalgebra_of_prime [IsNoetherianRing k] (hB : ChartAxioms k) (M : FunctionFieldModel S k K) (hvar : IsNormalVariety M.pointSpace) (x : S)
    (R : Subalgebra k K) (hR : M.point x = R) (z : R) (hz : Prime z) :
    ∃ y, y ⤳ x ∧ (∀ t : R, ¬ IsUnitIn (M.point y) t ↔ z ∣ t) ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y) := by
  set Q : Ideal R := Ideal.span {z} with hQdef
  have hQ : Q.IsPrime := (Ideal.span_singleton_prime hz.ne_zero).2 hz
  set RQ := localizationAt R Q with hRQdef
  have hunit : ∀ t : R, IsUnitIn RQ (t : K) ↔ t ∉ Q := fun t => ToricChart.UnitMonomial.isUnitIn_localizationAt_iff hQ t
  have hRQloc : IsLocalRing RQ := ToricChart.UnitMonomial.isLocalRing_localizationAt hQ
  have hRle : R ≤ RQ := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨⟨s, -, -, -, hWs⟩, -⟩ := hvar
  have hRW : R ∈ M.pointSpace := ⟨x, hR⟩
  rw [hWs] at hRW
  simp only [Set.mem_iUnion] at hRW
  obtain ⟨A, hAs, hRA⟩ := hRW
  have hRQW : RQ ∈ M.pointSpace := by
    rw [hWs]; simp only [Set.mem_iUnion]; exact ⟨A, hAs, hB.trans hRA ⟨Q, hQ, rfl⟩⟩
  obtain ⟨y, hy⟩ := hRQW
  have hsp : y ⤳ x := specializes_of_point_le M x y (by rw [hy, hR]; exact hRle)
  obtain ⟨U, hyU⟩ := LogRegularFrames.exists_affineOpens_mem y
  have hzQ : z ∈ Q := Ideal.subset_span rfl
  refine ⟨y, hsp, fun t => by rw [hy, hunit, not_not, Ideal.mem_span_singleton], ?_⟩
  rw [hy]
  have hz0 : (z : K) ≠ 0 := fun h => hz.ne_zero (Subtype.ext h)
  have hznu : ¬ IsUnitIn RQ (z : K) := fun hu => (hunit _).1 hu hzQ
  haveI : IsNoetherianRing RQ := by rw [← hy]; exact Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.LocallyNoetherianModel.isNoetherianRing_point M y
  haveI := hRQloc
  have hzm : (⟨z, hRle z.2⟩ : RQ) ∈ maximalIdeal RQ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hznu ((hB.isU_iff _).2 hu)
  have hmax : (maximalIdeal RQ).IsPrincipal := by
    refine ⟨⟨⟨z, hRle z.2⟩, ?_⟩⟩
    apply le_antisymm
    · intro t ht
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ht
      obtain ⟨a', b, hb, e⟩ := (ToricChart.LaurentLocalization.mem_localizationAt_iff hQ).1 t.2
      have ha' : a' ∈ Q := by
        by_contra ha'
        have := ToricChart.UnitMonomial.isUnitIn_div hQ ha' hb
        rw [← e] at this
        exact ht ((hB.isU_iff t).1 this)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha'
      have hcb : (c : K) / b ∈ RQ := (ToricChart.LaurentLocalization.mem_localizationAt_iff hQ).2 ⟨c, b, hb, rfl⟩
      refine Ideal.mem_span_singleton'.2 ⟨⟨(c : K) / b, hcb⟩, Subtype.ext ?_⟩
      show (c : K) / b * z = t
      rw [e, ← hc]
      push_cast
      ring
    · exact (Ideal.span_singleton_le_iff_mem _).2 hzm
  have hval : ValuationRing RQ := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain RQ).out 5 2).1 hmax
  haveI : IsFractionRing RQ K := by rw [← hy]; exact isFractionRing_point M U.2 hyU
  refine ⟨fun t => ?_, inferInstance, ⟨(z : K)⁻¹, fun h => hznu ⟨hRle z.2, hz0, h⟩⟩⟩
  rcases ValuationRing.isInteger_or_isInteger RQ t with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [← hr]; exact r.2
  · right; rw [← hr]; exact r.2

theorem exists_generalizationPrime_eq_span_of_prime [IsNoetherianRing k] (hB : ChartAxioms k) (M : FunctionFieldModel S k K) (hvar : IsNormalVariety M.pointSpace) (x : S)
    (r : S.presheaf.stalk x) (hr : Prime r) :
    ∃ (y : S) (h : y ⤳ x), generalizationPrime h = Ideal.span {r} ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y) := by
  have hp : Prime (stalkEquivPoint M x r) := (MulEquiv.prime_iff (stalkEquivPoint M x).toMulEquiv).mpr hr
  obtain ⟨y, h, h1, h2⟩ := exists_specializes_isDVRSubalgebra_of_prime hB M hvar x _ rfl _ hp
  refine ⟨y, h, ?_, h2⟩
  ext a
  rw [mem_generalizationPrime_iff hB M, Ideal.mem_span_singleton]
  exact (h1 (stalkEquivPoint M x a)).trans (map_dvd_iff (stalkEquivPoint M x))

section
variable (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S) (Z : Closeds S)
  (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
  (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) → M'.point w ∈ M.pointSpace)
include hdom

theorem one_mem_pullback_of_base_not_mem (w : S') (h : ν.base w ∉ Z) : (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) :=
  Submodule.subset_span ⟨_, ⟨ν.base w, rfl⟩, hdom w, one_mem_closedSubsetIdeal_of_not_mem M Z _ h⟩

theorem eq_base_of_point_eq (w : S') (y : S) (hy : M.point y = M'.point w) : y = ν.base w :=
  dominatesUniquePoint_of_valuationRingDominatesUniquePoint k (valuationRingDominatesUniquePoint k) K S M (M'.point w) y (ν.base w) (pointIsLocal k K S' M' w)
    (by rw [hy]; exact ⟨le_rfl, subset_rfl⟩) (hdom w)

include hoff

theorem point_eq_of_base_not_mem (w : S') (h : ν.base w ∉ Z) : M'.point w = M.point (ν.base w) := by
  obtain ⟨y, hy⟩ := hoff w (one_mem_pullback_of_base_not_mem M M' ν Z hdom w h)
  rw [← eq_base_of_point_eq M M' ν hdom w y hy, hy]

theorem base_not_mem_of_one_mem_pullback (w : S') (h : (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w)) : ν.base w ∉ Z := by
  obtain ⟨y, hy⟩ := hoff w h
  rw [← eq_base_of_point_eq M M' ν hdom w y hy]
  rw [← hy, show pullback M.pointSpace (M.closedSubsetIdeal Z) (M.point y) = M.closedSubsetIdeal Z (M.point y) from pullback_idealOfSheaf_point M _ y] at h
  exact not_mem_of_one_mem_closedSubsetIdeal M Z y h

end

theorem exists_regularParameterSystem_of_isSncAt [IsNoetherianRing k] (M : FunctionFieldModel S k K) (π : IdealSheaf k K) (w : S) (hS : IsSncAt π (M.point w)) :
    IsRegularLocalRing (S.presheaf.stalk w) ∧ ∃ (n : ℕ) (r : Fin n → S.presheaf.stalk w),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (S.presheaf.stalk w) n r ∧ (∀ j, Prime (r j)) ∧
      ∃ (J : Finset (Fin n)) (N : ℕ), stalkToField M w ((∏ j ∈ J, r j) ^ N) ∈ spanIn (M.point w) (π (M.point w)) := by
  obtain ⟨C, hS⟩ := hS
  haveI := StrictNormalCrossings.isLocalRing_point M w
  haveI := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.LocallyNoetherianModel.isNoetherianRing_point M w
  have hreg : IsRegularLocalRing (M.point w) :=
    MonomialDegreeIdeal.isRegularLocalRing (MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS)) (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS) (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim
  haveI hreg' : IsRegularLocalRing (S.presheaf.stalk w) := IsRegularLocalRing.of_ringEquiv (stalkEquivPoint M w).symm
  set se := stalkEquivPoint M w with hse
  set z := MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) with hz
  let r : Fin (C.r + C.c) → S.presheaf.stalk w := fun i => se.symm (z (finSumFinEquiv.symm i))
  have hspan : Ideal.span (Set.range r) = maximalIdeal (S.presheaf.stalk w) := by
    have hrange : Set.range r = Set.range (fun j => se.symm (z j)) :=
      finSumFinEquiv.symm.surjective.range_comp (fun j => se.symm (z j))
    rw [hrange]
    have h1 : Ideal.map se.symm (Ideal.span (Set.range z)) = Ideal.span (Set.range fun j => se.symm (z j)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, MonomialDegreeIdeal.span_maximalIdealGenerators C hS]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  have hdim : ringKrullDim (S.presheaf.stalk w) = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv se, C.dim]
  refine ⟨hreg', C.r + C.c, r, ⟨hspan, hdim.symm⟩,
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters r (isPartOfRegularSystemOfParameters_of_span_eq r hspan hdim)).1, ?_⟩
  have hmem : ∏ i, C.boundaryEquation i ∈ radicalIn (M.point w) (π (M.point w)) := by
    rw [StrictNormalCrossings.radicalIn_eq_spanIn_prod_boundaryEquation C hS]; exact mem_spanIn_of_mem rfl
  obtain ⟨-, N, hN⟩ := hmem
  refine ⟨Finset.univ.map (Fin.castAddEmb C.c), N, ?_⟩
  have e : stalkToField M w (∏ j ∈ Finset.univ.map (Fin.castAddEmb C.c), r j) = ∏ i, C.boundaryEquation i := by
    rw [Finset.prod_map, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [r, Fin.castAddEmb_apply, finSumFinEquiv_symm_apply_castAdd]
    exact StrictNormalCrossings.stalkToField_stalkEquivPoint_symm M w _
  rw [map_pow, e]
  exact hN

end DiscreteValuationPointsOffClosed

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
