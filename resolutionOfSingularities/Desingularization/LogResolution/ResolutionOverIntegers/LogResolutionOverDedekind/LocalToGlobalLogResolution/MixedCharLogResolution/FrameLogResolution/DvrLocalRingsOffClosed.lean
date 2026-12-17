import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GeneralizationPrimeDvr
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

namespace DiscreteValuationPoints

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem dvrLocalRingsOffClosed_finite [IsNoetherianRing k] (M : FunctionFieldModel S k K) (Z : Closeds S) {m : ℕ} (D : Fin m → Closeds S)
    (hgen : genericPoint S ∉ Z) (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) (i : Fin m) : (dvrLocalRingsOffClosed M Z D i).Finite := by
  haveI : IsLocallyNoetherian S := by
    haveI := M.ft
    exact LocallyOfFiniteType.isLocallyNoetherian M.s
  haveI : CompactSpace S := by
    haveI := M.qc
    exact QuasiCompact.compactSpace_of_compactSpace M.s
  haveI : IsNoetherian S := {}
  obtain ⟨T, hTf, hTc, hTi, hBT⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible (D i).2
  let g : T → S := fun t => (hTi t.1 t.2).genericPoint
  have hgsp : ∀ (t : T) {x : S}, x ∈ t.1 → g t ⤳ x := fun t x hx =>
    (hTi t.1 t.2).isGenericPoint_genericPoint_closure.specializes (subset_closure hx)
  have hgt : ∀ t : T, g t ∈ t.1 := fun t => by
    have := (hTi t.1 t.2).isGenericPoint_genericPoint_closure.mem
    rwa [(hTc t.1 t.2).closure_eq] at this
  have hgB : ∀ t : T, g t ∈ D i := fun t => by
    show g t ∈ (D i).carrier
    rw [hBT]; exact ⟨t.1, t.2, hgt t⟩
  haveI : Finite T := hTf.to_subtype
  refine (Set.finite_range fun t => M.point (g t)).subset ?_
  rintro _ ⟨x, hxD, -, hdvr, rfl⟩
  have hx' : x ∈ (D i).carrier := hxD
  rw [hBT] at hx'
  obtain ⟨t, ht, hxt⟩ := hx'
  have := eq_of_isDVRSubalgebra_of_specializes M hdvr (hgsp ⟨t, ht⟩ hxt)
    (fun e => genericPoint_not_mem_of_isStrictNormalCrossingsFamilyAt (hD _ hgen) i (e ▸ hgB ⟨t, ht⟩))
  exact ⟨⟨t, ht⟩, congrArg M.point this⟩

theorem isSncWithDivisors_of_not_mem [FaithfulSMul k K] (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (M : FunctionFieldModel S k K) (Z : Closeds S) {m : ℕ}
    (D : Fin m → Closeds S) (hgen : genericPoint S ∉ Z) (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) (x : S) (hxZ : x ∉ Z) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (M.closedSubsetIdeal Z) (dvrLocalRingsOffClosed M Z D) (M.point x) := by
  classical
  obtain ⟨hreg, n, r, e, hr, hI⟩ := hD x hxZ
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isRegularParameterSystem hr
  have hP : ∀ i, x ∈ D i → (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (D i)) x).IsPrime := fun i hi => by
    rw [hI ⟨i, hi⟩]; exact (Ideal.span_singleton_prime (hp _).ne_zero).2 (hp _)
  have hpe : ∀ i y (h : y ⤳ x), y ∈ D i → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y) →
      generalizationPrime h = stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (D i)) x := fun i y h hy hd =>
    generalizationPrime_eq_stalkIdeal_of_isPrime hK M (D i) (genericPoint_not_mem_of_isStrictNormalCrossingsFamilyAt (hD _ hgen) i) h hy hd (hP i (h.mem_closed (D i).2 hy))
  refine ⟨?_, fun i => ?_⟩
  swap
  · rintro _ ⟨⟨y, hy, -, hd, rfl⟩, hle⟩ _ ⟨⟨y', hy', -, hd', rfl⟩, hle'⟩
    have h := specializes_of_point_le M x y hle
    have h' := specializes_of_point_le M x y' hle'
    rw [hK.2.2.2.2 S x y y' h h' ((hpe i y h hy hd).trans (hpe i y' h' hy' hd').symm)]
  set R := M.point x with hR
  set se := AffineCharts.stalkEquivPoint M x
  haveI : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv se
  let z : Fin n → R := fun i => se (r i)
  have hzspan : Ideal.span (Set.range z) = maximalIdeal R := by
    have h1 : Ideal.map (se : S.presheaf.stalk x →+* R) (Ideal.span (Set.range r)) = Ideal.span (Set.range z) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hr.1]
    ext a
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff (se.symm : R →+* S.presheaf.stalk x) a)
  have hzdim : ringKrullDim R = n := by rw [← ringKrullDim_eq_of_ringEquiv se, ← hr.2]
  have hz : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := isPartOfRegularSystemOfParameters_of_span_eq z hzspan hzdim
  let q := Fintype.equivFin {i : Fin m // x ∈ D i}
  let j : Fin (Fintype.card {i : Fin m // x ∈ D i}) → Fin n := fun l => e (q.symm l)
  have hj : Function.Injective j := e.injective.comp q.symm.injective
  refine (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial _ R _ (fun l => z (j l)) (fun _ => 1) (isPartOfRegularSystemOfParameters_comp_injective z hz j hj)
    (fun _ => le_rfl) ?_).1
  have hprod : ((∏ l, z (j l) ^ (fun _ => 1) l : R) : K) = AffineCharts.stalkToField M x (∏ l, r (j l)) := by
    simp only [pow_one]
    rw [map_prod, SubmonoidClass.coe_finsetProd]
    rfl
  rw [hprod]
  have hmem : ∀ a, AffineCharts.stalkToField M x a ∈ R := fun a => (AffineCharts.mem_point M).2 ⟨a, rfl⟩
  have hID : ∀ a, AffineCharts.stalkToField M x a ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (dvrLocalRingsOffClosed M Z D) R ↔ (∏ l, r (j l)) ∣ a := by
    intro a
    constructor
    · rintro ⟨-, ha⟩
      refine prod_dvd_of_prime_of_not_dvd (fun l => r (j l)) (fun l => hp _) (fun l l' hl => hnd _ _ (hj.ne hl)) a (fun l => ?_) _
      obtain ⟨y, h, hyD, hyZ, hd⟩ := exists_specializes_isDVRSubalgebra_mem hK M Z D hgen hD hxZ (q.symm l).1 (hP _ (q.symm l).2)
      have h1 := (stalkToField_mem_nonUnitsIn_iff hB M h a).1
        (ha _ (Set.mem_iUnion.2 ⟨_, y, hyD, hyZ, hd, rfl⟩) (point_le_of_specializes M h))
      rw [hpe _ y h hyD hd, hI (q.symm l)] at h1
      exact Ideal.mem_span_singleton.1 h1
    · intro ha
      refine ⟨hmem a, fun O hO hle => ?_⟩
      obtain ⟨i, y, hyD, -, hd, rfl⟩ := Set.mem_iUnion.1 hO
      have h := specializes_of_point_le M x y hle
      have hxD : x ∈ D i := h.mem_closed (D i).2 hyD
      rw [stalkToField_mem_nonUnitsIn_iff hB M h a, hpe i y h hyD hd, hI ⟨i, hxD⟩, Ideal.mem_span_singleton]
      refine Dvd.dvd.trans ?_ ha
      have := Finset.dvd_prod_of_mem (fun l => r (j l)) (Finset.mem_univ (q ⟨i, hxD⟩))
      simpa [j] using this
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨b', rfl⟩ := (AffineCharts.mem_point M).1 hb.1
    obtain ⟨c, rfl⟩ := (hID b').1 hb
    refine Submodule.mem_span_singleton.2 ⟨⟨a * AffineCharts.stalkToField M x c, R.mul_mem (idealOfSheaf_point_subset M _ x ha) (hmem c)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    ring
  · refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨1, one_mem_closedSubsetIdeal_of_not_mem M Z x hxZ, _, (hID _).2 dvd_rfl, (one_mul _).symm⟩

theorem eq_of_mem_dvrLocalRingsOffClosed (hK : StalkGeneralizationCorrespondence.{u}) (M : FunctionFieldModel S k K) (Z : Closeds S) {m : ℕ} (D : Fin m → Closeds S)
    (hgen : genericPoint S ∉ Z) (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) (i i' : Fin m) (O : Subalgebra k K)
    (hO : O ∈ dvrLocalRingsOffClosed M Z D i) (hO' : O ∈ dvrLocalRingsOffClosed M Z D i') : i = i' := by
  obtain ⟨x, hx, hxZ, hd, rfl⟩ := hO
  obtain ⟨x', hx', -, -, e'⟩ := hO'
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M e'
  obtain ⟨hreg, n, r, e, hr, hI⟩ := hD x hxZ
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isRegularParameterSystem hr
  have hpe : ∀ i (hi : x ∈ D i), generalizationPrime (specializes_refl x) = Ideal.span {r (e ⟨i, hi⟩)} := fun i hi => by
    rw [← hI ⟨i, hi⟩]
    refine generalizationPrime_eq_stalkIdeal_of_isPrime hK M (D i) (genericPoint_not_mem_of_isStrictNormalCrossingsFamilyAt (hD _ hgen) i) _ hi hd ?_
    rw [hI ⟨i, hi⟩]; exact (Ideal.span_singleton_prime (hp _).ne_zero).2 (hp _)
  by_contra hne
  refine hnd (e ⟨i, hx⟩) (e ⟨i', hx'⟩) (fun h => hne (congrArg Subtype.val (e.injective h))) ?_
  rw [← Ideal.mem_span_singleton, ← hpe i hx, hpe i' hx']
  exact Ideal.subset_span rfl

end DiscreteValuationPoints

theorem divisorFrameSnc_of_stalkGeneralizationCorrespondence (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hK : StalkGeneralizationCorrespondence.{u}) :
    DivisorFrameSncOfLogSncOffClosed.{u} p := by
  intro K _ _ _ S _ M Z m D _ hgen hD
  exact ⟨DiscreteValuationPoints.dvrLocalRingsOffClosed_finite M Z D hgen hD,
    DiscreteValuationPoints.isSncWithDivisors_of_not_mem hK (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p) M Z D hgen hD, DiscreteValuationPoints.eq_of_mem_dvrLocalRingsOffClosed hK M Z D hgen hD⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
