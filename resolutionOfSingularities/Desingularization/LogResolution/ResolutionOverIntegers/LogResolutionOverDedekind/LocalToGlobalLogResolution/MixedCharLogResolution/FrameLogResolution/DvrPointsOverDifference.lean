import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GeneralizationPrimeMembership
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

namespace DiscreteValuationPointsOffClosed

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S S' : Scheme.{u}}
  [IsIntegral S] [IsIntegral S']

def dvrPointsOverSdiff (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S) (Z T : Closeds S) : Set S' :=
  {η | ν.base η ∈ T ∧ ν.base η ∉ Z ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M'.point η)}

variable [FaithfulSMul k K] [IsNoetherianRing k] (hK : StalkGeneralizationCorrespondence.{u}) (hB : ChartAxioms k)
  (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S) (Z : Closeds S) {m : ℕ} (D : Fin m → Closeds S)
  (hV' : IsNormalVariety M'.pointSpace) (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
  (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) → M'.point w ∈ M.pointSpace)

include hdom hoff in
omit [IsNoetherianRing k] in
theorem point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff (i : Fin m) (η : S') (h : η ∈ dvrPointsOverSdiff M' ν Z (D i)) : M'.point η ∈ dvrLocalRingsOffClosed M Z D i := by
  have e := point_eq_of_base_not_mem M M' ν Z hdom hoff η h.2.1
  exact ⟨ν.base η, h.1, h.2.1, e ▸ h.2.2, e⟩

include hK hB hV' hdom hoff in
theorem exists_mem_dvrPointsOverSdiff_specializes (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) (i : Fin m) (w : S') (hi : ν.base w ∈ D i)
    (hw : ν.base w ∉ Z) : ∃ η ∈ dvrPointsOverSdiff M' ν Z (D i), η ⤳ w := by
  obtain ⟨hreg, n, r, e, hr, hid⟩ := hD _ hw
  have hp : Prime (r (e ⟨i, hi⟩)) :=
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters r (isPartOfRegularSystemOfParameters_of_span_eq r hr.1 hr.2.symm)).1 _
  have hp' : Prime (stalkEquivPoint M (ν.base w) (r (e ⟨i, hi⟩))) :=
    (MulEquiv.prime_iff (stalkEquivPoint M (ν.base w)).toMulEquiv).mpr hp
  obtain ⟨η, h, h1, h2⟩ := exists_specializes_isDVRSubalgebra_of_prime hB M' hV' w _ (point_eq_of_base_not_mem M M' ν Z hdom hoff w hw) _ hp'
  have h' : ν.base η ⤳ ν.base w := h.map ν.base.hom.continuous
  have hZ : ν.base η ∉ Z := fun hz => hw (h'.mem_closed Z.2 hz)
  refine ⟨η, ⟨?_, hZ, h2⟩, h⟩
  rw [hK.1 S (D i) _ _ h', hid ⟨i, hi⟩, Ideal.span_singleton_le_iff_mem, mem_generalizationPrime_iff hB M,
    ← point_eq_of_base_not_mem M M' ν Z hdom hoff η hZ]
  exact (h1 _).2 dvd_rfl

include hK hB hV' hdom hoff in
theorem exists_stalkIdeal_strictTransforms_eq_generalizationPrime (hD : ∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) (i : Fin m) (hfin : (dvrLocalRingsOffClosed M Z D i).Finite) (w : S')
    (hsub : {O | O ∈ dvrLocalRingsOffClosed M Z D i ∧ M'.point w ≤ O}.Subsingleton) (hw : w ∈ strictTransforms ν (Z : Set S) D i) :
    ∃ (η : S') (h : η ⤳ w), η ∈ dvrPointsOverSdiff M' ν Z (D i) ∧
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (strictTransforms ν (Z : Set S) D i)) w = generalizationPrime h := by
  have hGf : (dvrPointsOverSdiff M' ν Z (D i)).Finite :=
    (hfin.preimage (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M').injOn).subset fun η h => point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff i η h
  have hU : (strictTransforms ν (Z : Set S) D i : Set S') = ⋃ η ∈ dvrPointsOverSdiff M' ν Z (D i), closure {η} := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ (hGf.isClosed_biUnion fun _ _ => isClosed_closure)
      rintro x ⟨h1, h2⟩
      obtain ⟨η, hη, h⟩ := exists_mem_dvrPointsOverSdiff_specializes hK hB M M' ν Z D hV' hdom hoff hD i x h1 h2
      exact Set.mem_biUnion hη (specializes_iff_mem_closure.mp h)
    · refine Set.iUnion₂_subset fun η hη => closure_mono ?_
      exact Set.singleton_subset_iff.2 ⟨hη.1, hη.2.1⟩
  have hw' : w ∈ (strictTransforms ν (Z : Set S) D i : Set S') := hw
  rw [hU] at hw'
  obtain ⟨η, hη, hwη⟩ := Set.mem_iUnion₂.mp hw'
  have h : η ⤳ w := specializes_iff_mem_closure.mpr hwη
  let T₁ : Closeds S' := ⟨closure {η}, isClosed_closure⟩
  let T₂ : Closeds S' := ⟨⋃ η' ∈ dvrPointsOverSdiff M' ν Z (D i) \ {η}, closure {η'},
    (hGf.subset Set.diff_subset).isClosed_biUnion fun _ _ => isClosed_closure⟩
  have hT : strictTransforms ν (Z : Set S) D i = T₁ ⊔ T₂ := by
    apply SetLike.coe_injective
    rw [hU, Closeds.coe_sup]
    ext x
    simp only [T₁, T₂, Closeds.coe_mk, Set.mem_union, Set.mem_iUnion₂]
    constructor
    · rintro ⟨η', h1, h2⟩
      by_cases he : η' = η
      · exact Or.inl (he ▸ h2)
      · exact Or.inr ⟨η', ⟨h1, he⟩, h2⟩
    · rintro (h1 | ⟨η', h1, h2⟩)
      · exact ⟨η, hη, h1⟩
      · exact ⟨η', h1.1, h2⟩
  have hw2 : w ∉ T₂ := by
    intro h2
    obtain ⟨η', h1, h3⟩ := Set.mem_iUnion₂.mp (show w ∈ ⋃ η' ∈ dvrPointsOverSdiff M' ν Z (D i) \ {η}, closure {η'} from h2)
    have h' : η' ⤳ w := specializes_iff_mem_closure.mpr h3
    exact h1.2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M' (hsub ⟨point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff i η' h1.1, point_le_of_specializes M' h'⟩
      ⟨point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff i η hη, point_le_of_specializes M' h⟩))
  refine ⟨η, h, hη, ?_⟩
  rw [hT, hK.2.2.1 S' T₁ T₂ w hw2]
  exact hK.2.1 S' T₁ η w isGenericPoint_closure h

variable (w : S') {n : ℕ} (r : Fin n → S'.presheaf.stalk w) (hr : ∀ j, Prime (r j)) (J : Finset (Fin n)) (N : ℕ)
  (hN : stalkToField M' w ((∏ j ∈ J, r j) ^ N) ∈
    spanIn (M'.point w) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback M.pointSpace (M.closedSubsetIdeal Z)) (dvrLocalRingsOffClosed M Z D) (M'.point w)))

include hK hB hV' hdom hoff hr hN in
theorem exists_generalizationPrime_eq_span_of_mem_dvrPointsOverSdiff (i : Fin m) (η : S') (h : η ⤳ w) (hη : η ∈ dvrPointsOverSdiff M' ν Z (D i)) :
    ∃ j, generalizationPrime h = Ideal.span {r j} := by
  have hle := point_le_of_specializes M' h
  have hP : (∏ j ∈ J, r j) ^ N ∈ generalizationPrime h := by
    rw [mem_generalizationPrime_iff hB M']
    refine (spanIn_subset_nonUnitsIn hB M' η ?_ (spanIn_mono_subalgebra hle hN)).2
    intro f hf
    refine spanIn_subset_nonUnitsIn hB M' η ?_ (spanIn_mono_subalgebra hle hf)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have haR : a ∈ M'.point η := hle (pullback_idealOfSheaf_subset M _ _ ha)
    have hbO := hb.2 (M'.point η) (Set.mem_iUnion.2 ⟨i, point_mem_dvrLocalRingsOffClosed_of_mem_dvrPointsOverSdiff M M' ν Z D hdom hoff i η hη⟩) hle
    exact ⟨mul_mem haR hbO.1, fun hu => hbO.2 (isUnitIn_of_mul hbO.1 haR (by rwa [mul_comm]))⟩
  obtain ⟨j, -, hj⟩ := exists_prime_dvd_mem_of_dvd_prod_pow _ (generalizationPrime_isPrime h) r hr J N _ dvd_rfl hP
  obtain ⟨y, hy, e, -⟩ := exists_generalizationPrime_eq_span_of_prime hB M' hV' w (r j) (hr j)
  have h1 : generalizationPrime hy ≤ generalizationPrime h := by rw [e]; exact (Ideal.span_singleton_le_iff_mem _).2 hj
  have hsp := specializes_of_generalizationPrime_le hK hy h h1
  refine ⟨j, e ▸ le_antisymm (fun a ha => ?_) h1⟩
  rw [mem_generalizationPrime_iff hB M'] at ha ⊢
  refine not_isUnitIn_of_mem_nonUnitsIn_of_isDVRSubalgebra hB hη.2.2 (point_le_of_specializes M' hsp) (z := stalkToField M' w (r j)) (hle (stalkToField_mem_point M' w _)) ?_ ?_
    ⟨hle (stalkToField_mem_point M' w _), ha⟩
  · exact fun h0 => (hr j).ne_zero (stalkToField_injective M' w (by rw [h0, map_zero]))
  · rw [← mem_generalizationPrime_iff hB M' hy, e]; exact Ideal.mem_span_singleton_self _

include hK hB hV' hdom hoff hr hN in
theorem exists_generalizationPrime_eq_span_of_isPrincipalAt (hpr : IsPrincipalAt (pullback M.pointSpace (M.closedSubsetIdeal Z)) (M'.point w)) (η : S') (h : η ⤳ w) (hη : ν.base η ∈ Z)
    (hmax : ∀ y, ν.base y ∈ Z → y ⤳ η → y = η) : ∃ j, generalizationPrime h = Ideal.span {r j} := by
  have hle := point_le_of_specializes M' h
  obtain ⟨g, hg⟩ := hpr
  have hgp : g ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) := by rw [hg]; exact mem_spanIn_of_mem rfl
  obtain ⟨g₀, rfl⟩ := (mem_point M').mp (pullback_idealOfSheaf_subset M _ _ hgp)
  have hdvd : ∀ a, stalkToField M' w a ∈ spanIn (M'.point w) {stalkToField M' w g₀} → g₀ ∣ a := by
    intro a ha
    obtain ⟨c, hc, e⟩ := StrictNormalCrossings.mem_spanIn_singleton_iff.mp ha
    obtain ⟨c₀, rfl⟩ := (mem_point M').mp hc
    exact ⟨c₀, stalkToField_injective M' w (by rw [e, map_mul, mul_comm])⟩
  have hgP : g₀ ∈ generalizationPrime h := by
    rw [mem_generalizationPrime_iff hB M']
    intro hu
    exact base_not_mem_of_one_mem_pullback M M' ν Z hdom hoff η (one_mem_spanIn_of_isUnitIn_mem (pullback_idealOfSheaf_mono M M' ν hdom _ hle hgp) hu) hη
  have hga : g₀ ∣ (∏ j ∈ J, r j) ^ N := by
    refine hdvd _ (spanIn_subset_of_subset (spanIn_subset_of_subset ?_) hN)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mul_comm]
    exact mul_mem_spanIn hb.1 (hg ▸ ha)
  obtain ⟨j, hjg, hj⟩ := exists_prime_dvd_mem_of_dvd_prod_pow _ (generalizationPrime_isPrime h) r hr J N _ hga hgP
  obtain ⟨y, hy, e, -⟩ := exists_generalizationPrime_eq_span_of_prime hB M' hV' w (r j) (hr j)
  have h1 : generalizationPrime hy ≤ generalizationPrime h := by rw [e]; exact (Ideal.span_singleton_le_iff_mem _).2 hj
  have hsp := specializes_of_generalizationPrime_le hK hy h h1
  have hyZ : ν.base y ∈ Z := by
    by_contra hyZ
    have h1y := one_mem_pullback_of_base_not_mem M M' ν Z hdom y hyZ
    obtain ⟨V, hV⟩ := LogRegularFrames.exists_affineOpens_mem (ν.base w)
    have hV2 : ν.base y ∈ (V : S.Opens) := (hy.map ν.base.hom.continuous).mem_open V.1.isOpen hV
    obtain ⟨T, hT1, hT0⟩ : ∃ T : Set K, pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point y) = spanIn (M'.point y) T ∧
        pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) = spanIn (M'.point w) T :=
      ⟨_, StrictNormalCrossings.pullback_idealOfSheaf_eq_spanIn M M' ν y (hdom y) (Scheme.IdealSheafData.vanishingIdeal Z) V hV2,
        StrictNormalCrossings.pullback_idealOfSheaf_eq_spanIn M M' ν w (hdom w) (Scheme.IdealSheafData.vanishingIdeal Z) V hV⟩
    rw [hT1] at h1y
    refine (spanIn_subset_nonUnitsIn hB M' y (fun t ht => ?_) h1y).2 (isUnitIn_one _)
    have htP : t ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) := by rw [hT0]; exact mem_spanIn_of_mem ht
    obtain ⟨t₀, rfl⟩ := (mem_point M').mp (pullback_idealOfSheaf_subset M _ _ htP)
    refine ⟨point_le_of_specializes M' hy (stalkToField_mem_point M' w _), ?_⟩
    rw [← mem_generalizationPrime_iff hB M' hy, e, Ideal.mem_span_singleton]
    exact hjg.trans (hdvd _ (hg ▸ htP))
  obtain rfl := hmax y hyZ hsp
  exact ⟨j, e⟩

end DiscreteValuationPointsOffClosed

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
