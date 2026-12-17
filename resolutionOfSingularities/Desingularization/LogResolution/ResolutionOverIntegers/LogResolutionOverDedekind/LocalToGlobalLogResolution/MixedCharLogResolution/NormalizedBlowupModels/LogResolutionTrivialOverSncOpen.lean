import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.PrincipalBoundaryOfBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.LogSncCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.LogResolutionPrincipalBoundary

theorem existsLogResolutionTrivialOverSncOpen_of_separatingBlowup (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))] (hSR : ExistsSeparatingLogSncBlowup.{u})
    (h1 : IsLSncAtOfSncDOfIsPrincipalAt (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (h2 : IsSncAtOfIsStrictNormalCrossingsFamilyAt (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hN : NormalizedBlowupOfRegularBlowup (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hCl : MemClosureOfPointIffLe (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hSC : MaximalIdealComapLeOfMem p) (hBS : IsCompleteFFiniteBase p) (hCS : StalkIdealIsPrincipalOfIsEffectiveCartier.{u}) (hIP : StalkIdealIsPrincipalOfIsIsoBlowup.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ExistsLogResolutionTrivialOverSncOpen p := by
  intro K _ _ F hOK hp0 hR m D hD V hV hVs hVπ l I hI hIV
  obtain ⟨S, _, M, -, hn, hsp, -⟩ := hR
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms.specAxioms _
  have hvar : IsNormalVariety M.pointSpace := hsp ▸ F.var
  have hX : ∀ x, M.point x ∈ F.X := fun x => hsp ▸ ⟨x, rfl⟩
  obtain ⟨P, hP0, hπ⟩ := existsIdealSheafOfCoherentIdeal_of_isNoetherianRing _ hB K S M F.π hvar (hsp ▸ F.idl)
  have hIi : ∀ i, ∃ II : S.IdealSheafData, II ≠ ⊥ ∧ ∀ x, M.idealOfSheaf II (M.point x) = I i (M.point x) :=
    fun i => existsIdealSheafOfCoherentIdeal_of_isNoetherianRing _ hB K S M (I i) hvar (hsp ▸ (hI i).1)
  choose II hII0 hII using hIi
  obtain ⟨N, e, hinj, hre⟩ := exists_fin_injective_range_eq (Set.finite_iUnion fun i => (hD.1 i).1)
  have hDe : (⋃ i, D i) = Set.range e := hre.symm
  have he : ∀ j, e j ∈ M.pointSpace ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (e j) ∧ (1 : K) ∈ M.idealOfSheaf P (e j) := by
    intro j
    have hj : e j ∈ ⋃ i, D i := hre ▸ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
    obtain ⟨g1, g2, g3⟩ := (hD.1 i).2 _ hi
    have g1' : e j ∈ M.pointSpace := hsp ▸ g1
    obtain ⟨y, hy⟩ := g1'
    refine ⟨⟨y, hy⟩, g2, ?_⟩
    rw [← hy, hπ, hy]
    exact g3
  have hgood : ∀ x, (x ∉ P.support ∨ M.point x ∈ V) → IsPrincipalAt (M.idealOfSheaf P) (M.point x) ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (M.idealOfSheaf P) D (M.point x) := by
    intro x hx
    by_cases h0 : x ∈ P.support
    · have hxV : M.point x ∈ V := hx.resolve_left (fun h => h h0)
      have h10 : (1 : K) ∉ F.π (M.point x) := by
        rw [← hπ]
        exact fun h => (one_mem_idealOfSheaf_iff_not_mem_support M P x).1 h h0
      exact ⟨isPrincipalAt_congr (hπ x).symm (hVπ _ hxV), isSncWithDivisors_congr (hπ x).symm (hVs _ hxV h10)⟩
    · have h11 : (1 : K) ∈ M.idealOfSheaf P (M.point x) := (one_mem_idealOfSheaf_iff_not_mem_support M P x).2 h0
      exact ⟨isPrincipalAt_of_one_mem M h11, isSncWithDivisors_congr (hπ x).symm (hD.2 _ (hX x) (hπ x ▸ h11))⟩
  have hT := fun x (hx : x ∉ P.support ∨ M.point x ∈ V) =>
    h1 K S M P e hn hinj he m D hDe x (hgood x hx).1 (hgood x hx).2
  let U : S.Opens := ⟨{x | M.point x ∈ V}, isOpenPreimageOfOpenSubspace_of_specAxioms _ hB K S M V (hsp ▸ hV)⟩
  obtain ⟨s, pr, -, hpr⟩ := exists_fin_injective_range_eq
    (T := {ab : Fin N × Fin N | ab.1 ≠ ab.2 ∧ ∃ i, e ab.1 ∈ D i ∧ e ab.2 ∈ D i}) (Set.toFinite _)
  have hprs : ∀ j, ((closureOfPoint M (e (pr j).1) : Closeds S) : Set S) ∩ closureOfPoint M (e (pr j).2) ⊆ (P.support : Set S) \ U := by
    rintro j x ⟨hxa, hxb⟩
    have hj : pr j ∈ {ab : Fin N × Fin N | ab.1 ≠ ab.2 ∧ ∃ i, e ab.1 ∈ D i ∧ e ab.2 ∈ D i} := hpr ▸ ⟨j, rfl⟩
    obtain ⟨hne, i, ha, hb⟩ := hj
    have hla := (hCl K S M _ (he _).1 x).1 hxa
    have hlb := (hCl K S M _ (he _).1 x).1 hxb
    by_contra hc
    have hor : x ∉ P.support ∨ M.point x ∈ V := by
      by_contra h
      rw [not_or, not_not] at h
      exact hc ⟨h.1, h.2⟩
    exact hne (hinj ((hgood x hor).2.2 i ⟨ha, hla⟩ ⟨hb, hlb⟩))
  obtain ⟨hcomp, hchar, hff⟩ := hBS
  have := M.ft
  have := M.qc
  obtain ⟨J, W, ν, hJ0, hW, hJs, hbl, hiso, hlog, hPc, hIc, hsep⟩ :=
    hSR (p : ℕ) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) hcomp hff S M.s inferInstance (natCast_eq_zero_of_natCast_field_eq_zero M _ hp0) P hP0
      (hSC K S M P fun x => ⟨by rw [hπ, ← hOK.1]; exact F.pπ _ (hX x), fun i => by rw [hπ]; exact hOK.2.2.1 rfl _ (hX x) i⟩)
      N (fun j => closureOfPoint M (e j)) (fun j => closure_closureOfPoint_diff_support M P (e j) (he j).2.2)
      (fun x hx => (hT x (Or.inl hx)).2 ((one_mem_idealOfSheaf_iff_not_mem_support M P x).2 hx))
      l II hII0 (fun i => support_subset_of_idealOfSheaf_subset_radicalIn M fun x => by rw [hπ, hII]; exact (hI i).2 _ (hX x))
      U (fun x hx => (hT x (Or.inr hx)).1)
      (fun x hx => ⟨(isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms _ hB K S M P x).1 (hgood x (Or.inr hx)).1,
        fun i => (isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms _ hB K S M (II i) x).1 (isPrincipalAt_congr (hII i x).symm (hIV i _ hx))⟩)
      s pr hprs
  have := hW
  have hreg : ∀ w, IsRegularLocalRing (W.presheaf.stalk w) := by
    obtain ⟨q, Vc, -, -, hls⟩ := hlog
    exact fun w => (hls w).1
  obtain ⟨M', hC, hd, hsp', hoffJ⟩ := hN K S W M ν J hJ0 hbl hreg (isIntegrallyClosed_point M hn)
  refine ⟨M.idealOfSheaf J, isLogResolutionIdealPrincipalBoundary_of_blowup _ hB h2 hCS F M M' ν P J hn hsp hπ hJ0 hJs hC hd hsp' hoffJ e hinj he D hDe hlog hPc I II hII hIc
    ?_, ?_⟩
  · intro a b hab hi
    have hm : (a, b) ∈ Set.range pr := by
      rw [hpr]
      exact ⟨hab, hi⟩
    obtain ⟨j, hj⟩ := hm
    have := hsep j
    rw [hj] at this
    exact this
  · intro R hR
    have hRX : R ∈ M.pointSpace := hsp ▸ hV.1 hR
    obtain ⟨x, rfl⟩ := hRX
    exact (isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms _ hB K S M J x).2 (hIP S W ν J hbl U hiso x hR)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
