import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.TransverseCutOfRegularQuotient
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem isPoint_stalkSubalgebra_of_isRegularLocalRing {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {X : Scheme.{u}} [IsIntegral X]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (x : X) (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (M.stalkSubalgebra x) := by
  obtain ⟨U, hU, hxU⟩ := Desingularization.SemistableReduction.SchemeModels.AffineCharts.exists_isAffineOpen_mem x
  refine Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.isPt_of_essPt_of_normal ?_ ?_
  · have hxy : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    have hy : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ U := hxy.symm ▸ hxU
    have hloc := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkSubalgebra_fromSpec_eq_localization
      M hU (hU.primeIdealOf ⟨x, hxU⟩) hy
    rw [← hxy]
    refine ⟨Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U
      (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hy), ?_, ?_, ?_⟩
    · exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.fg_chartSubalgebra M hU _
    · exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.spansFractionField_chartSubalgebra M hU _
    · exact ⟨_, Ideal.comap_isPrime _ _, hloc⟩
  · intro z hz
    haveI : IsRegularLocalRing (X.presheaf.stalk x) := hreg
    haveI : IsIntegrallyClosed (X.presheaf.stalk x) :=
      Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
    haveI : IsIntegrallyClosed (M.stalkSubalgebra x) :=
      IsIntegrallyClosed.of_equiv (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x)
    haveI := Desingularization.SemistableReduction.SchemeModels.AffineCharts.isFractionRing_stalkSubalgebra M hU hxU
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hz
    exact y.2

end Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters

namespace Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters
universe u
open IsLocalRing

theorem false_of_linearIndependent_eq_smul {K M : Type*} {ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] {v : ι → M} (h : LinearIndependent K v) {i j : ι}
    (hij : i ≠ j) (c : K) (he : v j = c • v i) : False := by
  classical
  have h0 := linearIndependent_iff'.mp h {i, j} (fun k => if k = j then (1 : K) else -c) ?_ j (by simp)
  · simp at h0
  · rw [Finset.sum_pair hij]
    simp [hij, he]

theorem notMem_span_singleton_of_ne {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdim : ringKrullDim A = m) {i j : Fin m} (hij : i ≠ j) :
    z j ∉ Ideal.span ({z i} : Set A) := by
  intro hmem
  have hzm : ∀ k, z k ∈ maximalIdeal A := fun k => by rw [← hz]; exact Ideal.subset_span ⟨k, rfl⟩
  have hli := Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal
    z hz hdim hzm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  refine false_of_linearIndependent_eq_smul hli hij (algebraMap A (ResidueField A) a) ?_
  have e1 : (⟨z j, hzm j⟩ : maximalIdeal A) = a • ⟨z i, hzm i⟩ := Subtype.ext (show z j = a * z i from ha.symm)
  show (maximalIdeal A).toCotangent ⟨z j, hzm j⟩ = _ • (maximalIdeal A).toCotangent ⟨z i, hzm i⟩
  rw [e1, map_smul, algebraMap_smul]

theorem radical_span_prod_eq {A : Type u} [CommRing A] [IsRegularLocalRing A] {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdim : ringKrullDim A = m) (S : Finset (Fin m)) :
    (Ideal.span {∏ i ∈ S, z i}).radical = Ideal.span {∏ i ∈ S, z i} := by
  classical
  have hzm : ∀ k, z k ∈ maximalIdeal A := fun k => by rw [← hz]; exact Ideal.subset_span ⟨k, rfl⟩
  have hli := Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal
    z hz hdim hzm
  have hP : ∀ k, (Ideal.span ({z k} : Set A)).IsPrime :=
    Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli
  have hdvd : ∀ (T : Finset (Fin m)) (r : A), (∀ k ∈ T, r ∈ Ideal.span ({z k} : Set A)) →
      (∏ i ∈ T, z i) ∣ r := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro r _; simp
    | @insert a T haT ih =>
      intro r hr
      obtain ⟨s, hs⟩ := ih r (fun k hk => hr k (Finset.mem_insert_of_mem hk))
      have hra : r ∈ Ideal.span ({z a} : Set A) := hr a (Finset.mem_insert_self a T)
      rw [hs] at hra
      rcases (hP a).mem_or_mem hra with h1 | h1
      · exfalso
        obtain ⟨l, hl, hzl⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP a)).mp h1
        exact notMem_span_singleton_of_ne z hz hdim (i := a) (j := l) (by rintro rfl; exact haT hl) hzl
      · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h1
        rw [Finset.prod_insert haT, hs, ← ht]
        exact ⟨t, by ring⟩
  refine le_antisymm ?_ Ideal.le_radical
  intro r hr
  obtain ⟨n, hn⟩ := hr
  rw [Ideal.mem_span_singleton]
  refine hdvd S r fun k hk => (hP k).mem_of_pow_mem n ?_
  rw [Ideal.mem_span_singleton] at hn ⊢
  exact dvd_trans (Finset.dvd_prod_of_mem z hk) hn

end Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters

namespace Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters
universe u

theorem stalk_mem_ideal_map_of_forall_specializes {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hxV : x ∈ V)
    (I : Ideal Γ(X, V)) (hI : I.radical = I) (g : X.presheaf.stalk x)
    (hkey : ∀ (y : X) (h : y ⤳ x) (hy : y ∈ V),
      (∀ b ∈ I, ¬ IsUnit ((X.presheaf.germ V y hy).hom b)) ↔ ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom g))
    (hg : (Ideal.span {g}).radical = Ideal.span {g}) :
    Ideal.map (X.presheaf.germ V x hxV).hom I = Ideal.span {g} := by
  classical
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have hgs : ∀ {y : X} (h : y ⤳ x) (hy : y ∈ V) (b : Γ(X, V)),
      (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ V x hxV).hom b) = (X.presheaf.germ V y hy).hom b := by
    intro y h hy b
    rw [show (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ V x hxV).hom b) =
      (X.presheaf.germ V x hxV ≫ X.presheaf.stalkSpecializes h).hom b from rfl,
      TopCat.Presheaf.germ_stalkSpecializes]
  have hprime : ∀ Q : Ideal (X.presheaf.stalk x), Q.IsPrime →
      ∃ (y : X) (h : y ⤳ x) (hy : y ∈ V), ∀ r, r ∈ Q ↔ ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom r) := by
    intro Q hQ
    let q : PrimeSpectrum Γ(X, V) :=
      ⟨Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x)), Ideal.comap_isPrime _ _⟩
    have hqp : q.asIdeal ≤ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
      intro a ha
      by_contra hna
      have hu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk x) a) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal a).mpr hna
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
    have hyV : hV.fromSpec q ∈ V := by
      rw [← SetLike.mem_coe, ← hV.range_fromSpec]
      exact Set.mem_range_self _
    have hsp : hV.fromSpec q ⤳ x := by
      have h1 := ((PrimeSpectrum.le_iff_specializes q (hV.primeIdealOf ⟨x, hxV⟩)).mp hqp).map
        (hV.fromSpec).continuous
      rwa [hV.fromSpec_primeIdealOf] at h1
    refine ⟨hV.fromSpec q, hsp, hyV, fun r => ?_⟩
    letI : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec q)) := X.presheaf.algebra_section_stalk ⟨_, hyV⟩
    haveI hlocq : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec q)) q.asIdeal :=
      hV.isLocalization_stalk' q hyV
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl r
    have hsx : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk x) s) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal s).mpr s.2
    have hsy : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec q)) s) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ q.asIdeal s).mpr (fun hs => s.2 (hqp hs))
    have e1 := IsLocalization.mk'_spec (X.presheaf.stalk x) a s
    have e2 := congrArg (X.presheaf.stalkSpecializes hsp).hom e1
    rw [map_mul] at e2
    change _ * (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.germ V x hxV).hom s) =
      (X.presheaf.stalkSpecializes hsp).hom ((X.presheaf.germ V x hxV).hom a) at e2
    rw [hgs hsp hyV, hgs hsp hyV] at e2
    rw [← Ideal.mul_unit_mem_iff_mem Q hsx, e1]
    change a ∈ q.asIdeal ↔ _
    have hu : IsUnit ((X.presheaf.stalkSpecializes hsp).hom (IsLocalization.mk' (X.presheaf.stalk x) a s)) ↔
        IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec q)) a) := by
      change _ ↔ IsUnit ((X.presheaf.germ V _ hyV).hom a)
      rw [← e2]
      exact (IsUnit.mul_iff.trans (and_iff_left hsy)).symm
    rw [hu, IsLocalization.AtPrime.isUnit_to_map_iff _ q.asIdeal a]
    simp [Ideal.primeCompl]
  have hJQ : ∀ Q : Ideal (X.presheaf.stalk x), Q.IsPrime →
      (Ideal.map (X.presheaf.germ V x hxV).hom I ≤ Q ↔ g ∈ Q) := by
    intro Q hQ
    obtain ⟨y, h, hy, hr⟩ := hprime Q hQ
    rw [Ideal.map_le_iff_le_comap, hr g, ← hkey y h hy]
    constructor
    · intro hle b hb
      have h1 := (hr _).mp (hle hb)
      rwa [hgs h hy] at h1
    · intro hall b hb
      show (X.presheaf.germ V x hxV).hom b ∈ Q
      rw [hr, hgs h hy]
      exact hall b hb
  have hJrad : (Ideal.map (X.presheaf.germ V x hxV).hom I).radical = Ideal.map (X.presheaf.germ V x hxV).hom I := by
    have h1 := IsLocalization.map_radical (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (X.presheaf.stalk x) I
    rw [hI] at h1
    exact h1.symm
  rw [← hJrad, Ideal.radical_eq_sInf, ← hg, Ideal.radical_eq_sInf]
  congr 1
  ext Q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr ((hJQ Q h2).mp h1), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hJQ Q h2).mpr ((Ideal.span_singleton_le_iff_mem _).mp h1), h2⟩

end Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters
