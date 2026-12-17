import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartDataAtCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.JacobianFormalFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SncPrincipalRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {C_o C_s : StrictLogChart p n S}

attribute [local instance] ChartDataAtCorrespondingCenters.ring ChartDataAtCorrespondingCenters.prime ChartDataAtCorrespondingCenters.zprime ChartDataAtCorrespondingCenters.reg ChartDataAtCorrespondingCenters.ringO ChartDataAtCorrespondingCenters.localO
  ChartDataAtCorrespondingCenters.noethO ChartDataAtCorrespondingCenters.ρ_local

abbrev ChartDataAtCorrespondingCenters.targetLocalRing (st : ChartDataAtCorrespondingCenters V C_o C_s) : Type u := Localization.AtPrime (quotientPrime st.C'_o st.z)

noncomputable instance ChartDataAtCorrespondingCenters.instAlgebraTargetLocalRing (st : ChartDataAtCorrespondingCenters V C_o C_s) : Algebra st.Oo st.targetLocalRing := st.ρ.toAlgebra

instance ChartDataAtCorrespondingCenters.instIsLocalHomTargetLocalRing (st : ChartDataAtCorrespondingCenters V C_o C_s) : IsLocalHom (algebraMap st.Oo st.targetLocalRing) := st.ρ_local

noncomputable def ChartDataAtCorrespondingCenters.logCoord (st : ChartDataAtCorrespondingCenters V C_o C_s) {s : ℕ} (ι : Fin s → Fin n) : Fin s → st.targetLocalRing :=
  fun k => algebraMap (ChartQuotient st.C'_o) st.targetLocalRing (Ideal.Quotient.mk _ (st.C'_o.coord (ι k)))

structure CompletionSquareData (st : ChartDataAtCorrespondingCenters V C_o C_s) where
  A : Type u
  A' : Type u
  [rA : CommRing A]
  [dA : IsDomain A]
  [lA : IsLocalRing A]
  [nA : IsIntegrallyClosed A]
  [rA' : CommRing A']
  [dA' : IsDomain A']
  [lA' : IsLocalRing A']
  [algebraSourceCompletion : Algebra st.Oo A]
  [aOA' : Algebra st.targetLocalRing A']
  [aAA : Algebra A A']
  [aOA'' : Algebra st.Oo A']
  [tw1 : IsScalarTower st.Oo st.targetLocalRing A']
  [tw2 : IsScalarTower st.Oo A A']
  [lh1 : IsLocalHom (algebraMap st.Oo A)]
  [lh2 : IsLocalHom (algebraMap st.targetLocalRing A')]
  [lh3 : IsLocalHom (algebraMap A A')]
  cA : IsCompletionOf st.Oo A
  cA' : IsCompletionOf st.targetLocalRing A'
  π₀ : st.Oo
  hπ0 : algebraMap st.Oo A π₀ ≠ 0
  hπm : π₀ ∈ maximalIdeal st.Oo
  hπ0' : algebraMap st.Oo A' π₀ ≠ 0
  hdim : ringKrullDim (A ⧸ Ideal.span {algebraMap st.Oo A π₀}) = ringKrullDim (A' ⧸ Ideal.span {algebraMap st.Oo A' π₀})
  C : Type u
  [fC : Field C]
  [acC : IsAlgClosed C]
  [aKC : Algebra (FractionRing A) C]
  VC : ValuationSubring C
  hVA : ∀ x : A, algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x) ∈ VC
  hVm : ∀ x ∈ maximalIdeal A, VC.valuation (algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x)) < 1
  hsep : FractionFieldSeparableOfFinite A A'
  huniq : CentredEmbeddingsUnique A A' C VC
  s : ℕ
  ι : Fin s → Fin n
  hι : Function.Injective ι
  hιz : ∀ k, ι k ∈ st.C'_o.xs ∧ st.C'_o.coord (ι k) ∈ st.z
  α' : Fin s → ℕ
  hα' : ∀ l, 1 ≤ α' l
  hπ : Ideal.span {algebraMap st.Oo st.targetLocalRing π₀} = Ideal.span {∏ l, st.logCoord ι l ^ α' l}
  hrad : ∀ P ∈ (Ideal.span {π₀}).minimalPrimes, (P.map (algebraMap st.Oo st.targetLocalRing)).IsRadical
  hdist : ∀ l l', (Ideal.span {st.logCoord ι l}).comap (algebraMap st.Oo st.targetLocalRing) =
    (Ideal.span {st.logCoord ι l'}).comap (algebraMap st.Oo st.targetLocalRing) → l = l'

end

section

theorem isCompletionOf_localCompletion (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] : IsCompletionOf R (CohenStructureAndGRings.LocalCompletion R) where
  noeth := CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal R
  complete := inferInstance
  ff := Module.FaithfullyFlat.of_flat_of_isLocalHom
  maxl := AdicCompletion.maximalIdeal_eq_map.symm
  res := AdicCompletion.residueField_map_bijective R

noncomputable def localCompletionMap {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (f : R →+* R')
    [IsLocalHom f] : CohenStructureAndGRings.LocalCompletion R →+* CohenStructureAndGRings.LocalCompletion R' :=
  CohenStructureAndGRings.RegularityUnderCompletion.adicCompletionMap _ _ f (Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr (map_nonunit f x hx))

theorem localCompletionMap_algebraMap {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (f : R →+* R')
    [IsLocalHom f] (a : R) : localCompletionMap f (algebraMap R (CohenStructureAndGRings.LocalCompletion R) a) = algebraMap R' (CohenStructureAndGRings.LocalCompletion R') (f a) :=
  CohenStructureAndGRings.RegularityUnderCompletion.adicCompletionMap_algebraMap _ _ _ _ a

theorem isLocalHom_localCompletionMap {R R' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R']
    [IsLocalRing R'] [IsNoetherianRing R'] (f : R →+* R') [IsLocalHom f] : IsLocalHom (localCompletionMap f) := by
  refine ((IsLocalRing.local_hom_TFAE (localCompletionMap f)).out 1 3).mpr ?_
  have hc : (localCompletionMap f).comp (algebraMap R (CohenStructureAndGRings.LocalCompletion R)) = (algebraMap R' (CohenStructureAndGRings.LocalCompletion R')).comp f :=
    RingHom.ext fun a => localCompletionMap_algebraMap f a
  rw [AdicCompletion.maximalIdeal_eq_map (R := R), Ideal.map_map, hc, ← Ideal.map_map,
    AdicCompletion.maximalIdeal_eq_map (R := R')]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr (map_nonunit f x hx))

variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {C_o C_s : StrictLogChart p n S}

attribute [local instance] ChartDataAtCorrespondingCenters.ring ChartDataAtCorrespondingCenters.prime ChartDataAtCorrespondingCenters.zprime ChartDataAtCorrespondingCenters.reg ChartDataAtCorrespondingCenters.ringO ChartDataAtCorrespondingCenters.localO
  ChartDataAtCorrespondingCenters.noethO ChartDataAtCorrespondingCenters.ρ_local

noncomputable instance ChartDataAtCorrespondingCenters.instAlgebraLocalCompletionLocalCompletion (st : ChartDataAtCorrespondingCenters V C_o C_s) : Algebra (CohenStructureAndGRings.LocalCompletion st.Oo) (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) :=
  (localCompletionMap (algebraMap st.Oo st.targetLocalRing)).toAlgebra

noncomputable instance ChartDataAtCorrespondingCenters.instAlgebraLocalCompletionTargetLocalRing (st : ChartDataAtCorrespondingCenters V C_o C_s) : Algebra st.Oo (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) :=
  ((algebraMap st.targetLocalRing (CohenStructureAndGRings.LocalCompletion st.targetLocalRing)).comp (algebraMap st.Oo st.targetLocalRing)).toAlgebra

instance ChartDataAtCorrespondingCenters.instIsScalarTowerTargetLocalRing (st : ChartDataAtCorrespondingCenters V C_o C_s) : IsScalarTower st.Oo st.targetLocalRing (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance ChartDataAtCorrespondingCenters.instIsScalarTowerLocalCompletion (st : ChartDataAtCorrespondingCenters V C_o C_s) : IsScalarTower st.Oo (CohenStructureAndGRings.LocalCompletion st.Oo) (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) :=
  IsScalarTower.of_algebraMap_eq fun a => (localCompletionMap_algebraMap (algebraMap st.Oo st.targetLocalRing) a).symm

instance ChartDataAtCorrespondingCenters.instIsLocalHomLocalCompletion (st : ChartDataAtCorrespondingCenters V C_o C_s) : IsLocalHom (algebraMap (CohenStructureAndGRings.LocalCompletion st.Oo) (CohenStructureAndGRings.LocalCompletion st.targetLocalRing)) :=
  isLocalHom_localCompletionMap (algebraMap st.Oo st.targetLocalRing)

instance ChartDataAtCorrespondingCenters.instIsDomainLocalCompletion (st : ChartDataAtCorrespondingCenters V C_o C_s) : IsDomain (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) :=
  haveI : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion st.targetLocalRing) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.DerivationExtension.isRegularLocalRing_localCompletion st.targetLocalRing
  (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (CohenStructureAndGRings.LocalCompletion st.targetLocalRing)).1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
