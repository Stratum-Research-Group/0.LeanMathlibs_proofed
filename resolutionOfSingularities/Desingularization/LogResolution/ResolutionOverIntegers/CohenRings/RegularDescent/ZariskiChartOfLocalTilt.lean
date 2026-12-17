import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NormalAffineChartOfBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictLogChartWithCofactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictChartFromLocalTilt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace LogChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing

section
variable {p n : ℕ} {S : Type u} [CommRing S]

theorem span_definingEquation_eq_span_natCast (C : StrictLogChart p n S) (hg : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.g = 0) :
    Ideal.span {C.definingEquation p} = Ideal.span {(p : S)} := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hg)
  have hx : C.monomial ∈ (⊥ : Ideal S).jacobson :=
    @IsAdicComplete.le_jacobson_bot S _ C.completionIdeal (LogLiftAtBoundaryPoint.isAdicComplete_completionIdeal C) C.monomial
      (show C.monomial ∈ C.completionIdeal from Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hu : IsUnit (C.monomial * a + 1) := Ideal.mem_jacobson_bot.1 hx a
  have hFF : C.definingEquation p = (p : S) - C.monomial * C.g := rfl
  have hp : (p : S) = C.definingEquation p * (C.monomial * a + 1) := by linear_combination -hFF - C.monomial * ha
  rw [hp, Ideal.span_singleton_mul_right_unit hu]

noncomputable def withCofactorZero (C : StrictLogChart p n S) : StrictLogChart p n S := { C with g := 0 }

theorem span_definingEquation_withCofactorZero (C : StrictLogChart p n S) (hg : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.g = 0) :
    Ideal.span {C.definingEquation p} = Ideal.span {(withCofactorZero C).definingEquation p} := by
  rw [span_definingEquation_eq_span_natCast C hg]
  congr 1
  show {(p : S)} = {(p : S) - C.monomial * 0}
  rw [mul_zero, sub_zero]

noncomputable def chartOfAffineWithCofactorZero (C : StrictLogChart p n S) {R : Type u} [CommRing R] {I : Ideal R} (E : ChartOfAffine C R I)
    (hg : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.g = 0) : ChartOfAffine (withCofactorZero C) R I where
  ι := (Ideal.quotEquivOfEq (span_definingEquation_withCofactorZero C hg)).toRingHom.comp E.ι
  hπ := by
    rw [← Ideal.map_map, E.hπ, Ideal.map_span, Set.image_singleton]
    show Ideal.span {Ideal.quotEquivOfEq (span_definingEquation_withCofactorZero C hg) (Ideal.Quotient.mk _ C.monomial)} = _
    rw [Ideal.quotEquivOfEq_mk]
    rfl
  modπ := fun m => by
    refine ⟨fun s => ?_, fun r ⟨y, hy⟩ => (E.modπ m).2 r ⟨y, ?_⟩⟩
    · obtain ⟨r, y, h⟩ := (E.modπ m).1 s
      refine ⟨r, y, ?_⟩
      have h2 := congrArg (Ideal.quotEquivOfEq (span_definingEquation_withCofactorZero C hg)) h
      rw [map_sub, Ideal.quotEquivOfEq_mk, Ideal.quotEquivOfEq_mk] at h2
      exact h2
    · apply (Ideal.quotEquivOfEq (span_definingEquation_withCofactorZero C hg)).injective
      rw [Ideal.quotEquivOfEq_mk]
      exact hy

theorem chartOfAffineWithCofactorZero_toQuotient (C : StrictLogChart p n S) {R : Type u} [CommRing R] {I : Ideal R} (E : ChartOfAffine C R I)
    (hg : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.g = 0) (r : R) (s : S) (h : E.ι r = Ideal.Quotient.mk _ s) :
    (chartOfAffineWithCofactorZero C E hg).ι r = Ideal.Quotient.mk _ s := by
  show Ideal.quotEquivOfEq (span_definingEquation_withCofactorZero C hg) (E.ι r) = _
  rw [h, Ideal.quotEquivOfEq_mk]

end

theorem exists_lift_of_frobeniusLiftBase {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) :
    ∃ f : Λ →+* c.S, ∀ a : Λ, Ideal.Quotient.mk _ (f a) = c.fch.ι (algebraMap Λ c.A a) := by
  classical
  have hFE : FormalEtaleLiftExists.{u} p := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting p Fact.out)
  let φ0 : Λ →+* c.S ⧸ Ideal.span {c.C.definingEquation p} := c.fch.ι.comp (algebraMap Λ c.A)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (φ0 (Fin.append s t i))
  obtain ⟨f, hf, -⟩ := hFE Λ (e + m) (Fin.append s t) (isPBasisPair_append_of_frobeniusLiftBase hB) c.S c.C.completionIdeal _ (LogLiftAtBoundaryPoint.formalEtaleTarget_completionIdeal_definingEquation c.C) φ0 a ha
  exact ⟨f, fun x => RingHom.congr_fun hf x⟩

theorem exists_zariskiChart_of_logChartExistsOverBase {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    {j : ℕ} (F : EquivariantBoundaryVariety k K j) [Fact F.p.Prime] (hFL : FlatPAdicLiftExists.{u} F.p) (hRing : LogChartExistsOverBase F.p k) (hnn : NonUnitsMemBoundaryIdeal F)
    {W U : PointSpace k K} {R : Subalgebra k K} (hW : F.IsBlowupModel W) (hU : IsOpenSubspace U W) (hRU : R ∈ U)
    (hs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (h1 : (1 : K) ∉ pullback F.X F.π R) :
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U, R ∈ spec c.A ∧ ((F.p : K) = 0 → c.C.g = 0) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.xA l : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩) := by
  obtain ⟨A, n, xs, α, tA, g, Rb, _, _, _, tb, eb, hchart, hsub, hRA, hxs, hpos, hzero, hpg, hreg, hpi, htb, heb, hg0,
    hloc, hmemR, hmm, hli⟩ := exists_isNormalAffineChart_of_isBlowupModel hRing F rfl hnn hW hU hRU hs h1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hchart.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨S, _, C, E, hCxs, hCα, hι, hg⟩ := HomogeneousChartData.exists_strictLogChart_with_cofactor_of_isSMulRegular F.p hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian xs hxs α hpos
    hzero tA g hpg hreg tb htb eb heb
  subst hCxs hCα
  by_cases hp0 : (F.p : K) = 0
  · have hgz : Ideal.Quotient.mk (Ideal.span {C.definingEquation F.p}) C.g = 0 := by rw [← hg, hg0 hp0, map_zero]
    let c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U :=
      { n := n
        S := S
        C := withCofactorZero C
        A := A
        chart := hchart
        sub := hsub
        xA := tA
        fch := chartOfAffineWithCofactorZero C E hgz
        hx := fun i => chartOfAffineWithCofactorZero_toQuotient C E hgz _ _ (hι i)
        pi := fun R' hR' => hpi R' hR' }
    exact ⟨c, hRA, fun _ => rfl, hloc, hmemR, hmm, hli⟩
  · let c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U :=
      { n := n
        S := S
        C := C
        A := A
        chart := hchart
        sub := hsub
        xA := tA
        fch := E
        hx := fun i => hι i
        pi := fun R' hR' => hpi R' hR' }
    exact ⟨c, hRA, fun h => absurd h hp0, hloc, hmemR, hmm, hli⟩

theorem existsZariskiChartWithRegularLogCoords_of_localTiltExists {k : Type u} [CommRing k]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : ∀ _ : IsLocalRing k, LocalTiltExists k)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsZariskiChartWithRegularLogCoordsOfFaithful k := by
  intro K _ _ _ j F W U R _ hbase _ hnn hW hU hRU hs h1
  rcases hbase with ⟨hloc, κ, _, _, red, e, m, s, t, φ, hB⟩ | ⟨hF, hp0k, e, s, hsb⟩
  · haveI : IsNoetherianRing k := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
    obtain ⟨c, hRc, hg, hLTc⟩ := exists_zariskiChart_of_logChartExistsOverBase F (hFL F.p) (logChartExistsOverBase_of_frobeniusLiftBase hB (hLocalTilt hloc) (hK2 F.p) (hN F.p)) hnn hW hU hRU hs h1
    exact ⟨c, hRc, fun _ => exists_lift_of_frobeniusLiftBase hB c, hg, hLTc⟩
  · letI : Field k := hF.toField
    haveI : CharP k F.p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0k
    have hk : (frobenius k F.p).Finite := MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing F.p s hsb
    obtain ⟨c, hRc, hg, hLTc⟩ := exists_zariskiChart_of_logChartExistsOverBase F (hFL F.p) (logChartExistsOverBase_of_field hk (hK2 F.p) (hN F.p)) hnn hW hU hRU hs h1
    have hpK : (F.p : K) = 0 := by rw [← map_natCast (algebraMap k K), hp0k, map_zero]
    exact ⟨c, hRc, fun h => absurd hpK h, hg, hLTc⟩

end LogChart
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
