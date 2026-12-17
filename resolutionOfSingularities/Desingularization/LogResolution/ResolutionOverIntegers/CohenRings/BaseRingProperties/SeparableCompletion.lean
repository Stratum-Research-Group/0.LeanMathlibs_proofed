import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.DistinguishedEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.RegularityByGoingDown
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko]
  [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]

def CompletionIsSeparable (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ Ro Rs (sc : LogLiftChart ss Rs) (_ : JacobianData V b sc Co) (rd : ChartMapData so Ro sc), ChartMapProperties rd →
    ∀ [(quotientPrime (sc.twistedChart Co) sc.z).IsPrime] [IsDomain (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)))]
      (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra A₀ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)))],
      (∀ a : rd.R₁, ∃ a₀, algebraMap A₀ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z))) a₀ =
        algebraMap (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) _ (algebraMap _ _ (rd.ρ a))) →
      FractionFieldSeparableOfFinite A₀ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)))

theorem chartMapsAreRegularLocalIso_of_completionIsSeparable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
    {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    [FaithfulSMul ko Ko] {b : Bool} {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} (P : MatchedPair V b so ss) (po : so.HasCenters V)
    (hsep : b = true → CompletionIsSeparable V b so ss) : ChartMapsAreRegularLocalIso V b so ss := by
  classical
  intro Ro Rs sc jd rd rf
  have hb := so.b0.base
  have hpz : (p : sc.S') ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
  have hxz : sc.C'.monomial ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
  obtain ⟨-, -, hz, hreg, hrsp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.chartEquationQuotientIsRegularComplete (p := p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) n sc.S' sc.C' (sc.L.wπ * sc.L.Φ Co.g) sc.z hpz hxz
  have hz' : (quotientPrime (sc.twistedChart Co) sc.z).IsPrime := hz
  have hreg' : IsRegularLocalRing (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) := hreg
  have hle : rd.R₁ ≤ Ro := (hb.spec_iff.1 rf.mem).2.1
  obtain ⟨q, hq, hq1, -, hq2⟩ := hb.atPrime hle rf.mem
  obtain rfl : q = (quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ := Ideal.ext fun a => (hq1 a).trans (rf.hz a).symm
  letI : Algebra rd.R₁ Ro := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hq3 : IsLocalization.AtPrime Ro ((quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ) := hq2
  have hloc : IsLocalRing Ro := IsLocalization.AtPrime.isLocalRing Ro ((quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ)
  obtain ⟨n1, -, n3, n4⟩ := hb.chart rd.chart
  let O' := Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)
  have hu : ∀ y : ((quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ).primeCompl, IsUnit (((algebraMap _ O').comp rd.ρ) y) := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff O' (quotientPrime (sc.twistedChart Co) sc.z) _).2 y.2
  let ρz : Ro →+* O' := IsLocalization.lift hu
  have hρ : ∀ r, ρz (algebraMap rd.R₁ Ro r) = algebraMap _ O' (rd.ρ r) := IsLocalization.lift_eq hu
  have hρl : IsLocalHom ρz := by
    refine ((IsLocalRing.local_hom_TFAE ρz).out 1 3).2 ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal ((quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ) Ro, Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, RingHom.comp_apply, hρ]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff O' (quotientPrime (sc.twistedChart Co) sc.z) _).2 (Ideal.mem_comap.1 ha)
  have hπz : rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ quotientPrime (sc.twistedChart Co) sc.z :=
    (Ideal.span_singleton_le_iff_mem _).1 (rf.pi ▸ (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hxz))
  let ι : Fin sc.C'.xs.card → Fin n := sc.C'.xs.orderEmbOfFin rfl
  have hι : Function.Injective ι := (sc.C'.xs.orderEmbOfFin rfl).injective
  have hιr : ∀ l, l ∈ sc.C'.xs ↔ ∃ i, ι i = l := fun l => by
    rw [← Finset.mem_coe, ← sc.C'.xs.range_orderEmbOfFin rfl]; rfl
  have hx := hrsp _ ι hι fun i => ⟨(hιr _).2 ⟨i, rfl⟩, (sc.hz (sc.x' _) _ (sc.hx _).symm).2 (sc.small _ ((hιr _).2 ⟨i, rfl⟩))⟩
  have hprod : ∏ i, sc.C'.coord (ι i) ^ sc.C'.α (ι i) = sc.C'.monomial := by
    rw [← Finset.prod_image (s := Finset.univ) (g := ι) (f := fun l => sc.C'.coord l ^ sc.C'.α l) (fun a _ c _ h => hι h)]
    refine Finset.prod_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [sc.C'.α_zero l fun h => hl (by obtain ⟨i, rfl⟩ := (hιr l).1 h; simp), pow_zero]
  have hRW : Ro ∈ so.blowupModel := rd.sub rf.mem
  have hπm : algebraMap rd.R₁ Ro (Subalgebra.inclusion rd.le so.π) ∈ maximalIdeal Ro :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Ro ((quotientPrime (sc.twistedChart Co) sc.z).comap rd.ρ) _).2 (Ideal.mem_comap.2 hπz)
  obtain ⟨r1, r2, r3, x0, r4, r5, r6⟩ := isRegularLocalRing_of_goingDownOver so.ncompl so.rcompl rd.ρ (quotientPrime (sc.twistedChart Co) sc.z) ρz hρ _ hπz rf.ft rf.inj rf.down
    (fun i => algebraMap (ChartQuotient (sc.twistedChart Co)) O' (Ideal.Quotient.mk _ (sc.C'.coord (ι i)))) (fun i => sc.C'.α (ι i)) hx
    (fun i => sc.C'.α_pos _ ((hιr _).2 ⟨i, rfl⟩))
    (by
      have := congrArg (Ideal.map (algebraMap (ChartQuotient (sc.twistedChart Co)) O')) rf.pi
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at this
      rw [hρ, this]
      congr 2
      change algebraMap _ O' (Ideal.Quotient.mk _ sc.C'.monomial) = _
      rw [← hprod]; simp only [map_prod, map_pow])
    (by
      intro A₀ _ _ _ _ _ _ _ c hsq h0
      have := (hb.pt ⟨_, rd.chart, rf.mem⟩).2.2.2.2.2.2
      have hnn : ∀ c : ko, ¬ IsUnit c → algebraMap ko Ro c ∈ maximalIdeal Ro := fun c hc => by
        obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 ((hb.span_local (A := so.R) (S := {(so.π : Ko)})
          (x := algebraMap ko Ko c)).2 fun R hR => so.hFπ R ▸ so.nn R (so.hFX ▸ hR) c hc)
        have e : algebraMap ko Ro c = ⟨y, hle (rd.le y.2)⟩ * algebraMap rd.R₁ Ro (Subalgebra.inclusion rd.le so.π) :=
          Subtype.ext hy.symm
        rw [e]; exact Ideal.mul_mem_left _ _ hπm
      obtain ⟨ξ, hξ, hdom, alg, v1, v2⟩ := exists_isDistinguished_embedding_centered V hB hAC hF1 so.red so.red_surj so.red_ker hnn c _
        (map_nonunit (algebraMap Ro A₀) _ hπm) h0
      have hA : ∀ a : rd.R₁, ∃ a₀, algebraMap A₀ (CohenStructureAndGRings.LocalCompletion O') a₀ = algebraMap O' _ (algebraMap _ O' (rd.ρ a)) :=
        fun a => ⟨_, (hsq (algebraMap rd.R₁ Ro a)).trans (by rw [hρ])⟩
      refine ⟨UntiltField V ξ, inferInstance, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.isAlgClosed_untiltField V hξ hAC, alg,
        Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ, v1, v2, ?_, centredEmbeddingsUnique_completion_untiltField V hAC P.tilt jd rd rf (isCompletionOf_localCompletion O') hA (fun i hi => ?_) hπz hξ⟩
      · cases b with
        | true => exact @hsep rfl Ro Rs sc jd rd rf _ _ A₀ _ _ _ hA
        | false =>
          have : CharZero Ko := P.chr.2
          have : CharZero Ro := RingHom.charZero Ro.val.toRingHom
          have := c.ff
          have : CharZero A₀ := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective Ro A₀)
          have : CharZero (FractionRing A₀) := charZero_of_injective_algebraMap (IsFractionRing.injective A₀ _)
          have h : FractionFieldSeparableOfFinite A₀ (CohenStructureAndGRings.LocalCompletion O') := @fractionFieldSeparableOfFinite_of_charZero A₀ (CohenStructureAndGRings.LocalCompletion O') _ _ _ _ _ this
          exact @h
      · obtain ⟨l, rfl⟩ := (hιr i).1 hi
        exact (FaithfullyFlatRegularParameters.prime_of_isPartOfRegularSystemOfParameters _ hx l).ne_zero)
  refine ⟨hz', hloc, r1, ρz, _, ι, x0, fun a h => hρ a, hρl, r2, r3, hι, hιr, r4, r5, ?_⟩
  rw [po.pi Ro hRW]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.1 r6
  have hw' : (so.π : Ko) * ((w : Ro) : Ko) = ((∏ i, x0 i ^ sc.C'.α (ι i) : Ro) : Ko) := congrArg Subtype.val hw
  unfold spanIn
  rw [← hw', mul_comm]
  exact congrArg _ (Submodule.span_singleton_smul_eq (R := Ro) w.isUnit (so.π : Ko)).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
