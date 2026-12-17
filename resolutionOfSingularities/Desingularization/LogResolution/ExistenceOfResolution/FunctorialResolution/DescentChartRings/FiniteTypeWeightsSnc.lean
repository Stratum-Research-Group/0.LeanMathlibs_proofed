import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Domains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.FiniteType
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ParameterWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncAtPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncOnAffines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.FiniteTypeWeightsSnc
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.parameter_ne_zero_of_prime_mem_span {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A]
    (hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A)) (T' w : A) (r0 : ℕ) (hr : 1 ≤ r0)
    (hp : ((p : ℕ) : A) ∈ Ideal.span {T' ^ r0 * w}) : T' ≠ 0 := by
  intro h
  rw [h, zero_pow (by omega), zero_mul, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at hp
  have h2 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A 0 := by
    rw [map_natCast, hp, map_zero]
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hinj h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.chartRings_of_finiteType_weights_snc {p : ℕ} [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartFiniteType.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartParameterWeights.{u} p)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncOnAffines.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.ExistsGoodGradedChart.{u} p := by
  intro Tr κ δ E X hX y
  have hX' := hX
  obtain ⟨hRules, -, ⟨hD, -⟩, -⟩ := hX'
  obtain ⟨-, hκ, hr0, hExpo, hUp, -, -, -, hgY, -, -, -, -⟩ := hD
  have hreg := (hR Tr hRules κ X.D.Er X.D.U hκ hr0 hExpo hUp).2.1
  have hdom : ∀ z : X.D.U.Ifff.subscheme, IsDomain (X.D.U.Ifff.subscheme.presheaf.stalk z) := fun z => by
    haveI := hreg z; exact _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  haveI : ∀ z : X.D.U.Ifff.subscheme, _root_.IsReduced (X.D.U.Ifff.subscheme.presheaf.stalk z) := fun z => by
    haveI := hdom z; infer_instance
  haveI : IsReduced X.D.U.Ifff.subscheme := isReduced_of_isReduced_stalk _
  obtain ⟨U0, hU0, hy0⟩ := hgY.1 y
  obtain ⟨alg0, hft0, -⟩ := hF hR Tr κ δ E X hX U0
  letI := alg0
  haveI : IsNoetherianRing Γ(X.D.U.Ifff.subscheme, U0.1) :=
    Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _
  obtain ⟨hint, hgm⟩ := hgY.2.2.1 U0 hU0
  haveI := hgm
  letI := X.D.U.Ifff.subscheme.presheaf.algebra_section_stalk (⟨y, hy0⟩ : U0.1)
  haveI hloc := U0.2.isLocalization_stalk ⟨y, hy0⟩
  set Q := (U0.2.primeIdealOf ⟨y, hy0⟩).asIdeal with hQdef
  have hQ : ∀ a b : Γ(X.D.U.Ifff.subscheme, U0.1), a * b = 0 → ∃ t ∉ Q, t * a = 0 ∨ t * b = 0 := by
    intro a b hab
    have h1 : algebraMap Γ(X.D.U.Ifff.subscheme, U0.1) (X.D.U.Ifff.subscheme.presheaf.stalk y) a *
        algebraMap Γ(X.D.U.Ifff.subscheme, U0.1) (X.D.U.Ifff.subscheme.presheaf.stalk y) b = 0 := by
      rw [← map_mul, hab, map_zero]
    haveI := hdom y
    rcases mul_eq_zero.1 h1 with h | h
    · obtain ⟨⟨t, ht⟩, hta⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ a).1 h
      exact ⟨t, ht, Or.inl hta⟩
    · obtain ⟨⟨t, ht⟩, htb⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ b).1 h
      exact ⟨t, ht, Or.inr htb⟩
  obtain ⟨l, s, hs, hsQ, hsab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_homogeneous_not_mem_annihilating_zero_divisors (X.D.gY.wt U0) hint Q hQ
  have hsSt : X.D.U.Ifff.subscheme.affineBasicOpen s ∈ X.D.gY.St := hgY.2.2.2.2 U0 hU0 l s hs
  have hyU : y ∈ (X.D.U.Ifff.subscheme.affineBasicOpen s).1 := by
    show y ∈ X.D.U.Ifff.subscheme.basicOpen s
    rw [Scheme.mem_basicOpen _ _ _ hy0]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q s).2 hsQ
  haveI : IsLocalization.Away s Γ(X.D.U.Ifff.subscheme, X.D.U.Ifff.subscheme.basicOpen s) :=
    U0.2.isLocalization_basicOpen s
  have hUdom : IsDomain Γ(X.D.U.Ifff.subscheme, X.D.U.Ifff.subscheme.basicOpen s) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isDomain_of_isLocalization_away s ?_ hsab
    rintro ⟨n, hn⟩
    exact hsQ (Ideal.IsPrime.mem_of_pow_mem inferInstance n (hn ▸ Q.zero_mem))
  refine ⟨X.D.U.Ifff.subscheme.affineBasicOpen s, hsSt, hyU, ?_⟩
  set U := X.D.U.Ifff.subscheme.affineBasicOpen s with hUdef
  obtain ⟨alg, hft, hinj⟩ := hF hR Tr κ δ E X hX U
  refine ⟨alg, ?_⟩
  have hinj' := hinj hUdom
  obtain ⟨hint', hgm'⟩ := hgY.2.2.1 U hsSt
  have hr : 1 ≤ κ.r0 := hr0 ▸ X.D.Er.r0_pos
  let g : Γ(X.D.Er.EE, ⊤) →+* Γ(X.D.U.Ifff.subscheme, U.1) :=
    (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.Hom.appTop (X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι)).hom
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 = g X.D.Er.T' := rfl
  have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1 = g X.D.Er.w := rfl
  have hpmem : ((p : ℕ) : Γ(X.D.U.Ifff.subscheme, U.1)) ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 X.D.Er.p_mem
    refine Ideal.mem_span_singleton'.2 ⟨g c, ?_⟩
    rw [hT, hw, ← hr0, ← map_pow, ← map_mul, ← map_mul, hc, map_natCast]
  have hsnc := hS hR Tr κ δ E X hX U
  refine ⟨hUdom, hinj', hft, ?_, hint', hgm', hr, (hW Tr κ δ E X hX U hsSt).1,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.parameter_ne_zero_of_prime_mem_span hinj' _ _ κ.r0 hr hpmem, ?_, (hW Tr κ δ E X hX U hsSt).2, hpmem, fun P hP => hsnc P hP⟩
  · haveI : IsDomain Γ(X.D.U.Ifff.subscheme, U.1) := hUdom
    refine IsIntegrallyClosed.of_localization_maximal (fun P _ hPm => ?_)
    haveI := (hsnc P hPm.isPrime).1
    exact _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  · show IsUnit (g X.D.Er.w)
    exact X.D.Er.w_unit.map g

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.FiniteTypeWeightsSnc
