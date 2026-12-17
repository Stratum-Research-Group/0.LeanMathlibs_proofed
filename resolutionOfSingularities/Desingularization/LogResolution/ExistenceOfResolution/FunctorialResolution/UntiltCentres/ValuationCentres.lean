import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ValuationCentres
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_valuation_of_local_domain (B D : Type u) [CommRing B] [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]
    [Algebra B D] (hinj : Function.Injective (algebraMap B D)) :
    ∃ w : Valuation B ℝ≥0, (∀ b, w b ≤ 1) ∧ (∀ b, w b = 0 ↔ b = 0) ∧
      ∀ b, w b < 1 ↔ algebraMap B D b ∈ IsLocalRing.maximalIdeal D := by
  obtain ⟨v, h1, h0, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.exists_valuation_centered_local D
  have hinj1 : Function.Injective (algebraMap D (FractionRing D)) :=
    IsFractionRing.injective D (FractionRing D)
  refine ⟨v.comap ((algebraMap D (FractionRing D)).comp (algebraMap B D)), fun b => h1 _,
    fun b => ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩, fun b => hm _⟩
  have h2 := h0 _ h
  exact hinj (hinj1 (by rw [map_zero, map_zero]; exact h2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_valuation_centre {A : Type u} [CommRing A] [IsNoetherianRing A] (P : Ideal A) (hP : P.IsPrime) :
    ∃ w : Valuation A ℝ≥0, (∀ a, w a ≤ 1) ∧ w.supp ∈ minimalPrimes A ∧ ∀ a, w a < 1 ↔ a ∈ P := by
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal A) ≤ P from bot_le)
  have hqp : q.IsPrime := hq.1.1
  have : IsDomain (A ⧸ q) := Ideal.Quotient.isDomain q
  have hP' : (P.map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hqP)
  have : IsNoetherianRing (Localization.AtPrime (P.map (Ideal.Quotient.mk q))) :=
    IsLocalization.isNoetherianRing (P.map (Ideal.Quotient.mk q)).primeCompl _ inferInstance
  have : IsDomain (Localization.AtPrime (P.map (Ideal.Quotient.mk q))) :=
    IsLocalization.isDomain_localization (P.map (Ideal.Quotient.mk q)).primeCompl_le_nonZeroDivisors
  have hinj2 : Function.Injective
      (algebraMap (A ⧸ q) (Localization.AtPrime (P.map (Ideal.Quotient.mk q)))) :=
    IsLocalization.injective _ (P.map (Ideal.Quotient.mk q)).primeCompl_le_nonZeroDivisors
  obtain ⟨w, h1, h0, hm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_valuation_of_local_domain (A ⧸ q) (Localization.AtPrime (P.map (Ideal.Quotient.mk q))) hinj2
  refine ⟨w.comap (Ideal.Quotient.mk q), fun a => h1 _, ?_, fun a => ?_⟩
  · have hs : (w.comap (Ideal.Quotient.mk q)).supp = q := by
      ext a
      rw [Valuation.mem_supp_iff, Valuation.comap_apply, h0]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hs]
    exact hq
  · rw [Valuation.comap_apply, hm,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ (P.map (Ideal.Quotient.mk q))]
    exact Ideal.mem_quotient_iff_mem hqP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isNowhereDense_of_inter_dense_eq_empty {X : Type u} [TopologicalSpace X] (Z D : Set X) (hZ : IsClosed Z) (hD : Dense D)
    (hZD : Z ∩ D = ∅) : IsNowhereDense Z := by
  rw [hZ.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨z, hzI, hzD⟩ := hD.inter_open_nonempty _ isOpen_interior ⟨x, hx⟩
  have hz : z ∈ Z ∩ D := ⟨interior_subset hzI, hzD⟩
  rw [hZD] at hz
  exact hz

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_spec_point_closed_to_generic_off {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (y : R.X) (Z : Set R.X) (hZc : IsClosed Z) (hZn : IsNowhereDense Z) :
    ∃ ρ' : Spec (CommRingCat.of O) ⟶ R.X, (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ'.base x = y) ∧
      ρ'.base (genericPoint (Spec (CommRingCat.of O))) ∉ Z := by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let U : R.X.affineOpens := ⟨W, hW⟩
  let P : PrimeSpectrum Γ(R.X, U) := hW.primeIdealOf ⟨y, hyW⟩
  have hy : U.2.fromSpec.base P = y := hW.fromSpec_primeIdealOf _
  have hfg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p Γ(R.X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_sections R U
  have : IsNoetherianRing Γ(R.X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isNoetherianRing_of_isFiniteTypeOverZMod hfg
  obtain ⟨w, hw, hmin, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_valuation_centre P.asIdeal P.2
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_ringHom_valuation_eq Vp hF1 hfg w hw
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec, fun x hx => ?_, ?_⟩
  · erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_comp_base_apply U φ x, ← hy]
    refine congrArg _ (PrimeSpectrum.ext (Ideal.ext fun a => ?_))
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp x hx (φ a)).trans (by rw [hφ, hc])
  · rw [genericPoint_eq_bot_of_affine]
    erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_comp_base_apply U φ]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_minimal_not_mem_of_isNowhereDense U _ ?_ Z hZc hZn
    convert hmin using 1
    ext a
    change φ a ∈ (⊥ : Ideal O) ↔ _
    rw [Ideal.mem_bot, Valuation.mem_supp_iff, ← hφ]
    exact ⟨fun h => by rw [h, map_zero], Vp.eq_zero _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ValuationCentres
