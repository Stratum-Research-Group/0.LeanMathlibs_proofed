import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CoefficientInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.QuotientReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY]

theorem quotient_span_eq_of_isUnit {R : Subalgebra kb KY} {t : R} (hu : IsUnit t) (x y : R ⧸ Ideal.span {t}) : x = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.2 (by rw [Ideal.span_singleton_eq_top.2 hu]; trivial)

theorem exists_formallyUnramified_overlap_of_isUnit {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) (hu : IsUnit (⟨T, hT⟩ : R)) {r M : ℕ}
    (X : Fin r → KY) (θl θi : Fin M → KY) (hX : ∀ q, Sum.elim X θl q ∈ R) (hθ : ∀ m, θi m ∈ R) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E')
      (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧
        σ (algebraMap (IntegralCoordinateRing kb r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      ∀ m, ∃ a : R, (a : KY) = θi m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ :=
  ⟨IntegralCoordinateRing kb r M, inferInstance, inferInstance, inferInstance,
    MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun _ => 0),
    fun q => ⟨⟨_, hX q⟩, rfl, quotient_span_eq_of_isUnit hu _ _⟩, fun m => ⟨⟨_, hθ m⟩, rfl, ⟨0, quotient_span_eq_of_isUnit hu _ _⟩⟩⟩

theorem exists_formallyUnramified_powerSeries_lift_of_isUnit {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) (hu : IsUnit (⟨T, hT⟩ : R)) {r M : ℕ}
    (X : Fin r → KY) (θl : Fin M → KY) (hX : ∀ q, Sum.elim X θl q ∈ R) (p : LocalPresentation kb KY) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧
        tl (algebraMap (IntegralCoordinateRing kb r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : KY) = θl m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set KY) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e) := by
  have : Subsingleton (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) := ⟨quotient_span_eq_of_isUnit hu⟩
  exact ⟨IntegralCoordinateRing kb r M, inferInstance, inferInstance, inferInstance,
    MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun _ => 0),
    C (σ := Fin p.N) (R := IntegralCoordinateRing kb r M),
    fun q => ⟨⟨_, hX q⟩, rfl, Subsingleton.elim _ _⟩,
    fun m => ⟨⟨_, hX (Sum.inr m)⟩, rfl, ⟨0, Subsingleton.elim _ _⟩⟩,
    fun _ _ _ _ => MvPowerSeries.ext fun _ => Subsingleton.elim _ _⟩

theorem exists_formallyUnramified_overlap_of_factorization {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) {r M : ℕ} (X : Fin r → KY) (θl θi : Fin M → KY)
    {E₁ E₂ L : Type u} [CommRing E₁] [CommRing E₂] [CommRing L] (P2 : IntegralCoordinateRing kb r M →+* E₂) (j : E₁ →+* L)
    (ovl : E₂ →+* L) (ut : L →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (u₁ : E₁ →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)})
    (u₂ : E₂ →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (h1 : ut.comp j = u₁) (h2 : ut.comp ovl = u₂)
    (hunr : (ovl.comp P2).FormallyUnramified)
    (hX : ∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧ u₂ (P2 (MvPolynomial.X q)) = Ideal.Quotient.mk _ a)
    (θv : Fin M → E₁) (hθ : ∀ m, ∃ a : R, (a : KY) = θi m ∧ Ideal.Quotient.mk _ a = u₁ (θv m)) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E')
      (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧
        σ (algebraMap (IntegralCoordinateRing kb r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      ∀ m, ∃ a : R, (a : KY) = θi m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ := by
  let _ := (ovl.comp P2).toAlgebra
  refine ⟨L, inferInstance, inferInstance, hunr, ut, fun q => ?_, fun m => ?_⟩
  · obtain ⟨a, ha, h⟩ := hX q
    exact ⟨a, ha, by rw [← h, ← h2]; rfl⟩
  · obtain ⟨a, ha, h⟩ := hθ m
    exact ⟨a, ha, ⟨j (θv m), by rw [h, ← h1]; rfl⟩⟩

noncomputable def expansionModMonomial {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) (p : LocalPresentation kb KY)
    (hpT : p.τ T = MvPowerSeries.C T) (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set KY) (p.τ f)) :
    R ⧸ Ideal.span {(⟨T, hT⟩ : R)} →+* MvPowerSeries (Fin p.N) (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) :=
  Ideal.Quotient.lift _ ((MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}))).comp
    (ExpansionRestriction.expansionRestrictHom R p.τ hpR)) (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have hq : ExpansionRestriction.expansionRestrictHom R p.τ hpR (⟨T, hT⟩ : R) = MvPowerSeries.C (⟨T, hT⟩ : R) :=
        ExpansionRestriction.eq_of_map_val_eq R (by rw [ExpansionRestriction.map_val_expansionRestrictHom, map_C]; exact hpT)
      rw [RingHom.comp_apply, map_mul, hq, map_mul, map_C,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, mul_zero])

theorem redMap_mk {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) (p : LocalPresentation kb KY)
    (hpT : p.τ T = MvPowerSeries.C T) (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set KY) (p.τ f)) (a : R)
    (ha : HasCoeffsIn (R : Set KY) (p.τ a)) :
    expansionModMonomial hT p hpT hpR (Ideal.Quotient.mk _ a) = reductionModT R ⟨T, hT⟩ (p.τ a) ha := by
  rw [expansionModMonomial, Ideal.Quotient.lift_mk]
  ext d
  rfl

theorem expansionModMonomial_eq_map_of_le {A R : Subalgebra kb KY} (hAR : A ≤ R) {T : KY} (hA : T ∈ A) (hR : T ∈ R) (p : LocalPresentation kb KY)
    (hpT : p.τ T = MvPowerSeries.C T) (hpA : ∀ f ∈ A, HasCoeffsIn (A : Set KY) (p.τ f))
    (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set KY) (p.τ f)) {E₁ : Type u} [CommRing E₁]
    (u₀ : E₁ →+* A ⧸ Ideal.span {(⟨T, hA⟩ : A)}) (Ψ : E₁ →+* MvPowerSeries (Fin p.N) E₁)
    (hΨ : ∀ (a : A) (e : E₁) (ha : HasCoeffsIn (A : Set KY) (p.τ a)), Ideal.Quotient.mk _ a = u₀ e →
      reductionModT A ⟨T, hA⟩ (p.τ a) ha = MvPowerSeries.map u₀ (Ψ e))
    (u₁ : E₁ →+* R ⧸ Ideal.span {(⟨T, hR⟩ : R)})
    (hu : u₁ = (ExistsInputOfAtlas.quotientSpanMapOfLE hAR T hA hR).toRingHom.comp u₀) (e : E₁) :
    expansionModMonomial hR p hpT hpR (u₁ e) = MvPowerSeries.map u₁ (Ψ e) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u₁ e)
  rw [← ha, redMap_mk hR p hpT hpR a (hpR a a.2), hu]
  exact ExistsInputOfAtlas.reductionModT_comp_quotientMap_of_le hAR T hA hR p hpT hpA hpR u₀ Ψ hΨ a e (hpR a a.2) (by rw [ha, hu])

theorem exists_formallyUnramified_powerSeries_lift_of_overlap (hPowerSeriesLifting : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.PowerSeriesMapExtendsToLocalization.{u}) {R : Subalgebra kb KY} {T : KY} (hT : T ∈ R) {r M : ℕ} (X : Fin r → KY)
    (θl : Fin M → KY) (p : LocalPresentation kb KY) (hpT : p.τ T = MvPowerSeries.C T)
    (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set KY) (p.τ f)) {E₁ E₂ : Type u} [CommRing E₁] [CommRing E₂]
    (P2 : IntegralCoordinateRing kb r M →+* E₂) (u₁ : E₁ →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)})
    (u₂ : E₂ →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)})
    (ovl : E₂ →+* Localization ((IsUnit.submonoid (R ⧸ Ideal.span {(⟨T, hT⟩ : R)})).comap u₁))
    (ut : Localization ((IsUnit.submonoid (R ⧸ Ideal.span {(⟨T, hT⟩ : R)})).comap u₁) →+*
      R ⧸ Ideal.span {(⟨T, hT⟩ : R)})
    (h1 : ut.comp (algebraMap _ _) = u₁) (h2 : ut.comp ovl = u₂) (hunr : (ovl.comp P2).FormallyUnramified)
    (Ψ : E₁ →+* MvPowerSeries (Fin p.N) E₁) (hcc : ∀ e, constantCoeff (Ψ e) = e)
    (hΨ : ∀ e, expansionModMonomial hT p hpT hpR (u₁ e) = MvPowerSeries.map u₁ (Ψ e))
    (hX : ∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧ u₂ (P2 (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim X θl q ∧
        tl (algebraMap (IntegralCoordinateRing kb r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : KY) = θl m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set KY) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e) := by
  obtain ⟨Ψ', -, hΨ'⟩ := hPowerSeriesLifting E₁ (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) p.N u₁ Ψ ut h1 hcc
  have hD := hΨ' (expansionModMonomial hT p hpT hpR) hΨ
  let _ := (ovl.comp P2).toAlgebra
  have hu2 : ∀ x, ut (ovl x) = u₂ x := fun x => RingHom.congr_fun h2 x
  refine ⟨_, inferInstance, inferInstance, hunr, ut, Ψ', fun q => ?_, fun m => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hX q
    exact ⟨a, ha, by change ut (ovl (P2 (MvPolynomial.X q))) = _; rw [hu2]; exact h⟩
  · obtain ⟨a, ha, h⟩ := hX (Sum.inr m)
    exact ⟨a, ha, ⟨ovl (P2 (MvPolynomial.X (Sum.inr m))), by rw [hu2]; exact h⟩⟩
  · intro a e ha hae
    rw [← redMap_mk hT p hpT hpR a ha, hae]
    exact hD e

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
