import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceLocalizationAwayEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialUniquenessAndUnitFace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace MonomialFaceCharts

theorem map_unit_zpow {S B : Type*} [CommRing S] [CommRing B] (g : S →+* B) {x : S} (hx : IsUnit x) {y : B} (hy : IsUnit y)
    (hxy : g x = y) (n : ℤ) : g ((hx.unit ^ n : Sˣ) : S) = ((hy.unit ^ n : Bˣ) : B) := by
  have h : Units.map (g : S →* B) hx.unit = hy.unit :=
    Units.ext (by rw [Units.coe_map, IsUnit.unit_spec, IsUnit.unit_spec]; exact hxy)
  rw [← h, ← map_zpow, Units.coe_map]
  rfl

section
variable {r rb f : ℕ} (k : Type) [CommRing k] (c : ℕ) (Q : AddSubmonoid (Fin r → ℤ))
  (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (γ : (Fin r → ℤ) →+ (Fin f → ℤ))
  (hbij : Function.Bijective (fun x => (pb x, γ x)))
  (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b)

include hbij hker in
theorem exists_toricPolynomialRing_hom_of_isUnit {B : Type*} [CommRing B] (φb : ImageToricPolynomialRing k c Q pb (f := f) →+* B)
    (hu : ∀ i : Fin f, IsUnit (φb (MvPolynomial.X (Fin.castAdd c i)))) :
    ∃ ψ : ToricPolynomialRing k Q c →+* B, (∀ q : Q, ψ (toricMonomial k Q c q) = φb (toricMonomial k (imageMonoid Q pb) (f + c) (toImageMonoid Q pb q)) *
        ∏ i, (((hu i).unit ^ (γ q i) : Bˣ) : B)) ∧ (∀ j, ψ (MvPolynomial.X j) = φb (MvPolynomial.X (Fin.natAdd f j))) ∧
      (φb.Flat → ψ.Flat) ∧ (φb.FormallyEtale → ψ.FormallyEtale) := by
  have hxu : IsUnit (φb (unitCoordinatesProd k c Q pb (f := f))) := by
    refine ⟨∏ i, (hu i).unit, ?_⟩
    rw [Units.coe_prod, unitCoordinatesProd, map_prod]
    exact Finset.prod_congr rfl (fun i _ => IsUnit.unit_spec _)
  let φL : AwayUnitCoordinates k c Q pb (f := f) →+* B :=
    IsLocalization.lift (M := Submonoid.powers (unitCoordinatesProd k c Q pb (f := f))) (g := φb) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact hxu.pow n)
  have hφL : ∀ z, φL (algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) z) = φb z := fun z => IsLocalization.lift_eq _ _
  have hU : ∀ v : Fin f → ℤ, φL (unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd v) : AwayUnitCoordinates k c Q pb (f := f)) =
      ∏ i, (((hu i).unit ^ (v i) : Bˣ) : B) := by
    intro v
    show φL ((∏ i, unitCoordinate k c Q pb i ^ (v i) : (AwayUnitCoordinates k c Q pb (f := f))ˣ) : AwayUnitCoordinates k c Q pb (f := f)) = _
    rw [Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact map_unit_zpow φL (isUnit_algebraMap_X k c Q pb i) (hu i) (hφL _) (v i)
  refine ⟨φL.comp (toAwayHom k c Q pb γ), fun q => ?_, fun j => ?_, fun hfl => ?_, fun hfe => ?_⟩
  · rw [RingHom.comp_apply, toAwayHom_toricMonomial, monomialToAway_apply, map_mul, hφL, hU]
  · rw [RingHom.comp_apply, toAwayHom_X, hφL]
  · have hth : (toAwayHom k c Q pb γ).Flat := by
      letI := (toAwayHom k c Q pb γ).toAlgebra
      haveI := isLocalization_toAwayHom k c Q pb γ hbij hker
      exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (AwayUnitCoordinates k c Q pb (f := f)) (faceMonomials k c Q pb))
    have h2 : φL.Flat := by
      letI : Algebra (ImageToricPolynomialRing k c Q pb (f := f)) B := φb.toAlgebra
      letI : Algebra (AwayUnitCoordinates k c Q pb (f := f)) B := φL.toAlgebra
      haveI : IsScalarTower (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) B :=
        IsScalarTower.of_algebraMap_eq (fun z => (hφL z).symm)
      haveI : Module.Flat (ImageToricPolynomialRing k c Q pb (f := f)) B := hfl
      haveI : IsLocalizedModule (Submonoid.powers (unitCoordinatesProd k c Q pb (f := f))) (LinearMap.id : B →ₗ[ImageToricPolynomialRing k c Q pb (f := f)] B) :=
        isLocalizedModule_id (S := Submonoid.powers (unitCoordinatesProd k c Q pb (f := f))) (M := B) (AwayUnitCoordinates k c Q pb (f := f))
      exact Module.Flat.of_isLocalizedModule (AwayUnitCoordinates k c Q pb (f := f)) (Submonoid.powers (unitCoordinatesProd k c Q pb (f := f)))
        (LinearMap.id : B →ₗ[ImageToricPolynomialRing k c Q pb (f := f)] B)
    exact RingHom.Flat.comp hth h2
  · have hth : (toAwayHom k c Q pb γ).FormallyEtale := by
      letI := (toAwayHom k c Q pb γ).toAlgebra
      haveI := isLocalization_toAwayHom k c Q pb γ hbij hker
      exact RingHom.formallyEtale_algebraMap.mpr
        (Algebra.FormallyEtale.of_isLocalization (faceMonomials k c Q pb) (Rₘ := AwayUnitCoordinates k c Q pb (f := f)))
    have h2 : φL.FormallyEtale := by
      letI : Algebra (ImageToricPolynomialRing k c Q pb (f := f)) B := φb.toAlgebra
      letI : Algebra (AwayUnitCoordinates k c Q pb (f := f)) B := φL.toAlgebra
      haveI : IsScalarTower (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) B :=
        IsScalarTower.of_algebraMap_eq (fun z => (hφL z).symm)
      haveI : Algebra.FormallyEtale (ImageToricPolynomialRing k c Q pb (f := f)) B := hfe
      haveI : Algebra.FormallyUnramified (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) :=
        Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (unitCoordinatesProd k c Q pb (f := f)))
      exact Algebra.FormallyEtale.of_restrictScalars (R := ImageToricPolynomialRing k c Q pb (f := f))
    exact RingHom.FormallyEtale.comp hth h2
end

section
universe w

noncomputable def chartMonomialHom {p r rb f c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (pb : (Fin r → ℤ) →+ (Fin rb → ℤ))
    (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) {S : Type w} [CommRing S] (Tb : ToricChart p (Q.map pb) (f + c) S) (u : Fin f → S)
    (hu : ∀ i, IsUnit (u i)) : Multiplicative Q →* S where
  toFun q := Tb.χ (Multiplicative.ofAdd (toImageMonoid Q pb q.toAdd)) * ∏ i, (((hu i).unit ^ (γ q.toAdd i) : Sˣ) : S)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, map_add, AddSubmonoid.coe_add, ofAdd_add, map_mul, Pi.add_apply, zpow_add, Units.val_mul,
      Finset.prod_mul_distrib]
    ring

theorem exists_isToricPolynomialCompatible_quotient {p r rb f c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (pb : (Fin r → ℤ) →+ (Fin rb → ℤ))
    (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (hbij : Function.Bijective (fun x => (pb x, γ x)))
    (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b)
    {S : Type w} [CommRing S] (Tb : ToricChart p (Q.map pb) (f + c) S) (u : Fin f → S) (hu : ∀ i, IsUnit (u i))
    (hTy : ∀ i, Tb.y (Fin.castAdd c i) = u i) (N : ℕ)
    (φb : ToricPolynomialRing (ZMod N) (Q.map pb) (f + c) →+* S ⧸ Ideal.span {(N : S)})
    (hc : IsToricPolynomialCompatible (Q.map pb) (f + c) N Tb.χ Tb.y φb) :
    ∃ ψ : ToricPolynomialRing (ZMod N) Q c →+* S ⧸ Ideal.span {(N : S)},
      IsToricPolynomialCompatible Q c N (chartMonomialHom pb γ Tb u hu) (fun j => Tb.y (Fin.natAdd f j)) ψ ∧ (φb.Flat → ψ.Flat) ∧
        (φb.FormallyEtale → ψ.FormallyEtale) := by
  have hu' : ∀ i, IsUnit (φb (MvPolynomial.X (Fin.castAdd c i))) := fun i => by
    rw [hc.2, hTy]; exact (hu i).map _
  obtain ⟨ψ, hq, hX, hF, hE⟩ := exists_toricPolynomialRing_hom_of_isUnit (ZMod N) c Q pb γ hbij hker φb hu'
  refine ⟨ψ, ⟨fun q => ?_, fun j => ?_⟩, hF, hE⟩
  · rw [hq, hc.1]
    show _ = Ideal.Quotient.mk _ (Tb.χ (Multiplicative.ofAdd (toImageMonoid Q pb q)) * ∏ i, (((hu i).unit ^ (γ q i) : Sˣ) : S))
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (map_unit_zpow _ (hu i) (hu' i) (by rw [hc.2, hTy]) _).symm
  · rw [hX, hc.2]

theorem toricChartOfUnitFaceQuotient : ToricChartCriterion.ToricChartOfUnitFaceQuotient.{w} := by
  intro p _ r rb f c Q pb γ α S _ Tb u hu hQ hα hbij hker hTα hTy
  obtain ⟨v, hv⟩ : ∃ v : Sˣ, v = ∏ i, (hu i).unit ^ (γ α i) := ⟨_, rfl⟩
  have hqα : toImageMonoid Q pb ⟨α, hα.1⟩ = Tb.α := Subtype.ext (by show pb α = _; rw [hTα])
  have hχα : chartMonomialHom pb γ Tb u hu (Multiplicative.ofAdd ⟨α, hα.1⟩) = Tb.χ (Multiplicative.ofAdd Tb.α) * (v : S) := by
    show Tb.χ (Multiplicative.ofAdd (toImageMonoid Q pb ⟨α, hα.1⟩)) * ∏ i, (((hu i).unit ^ (γ α i) : Sˣ) : S) = _
    rw [hqα, hv, Units.coe_prod]
  refine ⟨{
      toric := hQ
      χ := chartMonomialHom pb γ Tb u hu
      y := fun j => Tb.y (Fin.natAdd f j)
      noeth := Tb.noeth
      ptf := Tb.ptf
      complete := Tb.complete
      ffin := Tb.ffin
      flat1 := ?_
      fe := ?_
      α := ⟨α, hα.1⟩
      αint := hα
      g := ((v⁻¹ : Sˣ) : S) * Tb.g
      isAdicComplete_span_p_interiorCharacter := ?_ }, rfl, fun q => rfl, fun j => rfl, ?_⟩
  · obtain ⟨φb, hc, hfl⟩ := Tb.flat1
    obtain ⟨ψ, hc', h1, -⟩ := exists_isToricPolynomialCompatible_quotient pb γ hbij hker Tb u hu hTy p φb hc
    exact ⟨ψ, hc', h1 hfl⟩
  · intro n hn
    obtain ⟨φb, hc, hfe⟩ := Tb.fe n hn
    obtain ⟨ψ, hc', -, h2⟩ := exists_isToricPolynomialCompatible_quotient pb γ hbij hker Tb u hu hTy (p ^ n) φb hc
    exact ⟨ψ, hc', h2 hfe⟩
  · show IsAdicComplete (Ideal.span {(p : S), chartMonomialHom pb γ Tb u hu (Multiplicative.ofAdd ⟨α, hα.1⟩)}) S
    rw [hχα, Ideal.span_insert, Ideal.span_singleton_mul_right_unit v.isUnit, ← Ideal.span_insert]
    exact Tb.isAdicComplete_span_p_interiorCharacter
  · show (p : S) - chartMonomialHom pb γ Tb u hu (Multiplicative.ofAdd ⟨α, hα.1⟩) * (((v⁻¹ : Sˣ) : S) * Tb.g) =
      (p : S) - Tb.χ (Multiplicative.ofAdd Tb.α) * Tb.g
    rw [hχα, mul_assoc, ← mul_assoc (v : S), Units.mul_inv, one_mul]
end

end MonomialFaceCharts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
