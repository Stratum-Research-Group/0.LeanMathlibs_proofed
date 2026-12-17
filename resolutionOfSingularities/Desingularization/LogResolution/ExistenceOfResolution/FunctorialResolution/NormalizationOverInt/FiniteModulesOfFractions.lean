import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.FiniteOverInt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.PrimeQuotients
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.LocalizedIntegersDvr
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFinite
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.FiniteModulesOfFractions
universe u

section

section

variable {k A B : Type u} [Field k]
  [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.module_finite_of_fractions_of_normalization_finite (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)
    (hAB : Function.Injective (algebraMap A B))
    (hfr : ∀ b : B, ∃ a a' : A, algebraMap A B a' ≠ 0 ∧ algebraMap A B a' * b = algebraMap A B a) :
    Module.Finite A B := by
  classical
  let L := FractionRing B
  letI : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hAL : Function.Injective (algebraMap A L) := hBL.comp hAB
  haveI : FaithfulSMul k L :=
    (faithfulSMul_iff_algebraMap_injective k L).2 (hAL.comp (algebraMap k A).injective)
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let iA := IsScalarTower.toAlgHom k A L
  let A' : Subalgebra k L := iA.range
  have hA'fg : A'.FG := by
    have h := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG).map iA
    rwa [Algebra.map_top] at h
  have hmem : ∀ a : A, algebraMap A L a ∈ A' := fun a => ⟨a, rfl⟩
  have hBimg : ∀ b : B, ∃ a a' : A, algebraMap A L a' ≠ 0 ∧
      algebraMap B L b = algebraMap A L a / algebraMap A L a' := by
    intro b
    obtain ⟨a, a', h0, h⟩ := hfr b
    have h0' : algebraMap A L a' ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A B L]
      exact fun h1 => h0 (hBL (by rw [h1, map_zero]))
    refine ⟨a, a', h0', ?_⟩
    rw [eq_div_iff h0', IsScalarTower.algebraMap_apply A B L a,
      IsScalarTower.algebraMap_apply A B L a', ← h, map_mul, mul_comm]
  have hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A' := by
    intro x
    obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hb2' : algebraMap B L b2 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hb2 (hBL (by rw [h, map_zero]))
    obtain ⟨a1, a1', h1', e1⟩ := hBimg b1
    obtain ⟨a2, a2', h2', e2⟩ := hBimg b2
    have ha2 : algebraMap A L a2 ≠ 0 := by
      intro h; apply hb2'; rw [e2, h, zero_div]
    refine ⟨algebraMap A L (a1 * a2'), hmem _, algebraMap A L (a1' * a2), hmem _, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h1' ha2
    · rw [e1, e2, map_mul, map_mul, div_div_div_eq]
  obtain ⟨-, T, hT, hN⟩ := hNF hA'fg hfrac
  letI : Algebra A A' := iA.rangeRestrict.toRingHom.toAlgebra
  haveI : IsScalarTower A A' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hspan : ∀ x ∈ Submodule.span A' T, x ∈ Submodule.span A T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      obtain ⟨a, ha⟩ := c.2
      have : c • y = a • y := by
        show (c : L) * y = a • y
        rw [← ha, Algebra.smul_def]; rfl
      rw [this]; exact Submodule.smul_mem _ _ hy
  have hint : ∀ b : B, algebraMap B L b ∈ Submodule.span A T := by
    intro b
    have h1 : IsIntegral A (algebraMap B L b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)
    have h2 : IsIntegral A' (algebraMap B L b) := h1.tower_top
    have h3 : algebraMap B L b ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A' : Set L) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite.mem_normalization_iff.2 h2
    rw [hN] at h3
    exact hspan _ h3
  let N := Submodule.span A T
  haveI : Module.Finite A N := Module.Finite.iff_fg.2 (Submodule.fg_span hT)
  haveI : IsNoetherian A N := isNoetherian_of_isNoetherianRing_of_finite A N
  let φ : B →ₗ[A] N := (IsScalarTower.toAlgHom A B L).toLinearMap.codRestrict N hint
  exact Module.Finite.of_injective φ (fun x y h => hBL (congrArg Subtype.val h))

end

section

variable {A B : Type u} [CommRing A] [IsDomain A] [Algebra (ULift.{u} ℤ) A]
  [Algebra.FiniteType (ULift.{u} ℤ) A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.module_finite_of_fractions_of_finiteType_all (hAB : Function.Injective (algebraMap A B))
    (hfr : ∀ b : B, ∃ a a' : A, algebraMap A B a' ≠ 0 ∧ algebraMap A B a' * b = algebraMap A B a) :
    Module.Finite A B := by
  have hcast : ∀ x : ULift.{u} ℤ, x = ((x.down : ℤ) : ULift.{u} ℤ) := fun x => by ext; simp
  rcases CharP.char_is_prime_or_zero A (ringChar A) with hq | hq
  · haveI : Fact (ringChar A).Prime := ⟨hq⟩
    haveI : CharP A (ringChar A) := ringChar.charP A
    letI : Algebra (ULift.{u} (ZMod (ringChar A))) A :=
      ((ZMod.castHom (dvd_refl _) A).comp ULift.ringEquiv.toRingHom).toAlgebra
    letI : Algebra (ULift.{u} ℤ) (ULift.{u} (ZMod (ringChar A))) :=
      (ULift.ringEquiv.symm.toRingHom.comp
        ((Int.castRingHom (ZMod (ringChar A))).comp ULift.ringEquiv.toRingHom)).toAlgebra
    haveI : @IsScalarTower (ULift.{u} ℤ) (ULift.{u} (ZMod (ringChar A))) A Algebra.toSMul
        Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext (algebraMap (ULift.{u} ℤ) A)
          ((algebraMap (ULift.{u} (ZMod (ringChar A))) A).comp
            (algebraMap (ULift.{u} ℤ) _))) x
    haveI : Algebra.FiniteType (ULift.{u} (ZMod (ringChar A))) A :=
      Algebra.FiniteType.of_restrictScalars_finiteType (ULift.{u} ℤ) _ A
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.module_finite_of_fractions_of_normalization_finite (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_uLift_zmod (ringChar A)) hAB hfr
  · haveI : CharP A 0 := by rw [← hq]; exact ringChar.charP A
    haveI : CharZero A := CharP.charP_to_charZero A
    have hk : Function.Injective (algebraMap (ULift.{u} ℤ) A) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [hcast x, map_intCast, Int.cast_eq_zero] at hx
      rw [hcast x, hx, Int.cast_zero]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_integralClosure_of_fractions_of_finiteType_int hk hAB hfr

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.FiniteModulesOfFractions
