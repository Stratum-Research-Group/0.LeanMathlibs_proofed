import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.LocalizedIntegersDvr
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.isDiscreteValuationRing_localizedIntegers (p : ℕ) [Fact p.Prime] :
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_localizedIntegers.{u} p; IsDiscreteValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_uliftInt.{u}
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_localizedIntegers.{u} p
  let f : ULift.{u} ℤ →+* ZMod p := (Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom
  let P : Ideal (ULift.{u} ℤ) := RingHom.ker f
  haveI : P.IsPrime := RingHom.ker_isPrime f
  haveI : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm.toRingHom ULift.ringEquiv.symm.surjective
  have hP : P ≠ ⊥ := by
    intro h
    have hm : (ULift.up (p : ℤ) : ULift.{u} ℤ) ∈ P := by
      simp [P, f, RingHom.mem_ker]
    rw [h, Ideal.mem_bot] at hm
    have := congrArg ULift.down hm
    simp at this
    exact (Fact.out : p.Prime).ne_zero this
  have hS : P.primeCompl = _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p := by
    ext x
    simp [P, Ideal.primeCompl, RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid, f, IsUnit.mem_submonoid_iff]
  haveI : IsLocalization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) P := by
    unfold IsLocalization.AtPrime; rw [hS]; exact Localization.isLocalization
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (ULift.{u} ℤ) hP _

section

variable {k A B : Type u} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
  [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.module_finite_of_forall_mul_eq_algebraMap (hk : Function.Injective (algebraMap k A))
    (hAB : Function.Injective (algebraMap A B))
    (hfr : ∀ b : B, ∃ a a' : A, algebraMap A B a' ≠ 0 ∧ algebraMap A B a' * b = algebraMap A B a) :
    Module.Finite A B := by
  classical
  let L := FractionRing B
  letI : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hAL : Function.Injective (algebraMap A L) := hBL.comp hAB
  haveI : FaithfulSMul k L := (faithfulSMul_iff_algebraMap_injective k L).2 (hAL.comp hk)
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
    rw [eq_div_iff h0', IsScalarTower.algebraMap_apply A B L a, IsScalarTower.algebraMap_apply A B L a',
      ← h, map_mul, mul_comm]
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
  obtain ⟨-, T, hT, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_isDiscreteValuationRing k hA'fg hfrac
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

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.LocalizedIntegersDvr
