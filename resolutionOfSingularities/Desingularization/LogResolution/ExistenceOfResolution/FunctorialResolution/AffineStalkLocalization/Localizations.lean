import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.Localizations
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.subalgebra_le_localization' {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (P : Ideal A) :
    A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.isLocalization_atPrime_localization' {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {P : Ideal A}
    (hP : P.IsPrime) :
    @IsLocalization.AtPrime A _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) _ (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.subalgebra_le_localization' A P)).toRingHom.toAlgebra P hP := by
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.subalgebra_le_localization' A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have hne : ((y : A) : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.coe_ne_zero_of_not_mem y.2
    have hinv : ((y : A) : K)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := Algebra.subset_adjoin (Or.inr ⟨y, y.2, rfl⟩)
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (Subtype.ext (mul_inv_cancel₀ hne))
  · obtain ⟨a, b, hb, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.mem_localizationAt_iff hP).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.affine_stalk_localization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u} := by
  intro k K _ _ _ V U A ε y hy
  let x : U.1 := ⟨y, hy⟩
  let Pr : Ideal Γ(V, U.1) := (U.2.primeIdealOf x).asIdeal
  let P : Ideal A := Pr.comap (ε.symm : A →+* Γ(V, U.1))
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  refine ⟨P, hP, ?_⟩
  let iS : Algebra Γ(V, U.1) (V.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk V.presheaf x
  have hS : IsLocalization.AtPrime (V.presheaf.stalk y) Pr := U.2.isLocalization_stalk x
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.subalgebra_le_localization' A P)).toRingHom.toAlgebra
  have hL : IsLocalization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.isLocalization_atPrime_localization' hP
  have H : Pr.primeCompl.map ε.toMonoidHom = P.primeCompl := by
    ext a
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      show ε.symm (ε s) ∉ Pr
      rw [RingEquiv.symm_apply_apply]; exact hs
    · intro ha
      exact ⟨ε.symm a, ha, ε.apply_symm_apply a⟩
  refine ⟨IsLocalization.ringEquivOfRingEquiv (V.presheaf.stalk y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ε H, fun s => ?_⟩
  have h1 := IsLocalization.ringEquivOfRingEquiv_eq (S := V.presheaf.stalk y) (Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) H s
  rw [show V.presheaf.germ U.1 y hy s = algebraMap Γ(V, U.1) (V.presheaf.stalk y) s from rfl, h1]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkLocalization.Localizations
