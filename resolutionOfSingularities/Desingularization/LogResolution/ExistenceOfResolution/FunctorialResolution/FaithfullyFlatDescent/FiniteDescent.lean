import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.finite_descends : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescends.{u} := by
  intro A X Y Z fst snd f g sq hsu hfl hqc hfin
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
    ⟨⟨hsu, hfl⟩, hqc⟩
  have hlft : LocallyOfFiniteType g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) sq hQ
      inferInstance
  have huc : UniversallyClosed g :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) sq hQ
      inferInstance
  have hdiag : UniversallyClosed (pullback.diagonal g) := by
    have hfd : MorphismProperty.diagonal @UniversallyClosed fst :=
      show UniversallyClosed (pullback.diagonal fst) from inferInstance
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.diagonal @UniversallyClosed)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) sq hQ hfd
  have hci : IsClosedImmersion (pullback.diagonal g) :=
    (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨{}, inferInstance⟩
  have : IsSeparated g := ⟨hci⟩
  have : IsProper g := {}
  have hfib : ∀ z, (g.base ⁻¹' {z}).Finite := by
    intro z
    obtain ⟨x, rfl⟩ := f.surjective z
    refine ((fst.finite_preimage_singleton x).image snd.base).subset ?_
    intro y hy
    obtain ⟨a, ha1, ha2⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hy.symm
    refine ⟨sq.isoPullback.inv a, ?_, ?_⟩
    · show fst (sq.isoPullback.inv a) = x
      rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]
      exact ha1
    · show snd (sq.isoPullback.inv a) = y
      rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd]
      exact ha2
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g hfib
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescent
