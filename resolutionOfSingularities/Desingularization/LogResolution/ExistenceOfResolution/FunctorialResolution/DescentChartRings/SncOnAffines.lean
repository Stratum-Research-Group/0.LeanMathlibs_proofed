import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncOnAffines
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    (e : R ≃+* R') (t : R) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial R t) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial R' (e t) := by
  obtain ⟨hreg, s, c, x, y, a, v, hm, hd, ha, ht⟩ := h
  haveI := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, s, c, fun i => e (x i), fun i => e (y i), a,
    Units.map e.toMonoidHom v, ?_, ?_, ha, ?_⟩
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, hm, Ideal.map_span, Set.image_union,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  · rw [← ringKrullDim_eq_of_ringEquiv e, hd]
  · rw [ht, map_mul, map_prod]
    simp [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.chartSncOnAffines_of_chartSncAtPoints {p : ℕ} [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncAtPoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncOnAffines.{u} p := by
  intro hR Tr κ δ E X hX U P hPp
  let y : PrimeSpectrum Γ(X.D.U.Ifff.subscheme, U.1) := ⟨P, hPp⟩
  have hz : U.2.fromSpec y ∈ U.1 := U.2.range_fromSpec.subset ⟨y, rfl⟩
  letI := X.D.U.Ifff.subscheme.presheaf.algebra_section_stalk (⟨U.2.fromSpec y, hz⟩ : U.1)
  haveI : IsLocalization.AtPrime (X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y)) P :=
    U.2.isLocalization_stalk' y hz
  let e : X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y) ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl (X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y))
      (Localization.AtPrime P)).toRingEquiv
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_ringEquiv e _ (hP hR Tr κ δ E X hX (U.2.fromSpec y))
  have hg : ∀ s : Γ(X.D.U.Ifff.subscheme, ⊤),
      algebraMap Γ(X.D.U.Ifff.subscheme, U.1) (X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y))
        (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op s) =
      X.D.U.Ifff.subscheme.presheaf.germ ⊤ (U.2.fromSpec y) trivial s :=
    fun s => X.D.U.Ifff.subscheme.presheaf.germ_res_apply (homOfLE le_top) _ hz s
  have he : e (X.D.U.Ifff.subscheme.presheaf.germ ⊤ (U.2.fromSpec y) trivial
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)) =
      algebraMap Γ(X.D.U.Ifff.subscheme, U.1) (Localization.AtPrime P)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1) := by
    have h1 : X.D.U.Ifff.subscheme.presheaf.germ ⊤ (U.2.fromSpec y) trivial
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D) =
        algebraMap Γ(X.D.U.Ifff.subscheme, U.1)
          (X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictParameter X U.1 ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.restrictUnit X U.1) := by
      rw [map_mul, map_pow, map_mul, map_pow, hg, hg]
    rw [h1]
    exact (IsLocalization.algEquiv P.primeCompl
      (X.D.U.Ifff.subscheme.presheaf.stalk (U.2.fromSpec y))
      (Localization.AtPrime P)).commutes _
  rw [he] at h
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncOnAffines
