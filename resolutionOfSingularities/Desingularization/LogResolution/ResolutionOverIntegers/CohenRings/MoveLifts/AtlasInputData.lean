import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.QuotientReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SecondSectionGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.FormalTranslation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsInputOfAtlas

namespace ExistsInputOfAtlas
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}

theorem secondSection_algebraMap (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (c : k) :
    Y.secondSection (algebraMap k Y.Esh c) = algebraMap k _ c := by
  change Y.sb (Y.tau (algebraMap k Y.Esh c)) = _
  rw [Y.tau_k]
  exact (Y.sb_C _).trans (Y.s.commutes c)

noncomputable def toQuotientAlgHom (Y : TranslatedCoordinateChart (k := k) r M E nB X T) :
    Y.Esh →ₐ[k] Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)} :=
  { toRingHom := Y.secondSection, commutes' := secondSection_algebraMap Y }

theorem exists_coords_mk_eq_firstSection_X (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (q : Fin r ⊕ Fin M) : ∃ a : Y.A, (a : K) = Sum.elim X Y.θA q ∧
    Y.s.toRingHom (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X q)) = Ideal.Quotient.mk _ a := by
  rcases q with l | m
  · exact Y.s_X l
  · exact Y.s_θ m

theorem exists_coords_mk_eq_secondSection_X_of_fixesMonomialCoords (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (hF : Y.FixesMonomialCoords) (q : Fin r ⊕ Fin M) :
    ∃ a : Y.A, (a : K) = Sum.elim X Y.θB q ∧
    Y.secondSection (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X q)) = Ideal.Quotient.mk _ a := by
  rcases q with l | m
  · obtain ⟨a, ha, hs⟩ := Y.s_X l
    refine ⟨a, ha, ?_⟩
    change Y.sb (Y.tau _) = _
    rw [hF l]
    exact (Y.sb_C _).trans hs
  · exact Y.t_θ m

theorem exists_reductionModT_eq_map_of_mem_spec [Desingularization.LogResolution.FFiniteCharPos k] (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (hT0 : Y.TranslationAtZeroEqId) (hADD : Y.TranslationAdditive)
    (hF : Y.FixesMonomialCoords) (hch : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Y.A) (het : MixedCoordsIsPBasisOfChart Y.A (⟨M, E, X, Y.θA, Y.ω⟩ : MixedCoordinates K r))
    (hsep : MixedCoordsIsPBasis k (⟨M, E, X, Y.θA, Y.ω⟩ : MixedCoordinates K r))
    (R : Subalgebra k K) (hR : R ∈ spec Y.A) (hT : T ∈ R) (p : LocalPresentation k K)
    (hmix : IsMixedTaylorPresentation (⟨M, E, X, Y.θA, Y.ω⟩ : MixedCoordinates K r) T p) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing k r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ q, ∃ a : R, (a : K) = Sum.elim X Y.θB q ∧
        tl (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : K) = Y.θB m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set K) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e) := by
  have hAR := le_of_mem_spec hR
  have hEq := mixedPresentationHasCoeffsInChart k K Y.A _ T p hch het hsep Y.T_mem hmix
  obtain ⟨Ψ, hΨ⟩ := formalTranslationOnChart k K Y p hT0 hADD hF hmix hEq.1
  have hpT : p.τ T = MvPowerSeries.C T := by
    rw [← hmix.1]
    exact p.apply_radius
  obtain ⟨h2, h3⟩ := comp_quotientMap_coords_mem hAR Y.T_mem hT X Y.θB Y.Esh Y.secondSection (exists_coords_mk_eq_secondSection_X_of_fixesMonomialCoords Y hF)
  exact ⟨Y.Esh, inferInstance, inferInstance, inferInstance, _, Ψ, h2, h3,
    fun a e ha hae => reductionModT_comp_quotientMap_of_le hAR T Y.T_mem hT p hpT hEq.1 (hEq.2 R hR) Y.secondSection Ψ hΨ a e ha hae⟩

noncomputable def toInputData [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ} {F : TorusVarietyWithBoundary k K j} (Y : TranslatedCoordinateAtlas F) : MixedChartLiftData F where
  tor := Y.tor
  isTor := Y.isTor
  r := Y.r
  X := Y.X
  T := Y.T
  r₀ := Y.r₀
  M := Y.M
  E := Y.E
  ι := Y.ι
  fin := Y.fin
  A i := (Y.Y i).A
  θA i := (Y.Y i).θA
  θB i := (Y.Y i).θB
  ω i := (Y.Y i).ω
  chart := Y.chart
  cover := Y.cover
  sep := Y.sep
  etale := Y.etale
  T_mem i := (Y.Y i).T_mem
  T_ne := Y.T_ne
  T_X := Y.T_X
  r₀_pos := Y.r₀_pos
  π_eq := Y.π_eq
  hom := Y.hom
  T_hom := Y.T_hom
  X_wt := Y.X_wt
  X_unit := Y.X_unit
  Esh i := (Y.Y i).Esh
  instCommRingResidueModel i := (Y.Y i).instCommRingResidueModel
  instAlgebraIntegralCoordinateRingResidueModel i := (Y.Y i).instAlgebraIntegralCoordinateRingResidueModel
  instAlgebraResidueModel i := (Y.Y i).instAlgebraResidueModel
  ft i := (Y.Y i).ft
  unr i := (Y.Y i).unr
  s i := (Y.Y i).s
  t i := toQuotientAlgHom (Y.Y i)
  s_X i := (Y.Y i).s_X
  s_θ i := (Y.Y i).s_θ
  t_X i l := exists_coords_mk_eq_secondSection_X_of_fixesMonomialCoords (Y.Y i) (Y.translation_fixes_monomialCoords i) (Sum.inl l)
  t_θ i := (Y.Y i).t_θ
  lcA i := Y.lc1 i
  lcB i := secondSectionGeneratesOfFirst k K (Y.Y i) (Y.t0 i) (Y.add i) (Y.inv i) (Y.lc1 i)
  ovlA i l R hR hT := by
    by_cases hil : i = l
    · subst hil
      obtain ⟨h2, h3⟩ := comp_quotientMap_coords_mem (le_of_mem_spec hR.1) (Y.Y i).T_mem hT Y.X (Y.Y i).θA (Y.Y i).Esh
        (Y.Y i).s.toRingHom (exists_coords_mk_eq_firstSection_X (Y.Y i))
      exact ⟨_, inferInstance, inferInstance, inferInstance, _, h2, h3⟩
    · exact Y.ovlA i l hil R hR hT
  ovlB i l R hR hT := by
    by_cases hil : i = l
    · subst hil
      obtain ⟨h2, h3⟩ := comp_quotientMap_coords_mem (le_of_mem_spec hR.1) (Y.Y i).T_mem hT Y.X (Y.Y i).θB (Y.Y i).Esh
        (Y.Y i).secondSection (exists_coords_mk_eq_secondSection_X_of_fixesMonomialCoords (Y.Y i) (Y.translation_fixes_monomialCoords i))
      exact ⟨_, inferInstance, inferInstance, inferInstance, _, h2, h3⟩
    · exact Y.ovlB i l hil R hR hT
  addF i l R hR hT p hp := by
    by_cases hil : i = l
    · subst hil
      exact exists_reductionModT_eq_map_of_mem_spec (Y.Y i) (Y.t0 i) (Y.add i) (Y.translation_fixes_monomialCoords i) (Y.chart i).1 (Y.etale i).1 (Y.sep i).1
        R hR.1 hT p hp
    · exact Y.addX i l hil R hR hT p hp

end ExistsInputOfAtlas

noncomputable abbrev TranslatedCoordinateAtlas.toInputData {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ}
    {F : TorusVarietyWithBoundary k K j} (Y : TranslatedCoordinateAtlas F) : MixedChartLiftData F :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsInputOfAtlas.toInputData Y

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
