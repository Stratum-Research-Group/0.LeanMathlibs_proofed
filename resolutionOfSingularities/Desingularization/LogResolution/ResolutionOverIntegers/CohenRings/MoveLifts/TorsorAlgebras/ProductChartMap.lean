import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

namespace TiltChartMixedData

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

noncomputable def coordinateRingToChartRing (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) :
    IntegralCoordinateRing kb TD.r n0 →+* TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched :=
  (polynomialToTorsorAlgebra p kb CD.zc.C CD.P.J CD.P.componentLabel).comp
    (MvPolynomial.rename (R := ULift.{u} ℤ) (Sum.map id (Fin.cast hn.symm))).toRingHom

theorem productChartMap_X_inl (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) (l : Fin TD.r) :
    coordinateRingToChartRing CD hn (MvPolynomial.X (Sum.inl l)) = torsorCoord p CD.zc.C CD.P.J CD.P.componentLabel l := by
  simp [coordinateRingToChartRing, polynomialToTorsorAlgebra]

theorem productChartMap_X_inr (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) (m : Fin n0) :
    coordinateRingToChartRing CD hn (MvPolynomial.X (Sum.inr m)) = torsorRadiusCoord p CD.zc.C CD.P.J CD.P.numUnmatched (Fin.cast hn.symm m) := by
  simp [coordinateRingToChartRing, polynomialToTorsorAlgebra]

theorem formallyUnramified_productChartMap (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) : (coordinateRingToChartRing CD hn).FormallyUnramified := by
  have h1 := torsorAlgebraFormallyUnramified (p := p) kb CD.zc.n CD.zc.S CD.zc.C CD.P.J TD.r CD.P.numUnmatched CD.P.componentLabel CD.P.hJ
  have h2 : (MvPolynomial.rename (R := ULift.{u} ℤ) (Sum.map (id : Fin TD.r → Fin TD.r) (Fin.cast hn.symm))).toRingHom.FormallyUnramified :=
    RingHom.FormallyUnramified.of_surjective (by
      intro x
      refine ⟨MvPolynomial.rename (Sum.map id (Fin.cast hn)) x, ?_⟩
      change (MvPolynomial.rename _) ((MvPolynomial.rename _) x) = x
      rw [MvPolynomial.rename_rename]
      convert MvPolynomial.rename_id_apply x
      ext q; cases q <;> rfl)
  exact RingHom.FormallyUnramified.comp h2 h1

noncomputable def sectionModMonomial (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) :
    TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched →+* CD.D.Rb ⧸ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)} :=
  (Ideal.Quotient.factor hπT).comp CD.q

theorem reductionMap_residueConstant (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) (c : kb) :
    sectionModMonomial CD hT hπT (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched c) = algebraMap kb _ c := by
  rw [sectionModMonomial, RingHom.comp_apply, CD.q_kb]
  rfl

theorem reductionMap_eq_mk_of_eq (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) (e : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched) (x : CD.D.Rb)
    (h : CD.q e = Ideal.Quotient.mk _ x) : sectionModMonomial CD hT hπT e = Ideal.Quotient.mk _ x := by
  rw [sectionModMonomial, RingHom.comp_apply, h]
  rfl

noncomputable def sectionEvalModMonomial (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) :
    Localization.Away (1 : MvPolynomial (Fin 0) (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched)) →+*
      CD.D.Rb ⧸ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)} :=
  IsLocalization.Away.lift (1 : MvPolynomial (Fin 0) (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched))
    (g := MvPolynomial.eval₂Hom (sectionModMonomial CD hT hπT) Fin.elim0) (by simp)

theorem extendedReductionMap_C (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) (e : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched) :
    sectionEvalModMonomial CD hT hπT (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin 0) (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched))) =
      sectionModMonomial CD hT hπT e := by
  rw [sectionEvalModMonomial, IsLocalization.Away.lift_eq]
  simp

noncomputable def sectionAlgHomModMonomial (CD : TiltChart TD ek) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) :
    @AlgHom kb (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched) (CD.D.Rb ⧸ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) _ _ _
      (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).toAlgebra _ := by
  letI := (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).toAlgebra
  exact { toRingHom := sectionModMonomial CD hT hπT, commutes' := fun c => reductionMap_residueConstant CD hT hπT c }

theorem reductionMap_productChartMap_X_inl (hek : TiltChartCoordinatesCompatible Vp Λ kb) (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) (l : Fin TD.r) :
    sectionModMonomial CD hT hπT (coordinateRingToChartRing CD hn (MvPolynomial.X (Sum.inl l))) =
      Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inl l))) := by
  rw [productChartMap_X_inl]
  exact reductionMap_eq_mk_of_eq CD hT hπT _ _ ((hek red t FV TD ek CD).2.1 l)

theorem reductionMap_productChartMap_X_inr (hek : TiltChartCoordinatesCompatible Vp Λ kb) (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) {T : TD.Kb} (hT : T ∈ CD.D.Rb)
    (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)}) (m : Fin n0) :
    sectionModMonomial CD hT hπT (coordinateRingToChartRing CD hn (MvPolynomial.X (Sum.inr m))) =
      Ideal.Quotient.mk _ (CD.xbD (CD.radiusCoordIndex (Fin.cast hn.symm m))) := by
  rw [productChartMap_X_inr]
  exact reductionMap_eq_mk_of_eq CD hT hπT _ _ ((hek red t FV TD ek CD).2.2.1 _)

noncomputable def chart (hek : TiltChartCoordinatesCompatible Vp Λ kb) (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) {T : TD.Kb}
    (hT : T ∈ CD.D.Rb) (hπT : Ideal.span {CD.D.πRb} ≤ Ideal.span {(⟨T, hT⟩ : CD.D.Rb)})
    (hFT : (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).FiniteType) :
    TranslatedCoordinateChart (k := kb) (K := TD.Kb) TD.r n0 e0 0 TD.tiltCoord T where
  A := CD.D.Rb
  T_mem := hT
  θA i := CD.radiusCoord (Fin.cast hn.symm i)
  θB i := CD.radiusCoord (Fin.cast hn.symm i)
  ω k := CD.unitCoord (Fin.cast he.symm k)
  bix := Fin.elim0
  bix_inj := fun a => Fin.elim0 a
  Esh := TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched
  instCommRingResidueModel := inferInstance
  instAlgebraIntegralCoordinateRingResidueModel := (coordinateRingToChartRing CD hn).toAlgebra
  instAlgebraResidueModel := (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).toAlgebra
  ft := hFT
  unr := formallyUnramified_productChartMap CD hn
  s := sectionAlgHomModMonomial CD hT hπT
  s_X l := ⟨CD.xbD (CD.P.σ.symm (Sum.inl l)), (hek red t FV TD ek CD).1 l, reductionMap_productChartMap_X_inl hek CD hn hT hπT l⟩
  s_θ m := ⟨CD.xbD (CD.radiusCoordIndex (Fin.cast hn.symm m)), rfl, reductionMap_productChartMap_X_inr hek CD hn hT hπT m⟩
  h := 1
  h0 := map_one _
  tau := (algebraMap (MvPolynomial (Fin 0) (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched))
    (Localization.Away (1 : MvPolynomial (Fin 0) (TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched)))).comp MvPolynomial.C
  tau_k _ := rfl
  sb := sectionEvalModMonomial CD hT hπT
  sb_C e := extendedReductionMap_C CD hT hπT e
  sb_b c := Fin.elim0 c
  t_θ m := ⟨CD.xbD (CD.radiusCoordIndex (Fin.cast hn.symm m)), rfl, (extendedReductionMap_C CD hT hπT _).trans (reductionMap_productChartMap_X_inr hek CD hn hT hπT m)⟩

end TiltChartMixedData

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
