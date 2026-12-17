import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoverData
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

namespace ChartCover

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  {TA : S.TubeChart i j h₁ h₂} {B : Type u} [CommRing B] [Algebra k B] (d : ChartData S TA B)
  {L : Type u} [Field L] [Algebra k L] (ι : B →ₐ[k] L) (hι : Function.Injective ι)

def awayToField {s : B} (hs : s ≠ 0) : Localization.Away s →ₐ[k] L :=
  IsLocalization.Away.liftAlgHom s (f := ι) (isUnit_iff_ne_zero.2 ((map_ne_zero_iff ι hι).2 hs))

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma awayToField_algebraMap {s : B} (hs : s ≠ 0) (b : B) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.awayToField ι hι hs (algebraMap B (Localization.Away s) b) = ι b := by
  rw [awayToField, IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq s _ b

variable (Fr : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* L)

def FractionCompatibility : Prop :=
  (∀ c, Fr (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.C c)) =
    ι (constantMap d c)) ∧
  Fr (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none)) = ι d.scale ∧
  ∀ a b, Fr (algebraMap (GeneralLinearTorsor.MatrixPolynomialRing (powerSubalgebra k Q.baseIdeal q) S.jetData.rank) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)
    (MvPolynomial.X (some (a, b)))) = ι (d.frame a b)

variable {d ι Fr} in
lemma awayToField_fractionMap (hFr : FractionCompatibility d ι Fr) {s : B} (hs : s ≠ 0) (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j))))
    (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.awayToField ι hι hs (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.fractionMap d hf z) = Fr z := by
  have key : (awayToField ι hι hs).toRingHom.comp (fractionMap d hf).toRingHom = Fr := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (GeneralLinearTorsor.denominator (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [fractionMap_C, awayToField_algebraMap, hFr.1 c]
    · rintro (_ | ⟨a, b⟩)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [fractionMap_scale, awayToField_algebraMap, hFr.2.1]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [fractionMap_frame, awayToField_algebraMap, hFr.2.2 a b]
  exact DFunLike.congr_fun key z

variable (Ψ : S.AmbientFunctionField →ₐ[k] L)

def CoordinateCompatibility : Prop :=
  (∀ l, Ψ (S.ambientCoordinate (Sum.inl l)) = Fr (S.coefficientMap (MvPolynomial.X l)) + ι (d.hom TA.embeddingData.parameter ^ S.M * d.shift l)) ∧
  Ψ (S.ambientCoordinate (Sum.inr (Sum.inl ()))) = ι (d.hom TA.embeddingData.parameter) ∧
  ∀ j', Ψ (S.ambientCoordinate (Sum.inr (Sum.inr j'))) = ι (∑ l, d.hom (frameElement S i j l) * d.frame l j')

variable {d ι Fr Ψ} in
lemma coordinateMap_polynomial (hFr : FractionCompatibility d ι Fr) (hΨ : CoordinateCompatibility d ι Fr Ψ) {s : B} (hs : s ≠ 0) (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j)))) (p : S.ParameterPolynomialRing) :
    Ψ (S.polynomialEmbed p) = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.awayToField ι hι hs (coordinateMap d hf (S.parameterSubstitution p)) := by
  have key : Ψ.comp S.polynomialEmbed = (awayToField ι hι hs).comp ((coordinateMap d hf).comp S.parameterSubstitution) := by
    apply MvPolynomial.algHom_ext
    rintro (l | ⟨⟩)
    · have e1 : S.polynomialEmbed (MvPolynomial.X (Sum.inl l)) = S.ambientCoordinate (Sum.inl l) := by
        simp [JetSetup.polynomialEmbed, JetSetup.ambientCoordinate]
      have e2 : S.parameterSubstitution (MvPolynomial.X (Sum.inl l)) =
          MvPolynomial.C (S.coefficientMap (MvPolynomial.X l)) + MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l)) := by
        simp [JetSetup.parameterSubstitution, JetSetup.ofFraction]
      simp only [AlgHom.comp_apply, e1, e2, hΨ.1 l, map_add, map_mul, map_pow, coordinateMap_C, coordinateMap_parameter,
        coordinateMap_shift, awayToField_algebraMap, awayToField_fractionMap hι hFr hs hf]
    · have e1 : S.polynomialEmbed (MvPolynomial.X (Sum.inr ())) = S.ambientCoordinate (Sum.inr (Sum.inl ())) := by
        simp [JetSetup.polynomialEmbed, JetSetup.ambientCoordinate]
      have e2 : S.parameterSubstitution (MvPolynomial.X (Sum.inr ())) = MvPolynomial.X none := by
        simp [JetSetup.parameterSubstitution]
      simp only [AlgHom.comp_apply, e1, e2, hΨ.2.1, coordinateMap_parameter, awayToField_algebraMap]
  exact DFunLike.congr_fun key p

private theorem dilatation_hom_ext_of_isDomain {R D : Type u} [CommRing R] [CommRing D] [IsDomain D] (T : R) (I : Ideal R) (n : ℕ)
    (f g : _root_.Desingularization.FunctorialResolution.FormalTubes.dilatation T I n →+* D)
    (hA : ∀ a, f (algebraMap R _ a) = g (algebraMap R _ a)) (hT : f (algebraMap R _ T) ≠ 0) : f = g := by
  ext c
  obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj T (c : Localization.Away T)
  have hc : c * (algebraMap R _ T) ^ N = algebraMap R _ a := by
    apply Subtype.ext
    simpa using ha
  have h1 := congrArg f hc
  have h2 := congrArg g hc
  rw [map_mul, map_pow] at h1 h2
  have h3 : f c * f (algebraMap R _ T) ^ N = g c * f (algebraMap R _ T) ^ N := by
    rw [h1, hA a, hA T]
    exact h2.symm
  exact mul_right_cancel₀ (pow_ne_zero N hT) h3

variable {d ι Fr Ψ} in
lemma coordinateMap_compatible (hFr : FractionCompatibility d ι Fr) (hΨ : CoordinateCompatibility d ι Fr Ψ) {s : B} (hs : s ≠ 0) (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j))))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (hv : IsUnit ((coordinateMap d hf).toRingHom (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (z : S.DilatationPolynomialRing h) :
    _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.awayToField ι hι hs (IsLocalization.Away.lift _ hv (φ z)) = Ψ (toField hh z) := by
  set F : S.DilatationPolynomialRing h →+* L :=
    (awayToField ι hι hs).toRingHom.comp ((IsLocalization.Away.lift _ hv).comp φ) with hF
  set G : S.DilatationPolynomialRing h →+* L := Ψ.toRingHom.comp (toField hh) with hG
  have hGp : ∀ p : S.ParameterPolynomialRing, G (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = Ψ (S.polynomialEmbed p) := by
    intro p
    simp [hG, toField, subringToField, parameterAwayToField, IsLocalization.Away.lift_eq,
      _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField]
  have hFp : ∀ p : S.ParameterPolynomialRing, F (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = Ψ (S.polynomialEmbed p) := by
    intro p
    simp only [hF, RingHom.comp_apply, hφ.1 p, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact (coordinateMap_polynomial hι hFr hΨ hs hf p).symm
  have key : F = G := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hext : G.comp MvPolynomial.C = F.comp MvPolynomial.C := by
        refine dilatation_hom_ext_of_isDomain (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)
          (S.dilatationCenter h) S.M (G.comp MvPolynomial.C) (F.comp MvPolynomial.C) ?_ ?_
        · intro a
          have hloc : (G.comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)) =
              (F.comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)) := by
            apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
            ext p
            · simp only [RingHom.comp_apply]
              rw [hGp, hFp]
            · simp only [RingHom.comp_apply]
              rw [hGp, hFp]
          exact DFunLike.congr_fun hloc a
        · simp only [RingHom.comp_apply]
          rw [hGp]
          simp [JetSetup.polynomialEmbed, JetSetup.parameterVariable, MvPolynomial.X_ne_zero]
      exact (DFunLike.congr_fun hext c).symm
    · intro j
      simp only [hF, hG, RingHom.comp_apply, hφ.2 j, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [coordinateMap_frame]
      have e1 : toField hh (MvPolynomial.X j) = S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
        simp [toField]
      rw [e1, hΨ.2.2 j]
      simp [frameCoordinates, Matrix.vecMul, dotProduct, map_sum, map_mul, awayToField_algebraMap]
  exact DFunLike.congr_fun key z

end ChartCover

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
