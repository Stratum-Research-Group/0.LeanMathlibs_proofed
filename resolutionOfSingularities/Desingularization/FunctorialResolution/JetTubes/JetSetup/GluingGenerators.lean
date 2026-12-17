import Desingularization.FunctorialResolution.JetTubes.ChartGluing.LocalLifts
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem gluing_toFunctionField_C {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = S.polynomialEmbed p := by
  simp only [toField, MvPolynomial.eval₂Hom_C, subringToField, RingHom.comp_apply]
  change parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) = S.polynomialEmbed p
  rw [parameterAwayToField, IsLocalization.Away.lift_eq, awayToField_algebraMap]

theorem gluing_toFunctionField_X {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (j : Fin S.jetData.rank) :
    toField hh (MvPolynomial.X j) = S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
  rw [toField, MvPolynomial.eval₂Hom_X']

variable (S) in
abbrev gluingIdeal : Ideal S.ParameterPolynomialRing := Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI ⊔ Ideal.span {S.parameterVariable ^ S.M}

def gluingGenerator (h : MvPolynomial (Fin S.L) k) (j : S.ParameterPolynomialRing) (hj : j ∈ S.gluingIdeal) : S.chartDilatation h :=
  ⟨algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) j) *
      IsLocalization.Away.invSelf (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ^ S.M,
    Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ hj, rfl⟩⟩

theorem gluingGenerator_mul_pow (h : MvPolynomial (Fin S.L) k) (j : S.ParameterPolynomialRing) (hj : j ∈ S.gluingIdeal) :
    gluingGenerator h j hj * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ S.M =
      algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) j) := by
  apply Subtype.ext
  simp only [gluingGenerator, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow,
    mul_one]

theorem gluingGenerator_toFunctionField_mul_pow {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (j : S.ParameterPolynomialRing) (hj : j ∈ S.gluingIdeal) :
    toField hh (MvPolynomial.C (gluingGenerator h j hj)) * S.tCoordinate ^ S.M = S.polynomialEmbed j := by
  have e := congrArg (fun z => toField hh (MvPolynomial.C z)) (gluingGenerator_mul_pow h j hj)
  simp only [map_mul, map_pow] at e
  rw [gluing_toFunctionField_C, gluing_toFunctionField_C, S.polynomialEmbed_parameter] at e
  exact e

theorem gluingGenerator_toFunctionField_eq {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0) (j : S.ParameterPolynomialRing)
    (hj : j ∈ S.gluingIdeal) : toField hh (MvPolynomial.C (gluingGenerator h j hj)) = toField hh' (MvPolynomial.C (gluingGenerator h' j hj)) :=
  mul_right_cancel₀ (pow_ne_zero _ S.parameter_ne_zero) ((gluingGenerator_toFunctionField_mul_pow hh j hj).trans (gluingGenerator_toFunctionField_mul_pow hh' j hj).symm)

theorem smoothChart_gluingGenerator {h : MvPolynomial (Fin S.L) k} (φ : S.DilatationPolynomialRing h →+* S.ChartLocalization h) (hφ : S.IsCoordinateCompatible h φ) (j : S.ParameterPolynomialRing)
    (hj : j ∈ S.gluingIdeal) :
    φ (MvPolynomial.C (gluingGenerator h j hj)) * algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none ^ S.M) =
      algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution j) := by
  have e := congrArg (fun z => φ (MvPolynomial.C z)) (gluingGenerator_mul_pow h j hj)
  simp only [map_mul, map_pow] at e
  rw [hφ.1, hφ.1, S.coordinateMap_parameter] at e
  rw [map_pow]
  exact e

theorem eq_of_mul_eq_of_isUnit {M : Type*} [CommMonoid M] {a b c c' g g' : M} (hc : IsUnit c') (h1 : a * c = g)
    (h2 : b * c' = g') (h3 : c = c') (h4 : g = g') : a = b := by
  subst h3; exact hc.mul_left_inj.mp (h1.trans (h4.trans h2.symm))

theorem localization_away_maps_eq_of_regular {P Λ' : Type u} [CommRing P] [CommRing Λ'] (a a' t v : P) (ht : _root_.IsRegular t)
    (β : Localization.Away a) (β' : Localization.Away a')
    (hβ : β * algebraMap P _ t = algebraMap P _ v) (hβ' : β' * algebraMap P _ t = algebraMap P _ v)
    (L : Localization.Away a →+* Λ') (L' : Localization.Away a' →+* Λ')
    (hLL : ∀ x, L (algebraMap P _ x) = L' (algebraMap P _ x)) : L β = L' β' := by
  have hm : IsUnit (algebraMap P (Localization.Away (a * a')) (a * a')) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hm
  let ι1 : Localization.Away a →+* Localization.Away (a * a') :=
    IsLocalization.Away.lift a (isUnit_of_mul_isUnit_left hm)
  let ι2 : Localization.Away a' →+* Localization.Away (a * a') :=
    IsLocalization.Away.lift a' (isUnit_of_mul_isUnit_right hm)
  have hu : IsUnit ((L.comp (algebraMap P _)) (a * a')) := by
    rw [map_mul]
    refine IsUnit.mul ((IsLocalization.Away.algebraMap_isUnit a).map L) ?_
    rw [RingHom.comp_apply, hLL]; exact (IsLocalization.Away.algebraMap_isUnit a').map L'
  let Λ2 : Localization.Away (a * a') →+* Λ' := IsLocalization.Away.lift (a * a') hu
  have e1 : L = Λ2.comp ι1 := IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun x => by
    simp only [RingHom.comp_apply, ι1, Λ2, IsLocalization.Away.lift_eq])
  have e2 : L' = Λ2.comp ι2 := IsLocalization.ringHom_ext (Submonoid.powers a') (RingHom.ext fun x => by
    simp only [RingHom.comp_apply, ι2, Λ2, IsLocalization.Away.lift_eq, hLL])
  have b1 : ι1 β * algebraMap P (Localization.Away (a * a')) t = algebraMap P _ v := by
    have a1 : ι1 (algebraMap P _ t) = algebraMap P (Localization.Away (a * a')) t := IsLocalization.Away.lift_eq _ _ _
    rw [← a1, ← map_mul, hβ]; exact IsLocalization.Away.lift_eq _ _ _
  have b2 : ι2 β' * algebraMap P (Localization.Away (a * a')) t = algebraMap P _ v := by
    have a2 : ι2 (algebraMap P _ t) = algebraMap P (Localization.Away (a * a')) t := IsLocalization.Away.lift_eq _ _ _
    rw [← a2, ← map_mul, hβ']; exact IsLocalization.Away.lift_eq _ _ _
  rw [e1, e2, RingHom.comp_apply, RingHom.comp_apply,
    SaturatedDescent.mul_right_cancel_of_isLocalization (Submonoid.powers (a * a')) ht _ _ (b1.trans b2.symm)]

theorem dilatation_ringHom_ext {h' : MvPolynomial (Fin S.L) k} {Λ' : Type u} [CommRing Λ'] (G1 G2 : S.chartDilatation h' →+* Λ')
    (hP : ∀ r : S.LocalizedParameterRing h', G1 (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') r) = G2 (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') r))
    (hG : ∀ j (hj : j ∈ S.gluingIdeal), G1 (gluingGenerator h' j hj) = G2 (gluingGenerator h' j hj))
    (hu : ∀ s ∈ Submonoid.powers (MvPolynomial.rename Sum.inl h' : S.ParameterPolynomialRing),
      IsUnit (G2 (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') s)))) (bb : S.chartDilatation h') :
    G1 bb = G2 bb := by
  obtain ⟨x, hx⟩ := bb
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, hw'⟩ := (IsLocalization.mem_map_algebraMap_iff
      (Submonoid.powers (MvPolynomial.rename Sum.inl h' : S.ParameterPolynomialRing)) (S.LocalizedParameterRing h')).mp hw
    have em : (⟨_, Algebra.subset_adjoin ⟨w, hw, rfl⟩⟩ : S.chartDilatation h') *
        algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') s) = gluingGenerator h' j hj := by
      apply Subtype.ext
      simp only [gluingGenerator, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      have e := congrArg (algebraMap (S.LocalizedParameterRing h') (Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') S.parameterVariable))) hw'
      rw [map_mul] at e
      rw [← e]
      ring
    have k1 := congrArg G1 em
    have k2 := congrArg G2 em
    rw [map_mul] at k1 k2
    exact eq_of_mul_eq_of_isUnit (hu s hs) k1 k2 (hP _) (hG j hj)
  | algebraMap r =>
    have e : algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') r = ⟨algebraMap (S.LocalizedParameterRing h') _ r, Subalgebra.algebraMap_mem _ r⟩ :=
      Subtype.ext (Subalgebra.coe_algebraMap _ r)
    exact e ▸ hP r
  | add x y hx hy ihx ihy =>
    exact (map_add G1 ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) ihx ihy).trans (map_add G2 _ _).symm)
  | mul x y hx hy ihx ihy =>
    exact (map_mul G1 ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· * ·) ihx ihy).trans (map_mul G2 _ _).symm)

set_option maxHeartbeats 4000000 in
theorem chart_maps_agree {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0)
    (φ : S.DilatationPolynomialRing h →+* S.ChartLocalization h) (hφ : S.IsCoordinateCompatible h φ) (φ' : S.DilatationPolynomialRing h' →+* S.ChartLocalization h') (hφ' : S.IsCoordinateCompatible h' φ')
    (R : Subalgebra k S.AmbientFunctionField) (f : S.DilatationPolynomialRing h →+* R) (hf : ∀ z, (f z : S.AmbientFunctionField) = toField hh z)
    (f' : S.DilatationPolynomialRing h' →+* R) (hf' : ∀ z, (f' z : S.AmbientFunctionField) = toField hh' z) (hinv : (S.baseEmbedding h')⁻¹ ∈ R)
    {Λ' : Type u} [CommRing Λ'] (Y : R →+* Λ') (gg : S.ChartLocalization h →+* Λ') (hgg : gg.comp φ = Y.comp f)
    (lift' : S.ChartLocalization h' →+* Λ')
    (hl : ∀ x, lift' (algebraMap S.ParameterRing (S.ChartLocalization h') x) = gg (algebraMap S.ParameterRing (S.ChartLocalization h) x)) :
    lift'.comp φ' = Y.comp f' := by
  have hgφ : ∀ z, gg (φ z) = Y (f z) := fun z => RingHom.congr_fun hgg z
  have hP : ∀ p : S.ParameterPolynomialRing, lift' (φ' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') p)))) =
      Y (f' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') p)))) := fun p => by
    rw [hφ'.1, hl, ← hφ.1, hgφ]
    congr 1
    apply Subtype.ext
    rw [hf, hf', gluing_toFunctionField_C, gluing_toFunctionField_C]
  have hX : ∀ j, lift' (φ' (MvPolynomial.X j)) = Y (f' (MvPolynomial.X j)) := fun j => by
    rw [hφ'.2, hl, ← hφ.2, hgφ]
    congr 1
    apply Subtype.ext
    rw [hf, hf', gluing_toFunctionField_X, gluing_toFunctionField_X]
  have hG : ∀ j (hj : j ∈ S.gluingIdeal), lift' (φ' (MvPolynomial.C (gluingGenerator h' j hj))) =
      Y (f' (MvPolynomial.C (gluingGenerator h' j hj))) := by
    intro j hj
    have ef : f' (MvPolynomial.C (gluingGenerator h' j hj)) = f (MvPolynomial.C (gluingGenerator h j hj)) := by
      apply Subtype.ext; rw [hf, hf', gluingGenerator_toFunctionField_eq hh hh' j hj]
    rw [ef, ← hgφ]
    exact (localization_away_maps_eq_of_regular _ _ _ _ (MvPolynomial.isRegular_X.pow S.M) _ _ (smoothChart_gluingGenerator φ hφ j hj) (smoothChart_gluingGenerator φ' hφ' j hj)
      gg lift' (fun x => (hl x).symm)).symm
  have hPch : ∀ r : S.LocalizedParameterRing h', lift' (φ' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') r))) =
      Y (f' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') r))) := by
    have := IsLocalization.ringHom_ext (M := Submonoid.powers (MvPolynomial.rename Sum.inl h' : S.ParameterPolynomialRing))
      (S := S.LocalizedParameterRing h')
      (j := ((lift'.comp φ').comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h')))
      (k := ((Y.comp f').comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h')))
      (RingHom.ext fun p => hP p)
    exact fun r => RingHom.congr_fun this r
  have hunit : ∀ s ∈ Submonoid.powers (MvPolynomial.rename Sum.inl h' : S.ParameterPolynomialRing),
      IsUnit (Y (f' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h') (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') s))))) := by
    rintro s ⟨n, rfl⟩
    have e0 : ((f' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h')
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') (MvPolynomial.rename Sum.inl h')))) : R) : S.AmbientFunctionField) = S.baseEmbedding h' := by
      rw [hf', gluing_toFunctionField_C, S.polynomialEmbed_rename]
    have hu0 : IsUnit (f' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h') (S.chartDilatation h')
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') (MvPolynomial.rename Sum.inl h'))))) := by
      refine IsUnit.of_mul_eq_one (⟨(S.baseEmbedding h')⁻¹, hinv⟩ : R) (Subtype.ext ?_)
      rw [Subalgebra.coe_mul, e0]
      exact mul_inv_cancel₀ hh'
    simp only [map_pow]
    exact (hu0.map Y).pow n
  have hBB : ∀ bb : S.chartDilatation h', lift' (φ' (MvPolynomial.C bb)) = Y (f' (MvPolynomial.C bb)) := fun bb =>
    dilatation_ringHom_ext ((lift'.comp φ').comp MvPolynomial.C) ((Y.comp f').comp MvPolynomial.C) hPch hG hunit bb
  exact MvPolynomial.ringHom_ext hBB hX

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
