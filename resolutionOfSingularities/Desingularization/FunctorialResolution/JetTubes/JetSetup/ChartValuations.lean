import Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing.CommonCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.StandardPatchRings
import Desingularization.FunctorialResolution.JetTubes.HahnSeriesPoints.SmoothLifts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

set_option maxHeartbeats 1600000 in
theorem dilatationPolynomialRing_ringHom_ext (h : MvPolynomial (Fin S.L) k) {D : Type u} [CommRing D] [IsDomain D] (f g : S.DilatationPolynomialRing h →+* D)
    (h1 : ∀ p : S.ParameterPolynomialRing, f (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      g (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))))
    (h2 : ∀ j, f (MvPolynomial.X j) = g (MvPolynomial.X j)) (hT : f (S.chartParameter h) ≠ 0) : f = g := by
  apply MvPolynomial.ringHom_ext _ h2
  have hL : ∀ a : S.LocalizedParameterRing h,
      f (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a)) =
      g (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a)) := by
    have key := IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.rename Sum.inl h))
      (j := f.comp (MvPolynomial.C.comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))))
      (k := g.comp (MvPolynomial.C.comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))))
      (RingHom.ext fun p => h1 p)
    exact fun a => RingHom.congr_fun key a
  have hTt : f (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) ≠ 0 := hT
  rintro ⟨x, hx⟩
  have hx' := hx
  unfold JetSetup.chartDilatation dilatation at hx'
  revert hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    intro hy'
    have e : (⟨_, hy'⟩ : S.chartDilatation h) *
        (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
          (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ S.M =
        algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) c := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
      rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf,
        one_pow, mul_one]
    have hfe := congrArg (fun r => f (MvPolynomial.C r)) e
    have hge := congrArg (fun r => g (MvPolynomial.C r)) e
    simp only [map_mul, map_pow] at hfe hge
    rw [← hL (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable), ← hL c] at hge
    exact mul_right_cancel₀ (pow_ne_zero S.M hTt) (hfe.trans hge.symm)
  | algebraMap a =>
    intro _
    exact hL a
  | add y z hy hz ihy ihz =>
    intro hyz
    have e : (⟨y + z, hyz⟩ : S.chartDilatation h) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, MvPolynomial.C_add, map_add f, map_add g, ihy hy, ihz hz]
  | mul y z hy hz ihy ihz =>
    intro hyz
    have e : (⟨y * z, hyz⟩ : S.chartDilatation h) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [e, MvPolynomial.C_mul, map_mul f, map_mul g, ihy hy, ihz hz]

private lemma le_away_self' {K' : Type u} [Field K'] [Algebra k K'] (B : Subalgebra k K') (f : K') :
    B ≤ away B f := fun _ hx => by
  unfold away
  exact Algebra.subset_adjoin (Or.inl hx)

private lemma inv_mem_away_self' {K' : Type u} [Field K'] [Algebra k K'] (B : Subalgebra k K') (f : K') :
    f⁻¹ ∈ away B f := by
  unfold away
  exact Algebra.subset_adjoin (Or.inr rfl)

private lemma le_normalization_self' {K' : Type u} [Field K'] [Algebra k K'] (B : Subalgebra k K') :
    B ≤ LogRegularModels.normalization B := fun x hx => by
  unfold LogRegularModels.normalization
  exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

private lemma baseAlgebra_le_localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    (b : S.DilatationPolynomialRing h) : S.baseAlgebra ≤ localizedChart hh b := fun _ hx => by
  unfold localizedChart
  exact le_away_self' _ _ (le_away_self' _ _ (le_normalization_self' _ hx))

theorem constantEmbedding_mem_chartPointSubalgebra' {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (p : S.ParameterPolynomialRing) :
    S.polynomialEmbed p ∈ localizedChart hh b := by
  exact baseAlgebra_le_localizedChart hh b (S.polynomialEmbed_mem_ambient p)

theorem transverseCoordinate_mem_chartPointSubalgebra {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (j : Fin S.jetData.rank) :
    S.ambientCoordinate (Sum.inr (Sum.inr j)) ∈ localizedChart hh b := by
  exact baseAlgebra_le_localizedChart hh b (by
    unfold JetSetup.baseAlgebra
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))

theorem chartEmbedding_inv_mem_chartPointSubalgebra {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) :
    (S.baseEmbedding h)⁻¹ ∈ localizedChart hh b := by
  unfold localizedChart
  exact le_away_self' _ _ (inv_mem_away_self' _ _)

private lemma toField_C_algebraMap_algebraMap {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    (p : S.ParameterPolynomialRing) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = S.polynomialEmbed p := by
  simp [toField, subringToField, parameterAwayToField, IsLocalization.Away.lift_eq, awayToField_algebraMap]

private lemma toField_X' {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (j : Fin S.jetData.rank) :
    toField hh (MvPolynomial.X j) = S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
  simp [toField]

set_option maxHeartbeats 1600000 in
theorem chart_valuations_compatible {P : Subalgebra k S.AmbientFunctionField} {κ : Type u} [Field κ] [Algebra k κ] (w : P →ₐ[k] HahnRing κ)
    {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0) (b : S.DilatationPolynomialRing h) (b' : S.DilatationPolynomialRing h')
    (hP1 : localizedChart hh b ≤ P) (hP2 : localizedChart hh' b' ≤ P) (hTP : S.tCoordinate ∈ P) (hT : w ⟨S.tCoordinate, hTP⟩ ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} (hL' : S.IsCoordinateCompatible h' φ')
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hξ : ∀ z, (IsLocalization.Away.lift _ hu).comp φ z = w ⟨toField hh z, hP1 (toField_mem_localizedChart hh b z)⟩) :
    ∃ hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))),
      ∀ z, (IsLocalization.Away.lift _ hu').comp φ' z = w ⟨toField hh' z, hP2 (toField_mem_localizedChart hh' b' z)⟩ := by
  have wcongr : ∀ (a c : S.AmbientFunctionField) (ha : a ∈ P) (hc : c ∈ P), a = c → w ⟨a, ha⟩ = w ⟨c, hc⟩ := by
    rintro a c ha hc rfl
    rfl
  have key : ∀ (p : S.ParameterPolynomialRing) (hp : S.polynomialEmbed p ∈ P),
      ξ (S.parameterSubstitution p) = w ⟨_, hp⟩ := by
    intro p hp
    have e := hξ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)))
    rw [RingHom.comp_apply, hL.1 p, IsLocalization.Away.lift_eq] at e
    rw [← wcongr _ _ _ hp (toField_C_algebraMap_algebraMap hh p)]
    exact e
  have hX : ∀ (j : Fin S.jetData.rank) (hj : S.ambientCoordinate (Sum.inr (Sum.inr j)) ∈ P),
      ξ (MvPolynomial.X (some (Sum.inr j))) = w ⟨_, hj⟩ := by
    intro j hj
    have e := hξ (MvPolynomial.X j)
    rw [RingHom.comp_apply, hL.2 j, IsLocalization.Away.lift_eq] at e
    rw [← wcongr _ _ _ hj (toField_X' hh j)]
    exact e
  have memP : ∀ p, S.polynomialEmbed p ∈ P := fun p =>
    hP2 (baseAlgebra_le_localizedChart hh' b' (S.polynomialEmbed_mem_ambient p))
  have memX : ∀ j, S.ambientCoordinate (Sum.inr (Sum.inr j)) ∈ P := fun j =>
    hP2 (transverseCoordinate_mem_chartPointSubalgebra hh' b' j)
  have hinv : (S.baseEmbedding h')⁻¹ ∈ P := hP2 (chartEmbedding_inv_mem_chartPointSubalgebra hh' b')
  have hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))) := by
    have e : (⟨S.polynomialEmbed (MvPolynomial.rename Sum.inl h'), memP _⟩ : P) * ⟨_, hinv⟩ = 1 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, polynomialEmbed_rename]
      exact mul_inv_cancel₀ hh'
    have hm : w ⟨_, memP (MvPolynomial.rename Sum.inl h')⟩ * w ⟨_, hinv⟩ = 1 := by
      rw [← map_mul w, e, map_one]
    rw [key _ (memP _)]
    exact ⟨⟨_, _, hm, by rw [mul_comm]; exact hm⟩, rfl⟩
  refine ⟨hu', ?_⟩
  have hext := dilatationPolynomialRing_ringHom_ext h' ((IsLocalization.Away.lift _ hu').comp φ')
    ((w : P →+* HahnRing κ).comp
      (RingHom.codRestrict (toField hh') P (fun z => hP2 (toField_mem_localizedChart hh' b' z)))) ?_ ?_ ?_
  · intro z
    exact RingHom.congr_fun hext z
  · intro p
    rw [RingHom.comp_apply, hL'.1 p, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    exact (key p (memP p)).trans (wcongr _ _ _ _ (toField_C_algebraMap_algebraMap hh' p).symm)
  · intro j
    rw [RingHom.comp_apply, hL'.2 j, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    exact (hX j (memX j)).trans (wcongr _ _ _ _ (toField_X' hh' j).symm)
  · show (IsLocalization.Away.lift _ hu') (φ' (MvPolynomial.C (algebraMap _ (S.chartDilatation h')
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h') S.parameterVariable)))) ≠ 0
    rw [hL'.1, IsLocalization.Away.lift_eq]
    have e : (ξ : S.ParameterRing →+* HahnRing κ) (S.parameterSubstitution S.parameterVariable) = w ⟨_, hTP⟩ :=
      (key _ (memP _)).trans (wcongr _ _ _ _ S.polynomialEmbed_parameter)
    exact fun h0 => hT (e.symm.trans h0)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
