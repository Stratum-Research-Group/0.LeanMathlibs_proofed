import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.ChartFamilies.ChartParameters
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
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
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

private theorem frameChart_aux_integral {𝕜 R L F : Type u} [Field 𝕜] [CommRing R] [CommRing L] [Algebra R L]
    [Field F] {_ : Algebra 𝕜 F} (N : Subalgebra 𝕜 F) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N)
    (θ : L →+* F) (R0 : Subalgebra R L) (hR0 : ∀ y ∈ R0, θ y ∈ N) (y : L) (hy : IsIntegral R0 y) : θ y ∈ N := by
  apply hN
  let φ : R0 →+* N := (θ.comp R0.val.toRingHom).codRestrict N.toSubsemiring (fun r => hR0 r.1 r.2)
  exact IsIntegral.map_of_comp_eq φ θ (by ext r; rfl) hy

private theorem frameChart_aux_agree {R F : Type u} [CommRing R] [Field F] (x : R) (ee : R →+* F) (hx : ee x ≠ 0)
    (T₀ : Subalgebra R (Localization.Away x)) (ρ : T₀ →+* F) (hρ : ∀ a, ρ (algebraMap R T₀ a) = ee a) (c : T₀) :
    ρ c = IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr hx) (c : Localization.Away x) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers x) (c : Localization.Away x)
  obtain ⟨n, hn⟩ := s.2
  have hs' : c * algebraMap R T₀ s = algebraMap R T₀ a := Subtype.ext hs
  have hne : ee s ≠ 0 := by rw [← hn, map_pow]; exact pow_ne_zero _ hx
  apply mul_right_cancel₀ hne
  calc ρ c * ee s = ρ (c * algebraMap R T₀ s) := by rw [map_mul, hρ]
    _ = ee a := by rw [hs', hρ]
    _ = IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr hx) (algebraMap R (Localization.Away x) a) :=
        (IsLocalization.Away.lift_eq x _ a).symm
    _ = IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr hx) (c : Localization.Away x) * ee s := by
        rw [← hs, map_mul, IsLocalization.Away.lift_eq]

private theorem frameChart_aux_chart {𝕜 B R F : Type u} [Field 𝕜] [CommRing B] [Algebra 𝕜 B]
    {Fm : GenericallySmoothFamily 𝕜 B} [CommRing R] {_ : Algebra 𝕜 R} (E : EtaleCoordinateChart Fm R)
    (n M₄ M : ℕ) (g₀ : Fin E.codim → R) (J : Fin E.codim ↪ Fin E.numCoords)
    [Field F] {_ : Algebra 𝕜 F} (N : Subalgebra 𝕜 F) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N)
    (ee : R →+* F) (hTδ : ee (E.parameter * E.jacobianDet g₀ J) ≠ 0) (hE : ∀ e, ee e ∈ N)
    (hI : ∀ x ∈ E.vanishingIdeal M₄, ee x / ee E.parameter ^ M₄ ∈ N)
    (hJ : ∀ x ∈ E.jacobianIdeal n, ee x / ee (E.jacobianDet g₀ J) ∈ N)
    (hNN : ∀ x ∈ E.newtonIdeal n, ee x / (ee E.parameter ^ M * ee (E.jacobianDet g₀ J)) ∈ N)
    (c : Localization.Away (E.parameter * E.jacobianDet g₀ J)) (hc : c ∈ E.ambientChartAt n M₄ M g₀ J) :
    IsLocalization.Away.lift (E.parameter * E.jacobianDet g₀ J) (isUnit_iff_ne_zero.mpr hTδ) c ∈ N := by
  classical
  have hpδ : ee E.parameter * ee (E.jacobianDet g₀ J) ≠ 0 := by rwa [← map_mul]
  have hp : ee E.parameter ≠ 0 := left_ne_zero_of_mul hpδ
  have hδ : ee (E.jacobianDet g₀ J) ≠ 0 := right_ne_zero_of_mul hpδ
  have hp1 : ee E.parameter * (ee E.parameter)⁻¹ = 1 := mul_inv_cancel₀ hp
  have hδM : ∀ m : ℕ, ee (E.jacobianDet g₀ J) ^ m * (ee (E.jacobianDet g₀ J))⁻¹ ^ m = 1 := fun m => by
    rw [← mul_pow, mul_inv_cancel₀ hδ, one_pow]
  have hθ : ∀ a, IsLocalization.Away.lift (E.parameter * E.jacobianDet g₀ J) (isUnit_iff_ne_zero.mpr hTδ)
      (algebraMap R (Localization.Away (E.parameter * E.jacobianDet g₀ J)) a) = ee a :=
    fun a => IsLocalization.Away.lift_eq _ _ a
  have hθu : IsLocalization.Away.lift (E.parameter * E.jacobianDet g₀ J) (isUnit_iff_ne_zero.mpr hTδ)
      (IsLocalization.Away.invSelf (S := Localization.Away (E.parameter * E.jacobianDet g₀ J)) (E.parameter * E.jacobianDet g₀ J)) =
      (ee (E.parameter * E.jacobianDet g₀ J))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (E.parameter * E.jacobianDet g₀ J))
      (E.parameter * E.jacobianDet g₀ J)
    have h2 := congrArg (IsLocalization.Away.lift (E.parameter * E.jacobianDet g₀ J) (isUnit_iff_ne_zero.mpr hTδ)) h1
    rw [map_mul, map_one, hθ] at h2
    exact h2
  simp only [EtaleCoordinateChart.ambientChartAt, EtaleCoordinateChart.ambientChart,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hc
  refine frameChart_aux_integral N hN _ _ ?_ c hc
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n', hn', rfl⟩
    · convert hI i hi using 1
      simp only [map_mul, map_pow, hθ, hθu]
      linear_combination (ee i * (ee E.parameter)⁻¹ ^ M₄) * hδM M₄
    · convert hJ j hj using 1
      simp only [map_mul, hθ, hθu]
      linear_combination (ee j * (ee (E.jacobianDet g₀ J))⁻¹) * hp1
    · convert hNN n' hn' using 1
      simp only [map_mul, map_pow, hθ, hθu]
      linear_combination (ee n' * (ee E.parameter)⁻¹ ^ M * (ee (E.jacobianDet g₀ J))⁻¹ *
        (ee (E.jacobianDet g₀ J) ^ M * (ee (E.jacobianDet g₀ J))⁻¹ ^ M)) * hp1 +
        (ee n' * (ee E.parameter)⁻¹ ^ M * (ee (E.jacobianDet g₀ J))⁻¹) * hδM M
  | algebraMap r => rw [hθ]; exact hE r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private theorem frameChart_aux_frame {𝕜 T₀ : Type u} {σ : Type*} [Field 𝕜] [CommRing T₀] (D : MvPolynomial σ T₀)
    [IsDomain (Localization.Away D)] {_ : Algebra 𝕜 (FractionRing (Localization.Away D))}
    (N : Subalgebra 𝕜 (FractionRing (Localization.Away D)))
    (hC : ∀ c : T₀, ((algebraMap (Localization.Away D) (FractionRing (Localization.Away D))).comp
      ((algebraMap (MvPolynomial σ T₀) (Localization.Away D)).comp MvPolynomial.C)) c ∈ N)
    (hZ : ∀ z, algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ T₀) (Localization.Away D) (MvPolynomial.X z)) ∈ N)
    (hD : (algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ T₀) (Localization.Away D) D))⁻¹ ∈ N) :
    ∀ y : Localization.Away D, algebraMap (Localization.Away D) (FractionRing (Localization.Away D)) y ∈ N := by
  intro y
  have hpoly : ∀ p : MvPolynomial σ T₀, algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ T₀) (Localization.Away D) p) ∈ N := by
    intro p
    induction p using MvPolynomial.induction_on
    next c => exact hC c
    next p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    next p z hp => rw [map_mul, map_mul]; exact mul_mem hp (hZ z)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers D) y
  obtain ⟨n, hn⟩ := s.2
  have h0 : algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ T₀) (Localization.Away D) D) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit D).map _).ne_zero
  have key : algebraMap (Localization.Away D) (FractionRing (Localization.Away D)) y =
      algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
        (algebraMap (MvPolynomial σ T₀) (Localization.Away D) p) *
      ((algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
        (algebraMap (MvPolynomial σ T₀) (Localization.Away D) D))⁻¹) ^ n := by
    rw [← hs, ← hn, map_pow, map_mul, map_pow, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h0)]
  rw [key]
  exact mul_mem (hpoly p) (pow_mem hD n)

private theorem frameChart_aux_all {𝕜 B R : Type u} {σ : Type} [Field 𝕜] [CommRing B] [Algebra 𝕜 B]
    {Fm : GenericallySmoothFamily 𝕜 B} [CommRing R] {_ : Algebra 𝕜 R} (E : EtaleCoordinateChart Fm R)
    (n M₄ M : ℕ) (g₀ : Fin E.codim → R) (J : Fin E.codim ↪ Fin E.numCoords)
    (D : MvPolynomial σ (E.ambientChartAt n M₄ M g₀ J)) [IsDomain (Localization.Away D)]
    {_ : Algebra 𝕜 (FractionRing (Localization.Away D))} (N : Subalgebra 𝕜 (FractionRing (Localization.Away D)))
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N)
    (ee : R →+* FractionRing (Localization.Away D))
    (hTδ : ee (E.parameter * E.jacobianDet g₀ J) ≠ 0)
    (hee : ∀ e, ee e = algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ (E.ambientChartAt n M₄ M g₀ J)) (Localization.Away D)
        (MvPolynomial.C (algebraMap R (E.ambientChartAt n M₄ M g₀ J) e))))
    (hE : ∀ e, ee e ∈ N)
    (hI : ∀ x ∈ E.vanishingIdeal M₄, ee x / ee E.parameter ^ M₄ ∈ N)
    (hJ : ∀ x ∈ E.jacobianIdeal n, ee x / ee (E.jacobianDet g₀ J) ∈ N)
    (hNN : ∀ x ∈ E.newtonIdeal n, ee x / (ee E.parameter ^ M * ee (E.jacobianDet g₀ J)) ∈ N)
    (hZ : ∀ z, algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ (E.ambientChartAt n M₄ M g₀ J)) (Localization.Away D) (MvPolynomial.X z)) ∈ N)
    (hD : (algebraMap (Localization.Away D) (FractionRing (Localization.Away D))
      (algebraMap (MvPolynomial σ (E.ambientChartAt n M₄ M g₀ J)) (Localization.Away D) D))⁻¹ ∈ N) :
    ∀ y : Localization.Away D, algebraMap (Localization.Away D) (FractionRing (Localization.Away D)) y ∈ N := by
  refine frameChart_aux_frame D N (fun c => ?_) hZ hD
  rw [frameChart_aux_agree _ ee hTδ _ _ (fun e => (hee e).symm) c]
  exact frameChart_aux_chart E n M₄ M g₀ J N hN ee hTδ hE hI hJ hNN c.1 c.2

theorem frameChart_le_normal [IsDomain (S.FrameChartAlgebra TA g Jm)] (N : Subalgebra k (S.FrameChartField TA g Jm)) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N)
    (ee : S.TubeRing i j →+* S.FrameChartField TA g Jm)
    (hee : ∀ e, ee e = algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.toFrameChartAlgebra TA g Jm e))
    (hTδ : ee (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) ≠ 0)
    (hE : ∀ e, ee e ∈ N)
    (hI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, ee x / ee TA.embeddingData.parameter ^ S.innerBound ∈ N)
    (hJ : ∀ x ∈ TA.embeddingData.jacobianIdeal S.tubeLevel, ee x / ee (TA.embeddingData.jacobianDet g Jm) ∈ N)
    (hNN : ∀ x ∈ TA.embeddingData.newtonIdeal S.tubeLevel, ee x / (ee TA.embeddingData.parameter ^ S.M * ee (TA.embeddingData.jacobianDet g Jm)) ∈ N)
    (hZ : ∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ N)
    (hD : (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
      (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ N) :
    ∀ y : S.FrameChartAlgebra TA g Jm, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) y ∈ N := by
  exact frameChart_aux_all TA.embeddingData S.tubeLevel S.innerBound S.M g Jm
    (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)) N hN ee hTδ hee hE hI hJ hNN hZ hD

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
