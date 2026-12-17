import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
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

namespace HahnSeriesPoints

theorem vanish_of_mem_span {k K : Type u} [Field k] [Field K] [Algebra k K] {B : Subalgebra k K} {Λ₀ : Type u} [CommRing Λ₀]
    [Algebra k Λ₀] (θ : B →ₐ[k] Λ₀) {S1 : Set K} (h1 : S1 ⊆ B) (hk : ∀ s (hs : s ∈ S1), θ ⟨s, h1 hs⟩ = 0)
    {x : K} (hx : x ∈ Submodule.span B S1) : ∃ hx' : x ∈ B, θ ⟨x, hx'⟩ = 0 := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact ⟨h1 hs, hk s hs⟩
  | zero => exact ⟨zero_mem B, by rw [show (⟨0, zero_mem B⟩ : B) = 0 from rfl, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx', ex⟩ := hx
    obtain ⟨hy', ey⟩ := hy
    refine ⟨add_mem hx' hy', ?_⟩
    have : (⟨x + y, add_mem hx' hy'⟩ : B) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [this, map_add, ex, ey, add_zero]
  | smul r x _ hx =>
    obtain ⟨hx', ex⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]
      exact mul_mem r.2 hx'
    · have : (⟨r • x, by rw [Subalgebra.smul_def]; exact mul_mem r.2 hx'⟩ : B) = r * ⟨x, hx'⟩ := by
        ext
        simp [Subalgebra.smul_def]
      rw [this, map_mul, ex, mul_zero]

theorem vanish_on_iff_of_spanIn_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {B : Subalgebra k K} {Λ₀ : Type u} [CommRing Λ₀]
    [Algebra k Λ₀] (θ : B →ₐ[k] Λ₀) {S1 S2 : Set K} (h1 : S1 ⊆ B) (h2 : S2 ⊆ B) (e : _root_.Desingularization.LogRegularModels.spanIn B S1 = _root_.Desingularization.LogRegularModels.spanIn B S2) :
    (∀ s (hs : s ∈ S1), θ ⟨s, h1 hs⟩ = 0) ↔ (∀ s (hs : s ∈ S2), θ ⟨s, h2 hs⟩ = 0) := by
  have e' : Submodule.span B S1 = Submodule.span B S2 := by
    unfold _root_.Desingularization.LogRegularModels.spanIn at e
    exact_mod_cast e
  constructor
  · intro hS s hs
    have hmem : s ∈ Submodule.span B S1 := e' ▸ Submodule.subset_span hs
    obtain ⟨_, hz⟩ := vanish_of_mem_span θ h1 hS hmem
    exact hz
  · intro hS s hs
    have hmem : s ∈ Submodule.span B S2 := e' ▸ Submodule.subset_span hs
    obtain ⟨_, hz⟩ := vanish_of_mem_span θ h2 hS hmem
    exact hz

theorem away_lift_comp {R Λ Λ' : Type u} [CommRing R] [CommRing Λ] [CommRing Λ'] (x : R) {f : R →+* Λ} (hu : IsUnit (f x))
    (g : Λ →+* Λ') (hu' : IsUnit ((g.comp f) x)) :
    IsLocalization.Away.lift (S := Localization.Away x) x hu' =
      g.comp (IsLocalization.Away.lift (S := Localization.Away x) x hu) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  ext r
  simp [RingHom.comp_apply, IsLocalization.Away.lift_eq]

end HahnSeriesPoints

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace ChartPoints

variable {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)

theorem toFunctionField_C (p : S.ParameterPolynomialRing) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = S.polynomialEmbed p := by
  unfold toField
  rw [MvPolynomial.eval₂Hom_C]
  unfold subringToField parameterAwayToField
  rw [RingHom.comp_apply]
  have hv : (S.chartDilatation h).val.toRingHom
      (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) =
      algebraMap (S.LocalizedParameterRing h) _
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p) :=
    (S.chartDilatation h).val.commutes _
  rw [hv, IsLocalization.Away.lift_eq]
  exact awayToField_algebraMap hh p

theorem toFunctionField_X (j : Fin S.jetData.rank) : toField hh (MvPolynomial.X j : S.DilatationPolynomialRing h) = S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
  unfold toField
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem toFunctionField_algebraMap (c : k) : toField hh (algebraMap k (S.DilatationPolynomialRing h) c) = algebraMap k S.AmbientFunctionField c := by
  have hc : algebraMap k (S.DilatationPolynomialRing h) c =
      MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.C c))) := by
    rw [MvPolynomial.algebraMap_apply]
    congr 1
  rw [hc, toFunctionField_C, ← MvPolynomial.algebraMap_eq]
  exact S.polynomialEmbed.commutes c

def toFunctionFieldAlgHom : S.DilatationPolynomialRing h →ₐ[k] S.AmbientFunctionField := { toField hh with commutes' := toFunctionField_algebraMap hh }

variable (b : S.DilatationPolynomialRing h)

def patchRestriction : S.DilatationPolynomialRing h →ₐ[k] localizedChart hh b := (toFunctionFieldAlgHom hh).codRestrict _ (toField_mem_localizedChart hh b)

theorem patchRestriction_val (z : S.DilatationPolynomialRing h) : (patchRestriction hh b z : S.AmbientFunctionField) = toField hh z := rfl

theorem constantEmbedding_mem_standardPatchRing (p : S.ParameterPolynomialRing) : S.polynomialEmbed p ∈ localizedChart hh b := by
  exact localizedAmbient_le_localizedChart hh b (ambient_le_localizedAmbient h (polynomialEmbed_mem_ambient S p))

theorem coord_mem_standardPatchRing (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate w ∈ localizedChart hh b := by
  rcases w with l | w
  · have e : S.ambientCoordinate (Sum.inl l) = S.polynomialEmbed (MvPolynomial.X (Sum.inl l)) := by
      unfold polynomialEmbed ambientCoordinate
      simp
    rw [e]
    exact constantEmbedding_mem_standardPatchRing hh b _
  rcases w with u | j
  · have e : S.ambientCoordinate (Sum.inr (Sum.inl u)) = S.polynomialEmbed (MvPolynomial.X (Sum.inr ())) := by
      unfold polynomialEmbed ambientCoordinate
      simp
    rw [e]
    exact constantEmbedding_mem_standardPatchRing hh b _
  · rw [← toFunctionField_X hh j]
    exact toField_mem_localizedChart hh b _

theorem isUnit_patchRestriction (hb : toField hh b ≠ 0) : IsUnit (patchRestriction hh b b) := by
  have hinv : (toField hh b)⁻¹ ∈ localizedChart hh b := by
    unfold localizedChart away
    exact Algebra.subset_adjoin (Or.inr rfl)
  refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ ?_
  ext
  simp only [Subalgebra.coe_mul, patchRestriction_val, Subalgebra.coe_one]
  exact mul_inv_cancel₀ hb

section

variable {hh b} (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
  {Λ₀ Λ' : Type u} [CommRing Λ₀] [Algebra k Λ₀] [CommRing Λ'] [Algebra k Λ']
  (θ : localizedChart hh b →ₐ[k] Λ₀) (ι : Λ₀ →ₐ[k] Λ') (ξ : S.ParameterRing →ₐ[k] Λ')
  (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))

theorem frame_constant_eq_of_compatible (hφ : S.IsCoordinateCompatible h φ)
    (hl : (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) (p : S.ParameterPolynomialRing) :
    ξ (S.parameterSubstitution p) = ι (θ ⟨S.polynomialEmbed p, constantEmbedding_mem_standardPatchRing hh b p⟩) := by
  have e := congrArg (fun F => F (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)))) hl
  simp only [RingHom.comp_apply] at e
  rw [hφ.1 p, IsLocalization.Away.lift_eq] at e
  have hz : patchRestriction hh b (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      ⟨S.polynomialEmbed p, constantEmbedding_mem_standardPatchRing hh b p⟩ :=
    Subtype.ext (by rw [patchRestriction_val, toFunctionField_C])
  simpa [hz] using e

theorem frame_tValue_eq_of_compatible (hφ : S.IsCoordinateCompatible h φ)
    (hl : (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) :
    S.tValue ξ = ι (θ ⟨S.tCoordinate, coord_mem_standardPatchRing hh b _⟩) := by
  have e := frame_constant_eq_of_compatible φ θ ι ξ hu hφ hl S.parameterVariable
  have hs : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by
    unfold parameterSubstitution parameterVariable
    simp
  have hz : (⟨S.polynomialEmbed S.parameterVariable, constantEmbedding_mem_standardPatchRing hh b _⟩ : localizedChart hh b) =
      ⟨S.tCoordinate, coord_mem_standardPatchRing hh b _⟩ :=
    Subtype.ext (polynomialEmbed_parameter S)
  rw [hs, hz] at e
  unfold tValue
  exact e

theorem frame_coord_eq_of_compatible (hφ : S.IsCoordinateCompatible h φ)
    (hl : (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) (l : Fin S.L) :
    S.constantValues ξ l = ι (θ ⟨S.ambientCoordinate (Sum.inl l), coord_mem_standardPatchRing hh b _⟩) := by
  have e := frame_constant_eq_of_compatible φ θ ι ξ hu hφ hl (MvPolynomial.X (Sum.inl l))
  have hs : S.parameterSubstitution (MvPolynomial.X (Sum.inl l)) =
      S.ofFraction (S.coefficientMap (MvPolynomial.X l)) + MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l)) := by
    unfold parameterSubstitution
    simp
  have hz : (⟨S.polynomialEmbed (MvPolynomial.X (Sum.inl l)), constantEmbedding_mem_standardPatchRing hh b _⟩ : localizedChart hh b) =
      ⟨S.ambientCoordinate (Sum.inl l), coord_mem_standardPatchRing hh b _⟩ :=
    Subtype.ext (by unfold polynomialEmbed ambientCoordinate; simp)
  rw [hs, hz] at e
  unfold constantValues coefficientMapValues aValues tValue
  rw [← e]
  simp

theorem frame_xValue_eq_of_compatible (hφ : S.IsCoordinateCompatible h φ)
    (hl : (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) (j : Fin S.jetData.rank) :
    S.xValues ξ j = ι (θ ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_standardPatchRing hh b _⟩) := by
  have e := congrArg (fun F => F (MvPolynomial.X j)) hl
  simp only [RingHom.comp_apply] at e
  rw [hφ.2 j, IsLocalization.Away.lift_eq] at e
  have hz : patchRestriction hh b (MvPolynomial.X j) =
      ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_standardPatchRing hh b _⟩ :=
    Subtype.ext (by rw [patchRestriction_val, toFunctionField_X])
  unfold xValues
  simpa [hz] using e

theorem inFrameLocus_of_chart [IsLocalRing Λ'] (hφ : S.IsCoordinateCompatible h φ)
    (hl : (IsLocalization.Away.lift _ hu).comp φ = (ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hD0 : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (hb𝔟 : b ∈ 𝔟) (hb : toField hh b ≠ 0)
    (hι : Function.Injective ι) (hN : θ ⟨S.tCoordinate, coord_mem_standardPatchRing hh b _⟩ ^ S.innerBound = 0) :
    S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔ ∀ z ∈ 𝔞, θ (patchRestriction hh b z) = 0 := by
  have ht : S.tValue ξ ^ S.innerBound = 0 := by
    rw [frame_tValue_eq_of_compatible φ θ ι ξ hu hφ hl, ← map_pow, hN, map_zero]
  rw [hD0 Λ' ξ hu ht, hl]
  have htop : Ideal.map ((ι : Λ₀ →+* Λ').comp ((θ.comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ₀) :
      S.DilatationPolynomialRing h →+* Λ₀)) 𝔟 = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hb𝔟)
    have hu' := ((isUnit_patchRestriction hh b hb).map θ).map ι
    simpa using hu'
  simp only [htop, and_true]
  constructor
  · intro hle z hz
    have h0 := hle hz
    rw [RingHom.mem_ker] at h0
    simp only [RingHom.comp_apply] at h0
    apply hι
    simpa using h0
  · intro hz z hza
    rw [RingHom.mem_ker]
    simp [hz z hza]

end

end ChartPoints

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
