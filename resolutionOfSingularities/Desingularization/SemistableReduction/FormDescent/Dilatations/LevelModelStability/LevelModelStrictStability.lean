import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_of_const_mem_radical (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m : K} {c : k} (hτ : IsDeformationMap τ)
    (hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R) (hm : m ∈ R) (hc : c ≠ 0) (hcm : algebraMap k K c ∈ radical R {m}) :
    ScalesByUnit R τ m := by
  obtain ⟨-, n, hn⟩ := hcm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = (algebraMap k K c) ^ n at hr
  have hrm : m * (r : K) = algebraMap k K (c ^ n) := by rw [map_pow, ← hr, mul_comm]
  have h0 : m * (r : K) ≠ 0 := by
    rw [hrm]
    exact (map_ne_zero _).2 (pow_ne_zero _ hc)
  refine hK.kmono τ hτ hlev hR hk hm r.2 h0 ?_
  rw [hrm]
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit.scalesByUnit_algebraMap τ R (c ^ n)

theorem mapsCoeffsInto_monomialIdeal (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {π J : IdealSheaf vk K} {c : k} (hτ : IsDeformationMap τ)
    (hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R) (hc : c ≠ 0) (hcπ : algebraMap k K c ∈ π R) (hJ : IsMonomialIdeal π J R) :
    MapsCoeffsInto τ (J R) := by
  have main : ∀ f ∈ span R (J R ∩ monomials π R), HasCoeffsIn (span R (J R ∩ monomials π R)) (τ f) := by
    refine hK.kspan τ hk fun m hm d => ?_
    obtain ⟨u, hu, -, hmu⟩ := scalesByUnit_of_const_mem_radical hK τ hτ hlev hR hk hm.2.1 hc (hm.2.2.2 hcπ)
    rw [hmu, coeff_C_mul, mul_comm]
    exact Submodule.smul_mem _ (⟨coeff d u, hu d⟩ : R) (Submodule.subset_span hm)
  intro f hf d
  have e : J R = span R (J R ∩ monomials π R) := hJ
  rw [e] at hf ⊢
  exact main f hf d

theorem mapsCoeffsInto_span (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K} (hk : MapsCoeffsInto τ R) (hI : MapsCoeffsInto τ I) :
    MapsCoeffsInto τ ((Submodule.span R I : Submodule R K) : Set K) :=
  hK.kspan τ hk fun f hf d => Submodule.subset_span (hI f hf d)

theorem mapsCoeffsInto_mul_add_pow (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I J : IdealSheaf vk K} (hk : MapsCoeffsInto τ R) (hI : MapsCoeffsInto τ (I R))
    (hJ : MapsCoeffsInto τ (J R)) : MapsCoeffsInto τ (idealMul I J R) ∧ MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J R) ∧ ∀ n, MapsCoeffsInto τ (idealPow I n R) := by
  classical
  refine ⟨?_, ?_, fun n => ?_⟩
  · refine hK.kspan τ hk ?_
    rintro f ⟨a, ha, b, hb, rfl⟩ d
    rw [map_mul, coeff_mul]
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨_, hI a ha _, _, hJ b hb _, rfl⟩
  · refine hK.kspan τ hk ?_
    rintro f (hf | hf) d
    · exact Submodule.subset_span (Or.inl (hI f hf d))
    · exact Submodule.subset_span (Or.inr (hJ f hf d))
  · induction n with
    | zero =>
      intro f hf d
      change f ∈ ((Submodule.span R (I R)) ^ 0 : Submodule R K) at hf
      change _ ∈ ((Submodule.span R (I R)) ^ 0 : Submodule R K)
      rw [pow_zero, Submodule.mem_one] at hf ⊢
      obtain ⟨r, rfl⟩ := hf
      exact ⟨⟨_, hk r r.2 d⟩, rfl⟩
    | succ n ih =>
      have := mapsCoeffsInto_submodule_mul τ ih (mapsCoeffsInto_span hK τ hk hI)
      intro f hf d
      change f ∈ ((Submodule.span R (I R)) ^ (n + 1) : Submodule R K) at hf
      change _ ∈ ((Submodule.span R (I R)) ^ (n + 1) : Submodule R K)
      rw [pow_succ] at hf ⊢
      exact this f hf d

end

theorem isStrictlyStable_mul_add_pow {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable L.valuation L.FormField) (hok : IsAdmissibleLevel A L) {V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    (hV' : ∀ S ∈ V', ∀ p, IsPresentationAt A L S p → PresentationPreserves L p (S : Set L.FormField)) {I J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hI : IsStrictlyStable A L V' I) (hJ : IsStrictlyStable A L V' J) :
    IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I J) ∧ IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J) ∧ ∀ n, IsStrictlyStable A L V' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow I n) := by
  have key : ∀ S ∈ V', ∀ p, ∀ h : IsPresentationAt A L S p, _ := fun S hS p h =>
    mapsCoeffsInto_mul_add_pow hK (levelMove L p (isPresentationOverForm_of_isPresentationAt hok h)) ((presentationPreserves_iff_mapsCoeffsInto L p _ _).1 (hV' S hS p h)) ((presentationPreserves_iff_mapsCoeffsInto L p _ _).1 (hI S hS p h))
      ((presentationPreserves_iff_mapsCoeffsInto L p _ _).1 (hJ S hS p h))
  exact ⟨fun S hS p h => (presentationPreserves_iff_mapsCoeffsInto L p _ _).2 (key S hS p h).1, fun S hS p h => (presentationPreserves_iff_mapsCoeffsInto L p _ _).2 (key S hS p h).2.1,
    fun n S hS p h => (presentationPreserves_iff_mapsCoeffsInto L p _ _).2 ((key S hS p h).2.2 n)⟩

theorem levelModelStrictStability_of_formValuationHypotheses (hO : GroundValuationHypotheses g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) : LevelModelStrictStability g := by
  intro A L 𝔰 hok hm
  have hl := hL L
  have hpts : ∀ S ∈ levelModel A L 𝔰, ∀ p, IsPresentationAt A L S p → PresentationPreserves L p (S : Set L.FormField) := fun S hS p h => presentationPreserves_of_mem_levelModel hO hs hl hok hm hS h
  refine ⟨hpts, ?_, ?_, ?_, ?_⟩
  · intro V' 𝔍 hV' hmono S hS p h
    have hp := isPresentationOverForm_of_isPresentationAt hok h
    have hπ : algebraMap L.E L.FormField L.subfieldUniformizer ∈ L.uniformizerIdeal S := Submodule.subset_span (Set.mem_singleton L.uniformizerForm)
    rw [presentationPreserves_iff_mapsCoeffsInto L p hp]
    exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_monomialIdeal (c := L.subfieldUniformizer) hl.keep (levelMove L p hp) (levelPresentation L p hp).id0 (levelPresentation L p hp).lev (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isPoint_of_mem_levelModel hO hs hl hok hm (hV' hS))
      ((presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (hpts S (hV' hS) p h)) (fun h0 => L.ne (congrArg Subtype.val h0)) hπ (hmono S hS)
  · intro V' 𝔍 𝔍' hV' h1 h2
    have := isStrictlyStable_mul_add_pow hl.keep hok (fun S hS => hpts S (hV' hS)) h1 h2
    exact ⟨this.1, this.2.1⟩
  · intro 𝔰' 𝔍 hm' _ h𝔍 S' hS' p h
    have hp := isPresentationOverForm_of_isPresentationAt hok h
    have hkS' := (presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (presentationPreserves_of_mem_levelModel hO hs hl hok hm' hS' h)
    have hloc := (hl.base.pt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isPoint_of_mem_levelModel hO hs hl hok hm' hS')).1
    rw [presentationPreserves_iff_mapsCoeffsInto L p hp]
    refine hl.keep.kspan (levelMove L p hp) hkS' ?_
    rintro f ⟨R, hR, hdom, hf⟩ d
    obtain ⟨S₁, hS₁, -, -, -, -, -, -, hd₁⟩ := id hR
    have hat : IsPresentationAt A L R p :=
      isPresentationAt_mono (isPresentationAt_of_dominates hs hl.base hl.var hok hS₁ hloc ⟨hd₁.1.trans hdom.1, hd₁.2.trans hdom.2⟩ h) hd₁.1
    exact Submodule.subset_span ⟨R, hR, hdom, (presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (h𝔍 R hR p hat) f hf d⟩
  · intro V' 𝔍 _ h𝔍 S hS p h
    have hp := isPresentationOverForm_of_isPresentationAt hok h
    rw [presentationPreserves_iff_mapsCoeffsInto L p hp]
    intro f hf d
    exact ⟨(presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (hpts S hS p h) f hf.1 d,
      fun R' hR' hle => (presentationPreserves_iff_mapsCoeffsInto L p hp _).1 (h𝔍 R' hR' p (isPresentationAt_mono h hle)) f (hf.2 R' hR' hle) d⟩

theorem isStrictlyStableMulAddPow_of_taylorExpansionStable (hO : GroundValuationHypotheses g) (hK : TaylorExpansionStableAtEveryLevel g) : IsStrictlyStableMulAddPow g := by
  intro A L V' I J hok hV' hI hJ
  exact isStrictlyStable_mul_add_pow (hK L) hok (fun S hS p h => keepsAtForm_points_of_presentationAt hO.base hO.var hO.tor hO.keep hok (hV' hS) h) hI hJ

theorem isGoodIdealClosedUnderOps_of_formValuationHypotheses (hO : GroundValuationHypotheses g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) (hI : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) : IsGoodIdealClosedUnderOps g := by
  intro A L 𝔰 Y hok hm hY I J h1 h2
  have hl := hL L
  have ops := isStrictlyStable_mul_add_pow hl.keep hok (fun S hS p h => presentationPreserves_of_mem_levelModel hO hs hl hok hm (hY.1 hS) h) h1.sst h2.sst
  have idl := (hI L.toDiscreteSubfieldOver).ops h1.idl h2.idl
  obtain ⟨n, hn⟩ := h1.pow
  obtain ⟨n', hn'⟩ := h2.pow
  refine ⟨⟨idl.1, ⟨n + n', fun S hS => ?_⟩, ops.1⟩, ⟨idl.2.1, ⟨n, fun S hS => ?_⟩, ops.2.1⟩, fun e => ⟨idl.2.2.1 e, ⟨n * e, fun S hS => ?_⟩, ops.2.2 e⟩⟩
  · rw [pow_add]
    exact Submodule.subset_span ⟨_, hn S hS, _, hn' S hS, rfl⟩
  · exact Submodule.subset_span (Or.inl (hn S hS))
  · rw [pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span (hn S hS)) e

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
