import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialityOfTaylorCoefficientIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_one (R : Subalgebra vk.integer K) : span R {1} = (R : Set K) := by
  ext x
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.smul_def, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) :
    span S (span R A) = span S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ span S A)
      (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]
    exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem hasCoeffsIn_of_eq_subst (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {σ σ' : Type} [Finite σ]
    {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K} {cc : σ → MvPowerSeries σ' K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc) (h : ∀ f, τ f = subst cc (τ' f))
    (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ' f)) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  intro f hf
  have := hSA.coefIn_subst (S := {1}) hc (by rw [span_one]; exact hk f hf)
  rw [span_one] at this
  rw [h]
  exact this

theorem mapsFieldOfDefinitionToPowerSeries_of_isTaylorMap (hTL : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hLC : IsLogChart π A e Q y W a₀)
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (hτ : IsTaylorMap (k := k) e y W 1 τ) : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by
  refine hTL (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) (Sum.elim (fun _ => true) fun _ => false) τ hτ.1 ?_ ?_
    (JacobianParameters.essFiniteType_of_fg_of_eq_div A hLC.1.1 hLC.1.2.1)
  · intro a
    rcases a with a | a | a
    · simp [hτ.2.1 a]
    · simp [hτ.2.2.1 a]
    · simp [hτ.2.2.2 a]
  · intro f
    have := JacobianParameters.isSeparable_adjoin_of_isLogChart π A e Q y W a₀ hLC
    exact @Algebra.IsSeparable.isSeparable _ _ _ _ _ this f

theorem exists_finite_taylorCoeffIdeal_eq_span_of_isLogChart (hB : SpecLocalizationProperties vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hTC : TaylorMapsDifferByReparam vk) (hCG : PointsOfLogChartGood vk) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique vk) (hTL : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk) (hCF : CoeffSpanFGOfFiniteLevel vk)
    (hMS : MoveOfLevelMapsToFiniteLevel vk) {π I : IdealSheaf vk K} {V : ModelSpace vk K}
    {A' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K}
    {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hLC : IsLogChart π A' e Q y W a₀) (hA'V : spec A' ⊆ V)
    (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hIV : IsCoherentIdealSheaf V I) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A' ∧ ∀ R' ∈ spec A', taylorCoeffIdeal π I R' = span R' T := by
  have hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' := hLC.1
  obtain ⟨τA, hτA, hkA⟩ := (hLogChartTaylorExistsUnique K π A' r c d e Q y W a₀ hLC).1 1
  have hkA' : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τA f) := hkA A'.one_mem
  obtain ⟨SI, hSIf, hSIA, -, hSI⟩ := hIV A' hA' hA'V
  have hG : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSet τA SI ⊆ A' := by
    rintro g ⟨f, hf, d, rfl⟩
    exact hkA' f (hSIA hf) d
  have hlev := mapsFieldOfDefinitionToPowerSeries_of_isTaylorMap hTL hLC τA hτA
  have hfin : ∃ T' : Set K, T'.Finite ∧ span A' T' = span A' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSet τA SI) := by
    have hf : ∀ f : K, ∃ T' : Set K, f ∈ SI →
        T'.Finite ∧ span A' T' = span A' (Set.range fun d => coeff d (τA f)) := fun f => by
      by_cases h : f ∈ SI
      · obtain ⟨T', h1, h2⟩ := hCF (Or.inr hA') (hMS τA hlev f) (hkA' f (hSIA h))
        exact ⟨T', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h' => absurd h' h⟩
    choose Tf hTf using hf
    have key1 : ∀ f ∈ SI, (Submodule.span A' (Tf f) : Submodule A' K) =
        Submodule.span A' (Set.range fun d => coeff d (τA f)) :=
      fun f hf => SetLike.coe_injective (hTf f hf).2
    refine ⟨⋃ f ∈ SI, Tf f, hSIf.biUnion fun f hf => (hTf f hf).1,
      congrArg (fun S : Submodule A' K => (S : Set K)) (le_antisymm ?_ ?_)⟩
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx
      have h1 : x ∈ Submodule.span A' (Tf f) := Submodule.subset_span hxf
      rw [key1 f hf] at h1
      exact Submodule.span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨f, hf, d, rfl⟩) h1
    · refine Submodule.span_le.2 ?_
      rintro g ⟨f, hf, d, rfl⟩
      have h1 : coeff d (τA f) ∈ Submodule.span A' (Set.range fun d => coeff d (τA f)) :=
        Submodule.subset_span ⟨d, rfl⟩
      rw [← key1 f hf] at h1
      exact Submodule.span_mono (Set.subset_biUnion_of_mem hf) h1
  obtain ⟨T, hTG, hTf, hT⟩ := hB.fin_span hfin hG
  refine ⟨T, hTf, hTG.trans hG, fun R' hR' => ?_⟩
  have hAR : A' ≤ R' := (hB.spec_iff.1 hR').2.1
  have hptR : IsPoint R' := hpt R' (hA'V hR')
  obtain ⟨C'', φ, -, -, -, -, -, -, hrel⟩ := hCG K π A' r c d e Q y W a₀ hLC R' hR'
  obtain ⟨τ'', hT''⟩ := exists_isIntegralTaylorMap hTP hptR C''
  obtain ⟨cc, hcc, hf⟩ := hrel τA τ'' hτA ⟨hT''.1, hT''.2.1⟩
  have hkR : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τA f) := hasCoeffsIn_of_eq_subst hSA hcc.1 hf hT''.2.2
  rw [taylorCoeffIdeal_eq_coeffSpan_of_isLogTranslation hSA hPowerSeriesExtensionProperties hTP hTC hptR (hπ R') C'' τ'' hT''.1 hT''.2.1, ← coeffSpan_eq_of_isReparametrization hSA hPowerSeriesExtensionProperties hcc hf,
    hSI R' hR']
  obtain ⟨h1, h2⟩ := hSA.coeffSpan_spanIn τA (S := SI) hkR hAR
  rw [h1, ← h2]
  show span R' (span A' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSet τA SI)) = span R' T
  rw [← hT, span_span_of_le hAR]

end TaylorCoefficientIdeals

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isCoherentIdealSheaf_taylorCoeffIdeal (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hTC : TaylorMapsDifferByReparam vk) (hGC : LogChartNearGoodPoint vk) (hCG : PointsOfLogChartGood vk) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique vk) (hTL : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk)
    (hCF : CoeffSpanFGOfFiniteLevel vk) (hMS : MoveOfLevelMapsToFiniteLevel vk) {π I : IdealSheaf vk K}
    {V : ModelSpace vk K} (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hgood : ∀ R ∈ V, HasLogCoordinates π R)
    (hIV : IsCoherentIdealSheaf V I) (hπV : IsCoherentIdealSheaf V π) : IsCoherentIdealSheaf V (taylorCoeffIdeal π I) := by
  intro chart hA0 hA0V
  obtain ⟨Sπ, hSπf, hSπA, -, hSπ⟩ := hπV chart hA0 hA0V
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated hB hG hV (W := spec chart) (fun R hR => ?_) chart hA0 subset_rfl
  obtain ⟨c⟩ := hgood R (hA0V hR)
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π chart R hA0 hR ⟨Sπ, hSπf, hSπA, hSπ⟩ c
  have hs0 : s ≠ 0 := hsU.2.1
  have hsp : spec (away chart s) ⊆ V := fun R' h =>
    hA0V ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 hsA hs0).1 h).1
  obtain ⟨T, hTf, hTA, hT⟩ := exists_finite_taylorCoeffIdeal_eq_span_of_isLogChart hB hSA hPowerSeriesExtensionProperties hTP hTC hCG hLogChartTaylorExistsUnique hTL hCF hMS hLC hsp hpt hπ hIV
  have hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (away chart s) := hLC.1
  have hRA' : R ∈ spec (away chart s) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 hsA hs0).2 ⟨hR, hsU⟩
  refine ⟨away chart s, T, hA', hRA', hTf, ⟨hTA, hT⟩, ?_⟩
  by_contra hne
  push_neg at hne
  have htop : (⊤ : Subalgebra vk.integer K) ∈ spec (away chart s) := hB.top hA'.2.1
  obtain ⟨SI, -, -, ⟨f, hfS, hf0⟩, hSI⟩ := hIV (away chart s) hA' hsp
  have hf : f ∈ I ⊤ := by
    rw [hSI ⊤ htop]
    exact Submodule.subset_span hfS
  have hf' := subset_taylorCoeffIdeal hSA (hasTaylorMap_of_hasLogCoordinates hTP (hpt ⊤ (hsp htop)) (hgood ⊤ (hsp htop))) hf
  rw [hT ⊤ htop] at hf'
  have hbot : Submodule.span (⊤ : Subalgebra vk.integer K) T = ⊥ := Submodule.span_eq_bot.2 hne
  have : f ∈ (Submodule.span (⊤ : Subalgebra vk.integer K) T : Set K) := hf'
  rw [hbot] at this
  exact hf0 (by simpa using this)

end TaylorCoefficientIdeals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
