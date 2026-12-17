import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BasisTorusInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BasisTorusFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem mapsCoeffsInto_span_expansion_of_basisTorus (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : TorusGrading vk K j)
    (tor : LocalPresentation vk K) (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)]
    (t : ∀ a, PowerSeriesHom vk K (σ a)) (x : ∀ a, σ a) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) (hV : IsPurelyTranscendentalBy K₀.val χ)
    (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0) (hχ : ∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∀ (R : Subalgebra vk.integer K) (I : Set K), (∀ a, MapsCoeffsInto (t a) (span R I)) → MapsCoeffsInto tor.τ (span R I) := by
  intro R I hk
  obtain ⟨E, c, hc, hcR, hsub, hkeep, -⟩ := exists_compSubst_eq_expansion hA hB G tor K₀ χ t x hT hV hK₀ hχ ht
  intro f hf
  rw [hsub, AdjoinVariablesLocalization.compSubst_apply]
  exact hA.coefIn_subst (R := R) (fun b => ⟨hcR R b, hc b⟩) (hkeep R I hk f hf)

theorem exists_torusPresentation_factorization (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) :
    ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation vk K), IsPurelyTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
      (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (χ a)) ∧
      (∀ a, IsTorusPresentation (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).HasGroupLaw ∧ (t a).T = 1 ∧
        (∀ η : SeminormPoint vk K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
        (∀ S R : Subalgebra vk.integer K, G.IsHomogeneousSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsInHenselization R S (t a).τ) ∧
        ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit (⊥ : Subalgebra vk.integer K) (t a).τ f) ∧
      ∀ R : Subalgebra vk.integer K, (∀ a, MapsCoeffsInto (t a).τ R) → MapsCoeffsInto tor.τ R ∧
        (∀ I : Set K, (∀ a, MapsCoeffsInto (t a).τ (span R I)) → MapsCoeffsInto tor.τ (span R I)) ∧
        ∀ x, (∀ a, ScalesByUnit R (t a).τ x) → ScalesByUnit R tor.τ x := by
  have hK₀ : ∀ f ∈ adjoinDegreeZero G, f ∈ G.pc 0 := fun f hf => mem_component_zero_of_mem_adjoin_component_zero G f hf
  have hχ : ∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (basisWeightElement G a) := fun a => ⟨basisWeight G a, basisWeightElement_mem_component G a⟩
  have ht : ∀ a, (∀ f ∈ adjoinDegreeZero G, basisTorus G hB a f = C f) ∧ ∀ a', basisTorus G hB a (basisWeightElement G a') =
      if a' = a then C (basisWeightElement G a') * (1 + X ((fun _ => (0 : Fin 1)) a)) else C (basisWeightElement G a') :=
    fun a => ⟨basisTorus_apply_of_mem_adjoinDegreeZero G hB a, basisTorus_basisWeightElement G hB a⟩
  have hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ := tor.lev.imp fun _ h => h.1
  have hL : ∀ a, MapsFieldOfDefinitionToPowerSeries vk (basisTorus G hB a) := fun a => mapsFieldOfDefinitionToPowerSeries_basisTorus G hB a hlev
  refine ⟨weightLatticeRank G, basisWeightElement G, fun a => basisTorusPresentation G hB a (hL a), isPurelyTranscendentalBy_basisWeightElement G, hχ, fun a => ⟨⟨(0 : Fin 1), basisTorus_apply_of_mem_adjoinDegreeZero G hB a, basisTorus_basisWeightElement G hB a⟩, hasGroupLaw_basisTorusPresentation hA hB G a (hL a), rfl,
    fun η hη hfix => isInvariantUnderUnitPolydisc_basisTorus G hB hWeightedBoundProperties hA a tor hT η hη hfix, fun S R hS hSR _ => isInHenselization_basisTorus G hA hB a S R hS hSR hlev,
    fun f hf => scalesByUnit_basisTorus G hA hB a f hf⟩, fun R hk => ⟨?_, ?_, ?_⟩⟩
  · have := mapsCoeffsInto_span_expansion_of_basisTorus hA hB G tor (adjoinDegreeZero G) (basisWeightElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPurelyTranscendentalBy_basisWeightElement G) hK₀ hχ ht
      R {1} (fun a => by rw [span_one_eq]; exact hk a)
    rwa [span_one_eq] at this
  · intro I hI
    exact mapsCoeffsInto_span_expansion_of_basisTorus hA hB G tor (adjoinDegreeZero G) (basisWeightElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPurelyTranscendentalBy_basisWeightElement G) hK₀ hχ ht
      R I hI
  · intro x hx
    obtain ⟨E, c, hc, hcR, hsub, -, hsc⟩ :=
      exists_compSubst_eq_expansion hA hB G tor (adjoinDegreeZero G) (basisWeightElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPurelyTranscendentalBy_basisWeightElement G) hK₀ hχ ht
    have h1 := hsc R x hk hx
    have h2 := AdjoinVariablesLocalization.scalesByUnit_compSubst hA c hc (hcR R) E h1
    obtain ⟨u, hu, hu1, hE⟩ := h2
    exact ⟨u, hu, hu1, by rw [hsub]; exact hE⟩
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
