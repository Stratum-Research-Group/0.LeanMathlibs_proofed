import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BasisTorusCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem expansion_preserves_spanIn_of_forall_preserves (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : TorusGrading k K j)
    (tor : LocalPresentation k K) (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)]
    (t : ∀ a, PowerSeriesHom k K (σ a)) (x : ∀ a, σ a) (hT : IsTorusPresentation G tor) (hV : IsPureTranscendentalBy K₀.val χ)
    (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0) (hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∀ (R : Subalgebra k K) (I : Set K), (∀ a, Preserves (t a) (spanIn R I)) → Preserves tor.τ (spanIn R I) := by
  intro R I hk
  obtain ⟨E, c, hc, hcR, hsub, hkeep, -⟩ := exists_expansion_eq_compSubst_of_isTorusPresentation hA hB G tor K₀ χ t x hT hV hK₀ hχ ht
  intro f hf
  rw [hsub, LocalRingAtCenter.compSubst_apply]
  exact hA.coefIn_subst (R := R) (fun b => ⟨hcR R b, hc b⟩) (hkeep R I hk f hf)

theorem exists_torusFamily_of_isTorusPresentation [Desingularization.LogResolution.FFiniteCharPos k] (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) :
    ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
      (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a)) ∧
      (∀ a, IsTorusFamily (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
        (∀ η : SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
        (∀ S R : Subalgebra k K, G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S (t a).τ) ∧
        ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) (t a).τ f) ∧
      ∀ R : Subalgebra k K, (∀ a, Preserves (t a).τ R) → Preserves tor.τ R ∧
        (∀ I : Set K, (∀ a, Preserves (t a).τ (spanIn R I)) → Preserves tor.τ (spanIn R I)) ∧
        ∀ x, (∀ a, IsUnitMultiple R (t a).τ x) → IsUnitMultiple R tor.τ x := by
  have hK₀ : ∀ f ∈ degreeZeroAdjoin G, f ∈ G.pc 0 := fun f hf => mem_component_zero_of_mem_adjoin G f hf
  have hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (basisCharacter G a) := fun a => ⟨basisWeight G a, basisCharacter_mem_component G a⟩
  have ht : ∀ a, (∀ f ∈ degreeZeroAdjoin G, basisTorus G hB a f = C f) ∧ ∀ a', basisTorus G hB a (basisCharacter G a') =
      if a' = a then C (basisCharacter G a') * (1 + X ((fun _ => (0 : Fin 1)) a)) else C (basisCharacter G a') :=
    fun a => ⟨basisTorus_apply_of_mem_degreeZeroAdjoin G hB a, basisTorus_basisCharacter G hB a⟩
  refine ⟨weightRank G, basisCharacter G, basisTorusPres G hB, isPureTranscendentalBy_basisCharacter G, hχ, fun a => ⟨⟨(0 : Fin 1), basisTorus_apply_of_mem_degreeZeroAdjoin G hB a, basisTorus_basisCharacter G hB a⟩, isGroupLaw_basisTorusPres hA hB G a, rfl,
    fun η hη hfix => basisTorus_isInvariantUnderUnitPolydisc G hB hGaussBoundRules hA a tor hT η hη hfix, fun S R hS hSR _ => basisTorus_isCarriedBy G hA hB a S R hS hSR,
    fun f hf => basisTorus_isUnitMultiple_of_isHomogeneous G hB a f hf⟩, fun R hk => ⟨?_, ?_, ?_⟩⟩
  · have := expansion_preserves_spanIn_of_forall_preserves hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
      R {1} (fun a => by rw [spanIn_singleton_one]; exact hk a)
    rwa [spanIn_singleton_one] at this
  · intro I hI
    exact expansion_preserves_spanIn_of_forall_preserves hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
      R I hI
  · intro x hx
    obtain ⟨E, c, hc, hcR, hsub, -, hsc⟩ :=
      exists_expansion_eq_compSubst_of_isTorusPresentation hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
    have h1 := hsc R x hk hx
    obtain ⟨u, hu, hu1, hE⟩ := LocalRingAtCenter.isUnitMultiple_compSubst hA c hc (hcR R) E h1
    exact ⟨u, hu, hu1, by rw [hsub]; exact hE⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
