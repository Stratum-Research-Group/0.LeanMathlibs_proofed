import Desingularization.SemistableReduction.PolydiscInvariance.BasisTorusInvariance
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.WeightLattice
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem preservesCoeffs_spanIn_of_coordinateTori (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)
    (tor : LocalPresentation k K) (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)]
    (t : ∀ a, SeriesAlgHom k K (σ a)) (x : ∀ a, σ a) (hT : IsTorusPresentation G tor) (hV : IsPureTranscendentalExtension K₀.val χ)
    (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0) (hχ : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∀ (R : Subalgebra k K) (I : Set K), (∀ a, PreservesCoeffs (t a) (Desingularization.LogRegularModels.spanIn R I)) → PreservesCoeffs tor.τ (Desingularization.LogRegularModels.spanIn R I) := by
  intro R I hk
  obtain ⟨E, c, hc, hcR, hsub, hkeep, -⟩ := exists_expand_eq_subst_composedDeformation hA hB G tor K₀ χ t x hT hV hK₀ hχ ht
  intro f hf
  rw [hsub, LocalRingAtCenter.subst_apply]
  exact hA.coefIn_subst (R := R) (fun b => ⟨hcR R b, hc b⟩) (hkeep R I hk f hf)

theorem exists_coordinateTori_of_isTorusPresentation (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) :
    ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalExtension (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
      (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (χ a)) ∧
      (∀ a, IsCoordinateTorus (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
        (∀ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
        (∀ S R : Subalgebra k K, G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S (t a).τ) ∧
        ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple (⊥ : Subalgebra k K) (t a).τ f) ∧
      ∀ R : Subalgebra k K, (∀ a, PreservesCoeffs (t a).τ R) → PreservesCoeffs tor.τ R ∧
        (∀ I : Set K, (∀ a, PreservesCoeffs (t a).τ (Desingularization.LogRegularModels.spanIn R I)) → PreservesCoeffs tor.τ (Desingularization.LogRegularModels.spanIn R I)) ∧
        ∀ x, (∀ a, MapsToUnitMultiple R (t a).τ x) → MapsToUnitMultiple R tor.τ x := by
  have hK₀ : ∀ f ∈ adjoinDegreeZero G, f ∈ G.pc 0 := fun f hf => mem_component_zero_of_mem_adjoin G f hf
  have hχ : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (basisHomogeneousElement G a) := fun a => ⟨basisWeight G a, basisHomogeneousElement_mem_component G a⟩
  have ht : ∀ a, (∀ f ∈ adjoinDegreeZero G, basisTorus G hB a f = C f) ∧ ∀ a', basisTorus G hB a (basisHomogeneousElement G a') =
      if a' = a then C (basisHomogeneousElement G a') * (1 + X ((fun _ => (0 : Fin 1)) a)) else C (basisHomogeneousElement G a') :=
    fun a => ⟨basisDeformation_apply_of_mem_degreeZeroField G hB a, basisDeformation_basisHomogeneousElement G hB a⟩
  refine ⟨weightLatticeRank G, basisHomogeneousElement G, basisTorusPresentation G hB, isPureTranscendentalExtension_basisHomogeneousElement G, hχ, fun a => ⟨⟨(0 : Fin 1), basisDeformation_apply_of_mem_degreeZeroField G hB a, basisDeformation_basisHomogeneousElement G hB a⟩, grp_torusPresentation hA hB G a, rfl,
    fun η hη hfix => basisTorus_isInvariantUnderUnitPolydisc G hB hWeightedBoundProperties hA a tor hT η hη hfix, fun S R hS hSR _ => basisTorus_inHenselization G hA hB a S R hS hSR,
    fun f hf => basisTorus_mapsToUnitMultiple_of_isHomogeneous G hA hB a f hf⟩, fun R hk => ⟨?_, ?_, ?_⟩⟩
  · have := preservesCoeffs_spanIn_of_coordinateTori hA hB G tor (adjoinDegreeZero G) (basisHomogeneousElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalExtension_basisHomogeneousElement G) hK₀ hχ ht
      R {1} (fun a => by rw [spanIn_singleton_one]; exact hk a)
    rwa [spanIn_singleton_one] at this
  · intro I hI
    exact preservesCoeffs_spanIn_of_coordinateTori hA hB G tor (adjoinDegreeZero G) (basisHomogeneousElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalExtension_basisHomogeneousElement G) hK₀ hχ ht
      R I hI
  · intro x hx
    obtain ⟨E, c, hc, hcR, hsub, -, hsc⟩ :=
      exists_expand_eq_subst_composedDeformation hA hB G tor (adjoinDegreeZero G) (basisHomogeneousElement G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalExtension_basisHomogeneousElement G) hK₀ hχ ht
    obtain ⟨u, hu, hu1, hE⟩ := LocalRingAtCenter.mapsToUnitMultiple_subst hA c hc (hcR R) E (hsc R x hk hx)
    exact ⟨u, hu, hu1, by rw [hsub]; exact hE⟩

end Desingularization.SemistableReduction.CubeTranslations.WeightLattice
