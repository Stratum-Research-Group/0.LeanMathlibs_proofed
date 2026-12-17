import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeFrameCorrespondence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

theorem exists_of_forall₂_of_forall₂ {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁ : List.Forall₂ P l₁ l₂) (h₂ : List.Forall₂ Q l₁ l₃) : ∀ z ∈ l₃, ∃ x y, y ∈ l₂ ∧ P x y ∧ Q x z := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; intro z hz; cases hz
  | @cons a b l₁ l₂ hab _ ih =>
    cases h₂ with
    | cons hac h₂' =>
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨a, b, List.mem_cons_self, hab, hac⟩
      · obtain ⟨x, y, hy, h1, h2⟩ := ih h₂' z hz
        exact ⟨x, y, List.mem_cons_of_mem _ hy, h1, h2⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem apply_mem_integralClosureIdeal_mapSubalgebra_iff (hI : IntegralClosureProperties k) {R : Subalgebra k K} {I : Set K} {x : K} :
    κ x ∈ Desingularization.LogRegularModels.integralClosureIdeal (mapSubalgebra κ R) ((κ : K → K') '' I) ↔ x ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
  rw [hI.val, hI.val]
  constructor
  · intro H O hO hRO
    have := H (mapSubalgebra κ O) ((isValuationSubalgebra_mapSubalgebra_iff κ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff κ).2 hRO)
    rw [mem_spanIn_mapSubalgebra] at this
    simpa using this
  · intro H O' hO' hRO'
    have h1 := H (mapSubalgebra κ.symm O') ((isValuationSubalgebra_mapSubalgebra_iff κ.symm).2 hO')
      (by rw [← mapSubalgebra_le_mapSubalgebra_iff κ, mapSubalgebra_mapSubalgebra_symm]; exact hRO')
    have h2 : κ x ∈ Desingularization.LogRegularModels.spanIn (mapSubalgebra κ (mapSubalgebra κ.symm O')) ((κ : K → K') '' I) := by
      rw [mem_spanIn_mapSubalgebra]
      simpa using h1
    rwa [mapSubalgebra_mapSubalgebra_symm] at h2

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K K₁ K₂ : Type u} [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]

theorem exists_numVars_eq_coeff_expand_apply (hDeformationExtensionProperties : BallFamilies.DeformationExtensionProperties k) (κ : K₁ ≃ₐ[k] K₂) {ι ι' : Type} (e : ι ≃ ι') {i : K →ₐ[k] K₁}
    {i' : K →ₐ[k] K₂} {v : ι → K₁} {v' : ι' → K₂}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {pA : LocalPresentation k K} {p : LocalPresentation k K₁} {p' : LocalPresentation k K₂}
    (hp : InducesFixing i v pA p) (hp' : InducesFixing i' v' pA p') :
    ∃ h : p'.N = p.N, ∀ x d, coeff d (p'.τ (κ x)) = κ (coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ x)) := by
  obtain ⟨⟨h1, -, -, hc1⟩, hv1⟩ := hp
  obtain ⟨⟨h2, -, -, hc2⟩, hv2⟩ := hp'
  rcases pA with ⟨N0, τ0, id0, T0, ε0, fix0⟩
  rcases p with ⟨N1, τ1, id1, T1, ε1, fix1⟩
  rcases p' with ⟨N2, τ2, id2, T2, ε2, fix2⟩
  dsimp only at h1 h2 hc1 hc2 hv1 hv2 ⊢
  subst h1 h2
  refine ⟨rfl, ?_⟩
  have : ∀ σ : Type, IsDomain (MvPowerSeries σ K₂) := fun _ => NoZeroDivisors.to_isDomain _
  have hΦ : τ2.comp (κ : K₁ →ₐ[k] K₂) = (MvPowerSeries.mapAlgHom (κ : K₁ →ₐ[k] K₂)).comp τ1 := by
    refine hDeformationExtensionProperties.hom_ext (Set.range i ∪ Set.range v) _ _ hgen ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map]
      rw [hi]
      have e2 := (hc2 ⟨f, trivial⟩ d).2
      have e1 := (hc1 ⟨f, trivial⟩ d).2
      simp only [AlgHom.comp_apply, Subalgebra.coe_val] at e1 e2
      rw [e2, e1]
      simp [hi]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, MvPowerSeries.mapAlgHom_apply]
      rw [hv, hv2, hv1, MvPowerSeries.map_C]
      simp [hv]
  intro x d
  have := congrArg (fun φ => coeff d (φ x)) hΦ
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, MvPowerSeries.mapAlgHom_apply,
    MvPowerSeries.coeff_map] at this
  simpa using this

end
end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
