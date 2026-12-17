import Desingularization.SemistableReduction.SncBlowups.DominationComap
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.LocalPrincipalizationOrCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isPureTranscendentalExtension_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hv : IsPureTranscendentalExtension i v) (e : κ ≃ ι) : IsPureTranscendentalExtension i (v ∘ e) := by
  refine ⟨hv.1.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact hv.2

theorem radiusPow_comp_equiv {ι κ : Type} (c : ι → ℝ) (e : κ ≃ ι) (d : κ →₀ ℕ) :
    radiusPow (c ∘ e) d = radiusPow c (Finsupp.mapDomain e d) := by
  unfold radiusPow
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem coeff_rename_equiv {ι κ : Type} (e : κ ≃ ι) (P : MvPolynomial κ K) (d : ι →₀ ℕ) :
    (MvPolynomial.rename e P).coeff d = P.coeff (Finsupp.mapDomain e.symm d) := by
  have h : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [h]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective P _

theorem isGaussExtension_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}
    (h : IsGaussExtension i v c η η') (e : κ ≃ ι) : IsGaussExtension i (v ∘ e) (c ∘ e) η η' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, fun a => h3 (e a), ?_⟩
  · rw [e.surjective.range_comp]
    exact h2
  · intro P hP d
    have hQ : ∀ d', (MvPolynomial.rename e P).coeff d' ∈ η.R := fun d' => by
      rw [coeff_rename_equiv]
      exact hP _
    have key := h4 (MvPolynomial.rename e P) hQ (Finsupp.mapDomain e d)
    rwa [MvPolynomial.coeff_rename_mapDomain e e.injective, MvPolynomial.eval₂_rename,
      ← radiusPow_comp_equiv] at key

theorem preservesChart_expand_of_inducesFixing {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hI : InducesFixing i v q q')
    {η : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) {κ : Type} (e : κ → ι)
    (hK : ∀ τ' : SeriesAlgHom k K' (Fin q.N), ExtendsFixing i (v ∘ e) q.τ τ' → C.PreservesChart τ') : C.PreservesChart q'.τ := by
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases q' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  exact hK τ' ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, fun a => hv (e a)⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.LocalPrincipalizationOrCube
