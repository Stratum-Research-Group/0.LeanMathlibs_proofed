import Desingularization.SemistableReduction.PolydiscInvariance.IsometricExtensionAdjoin
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {N : ℕ} {a : Fin N → Ω}

noncomputable def evalAt (κ : K →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) K →ₐ[k] Ω :=
  { MvPolynomial.eval₂Hom (κ : K →+* Ω) a with
    commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }

theorem evalAt_apply (κ : K →ₐ[k] Ω) (a : Fin N → Ω) (Q : MvPolynomial (Fin N) K) :
    evalAt κ a Q = MvPolynomial.eval₂ (κ : K →+* Ω) a Q := rfl

theorem trdeg_adjoin_range_evalAt_lt_cardinal_omega (hfin : Algebra.EssFiniteType k K) (P : K →ₐ[k] Ω) (a : Fin N → Ω) :
    Algebra.trdeg k (IntermediateField.adjoin k ((evalAt P a).range : Set Ω)) < Cardinal.aleph0 := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.fg_top k K
  set L' := IntermediateField.adjoin k ((t.image P ∪ Finset.univ.image a : Finset Ω) : Set Ω)
  have hFG : L'.FG := ⟨_, rfl⟩
  have := IntermediateField.essFiniteType_iff.2 hFG
  have hPmem : ∀ f, P f ∈ L' := by
    intro f
    have hf : f ∈ IntermediateField.adjoin k (t : Set K) := by rw [ht]; trivial
    have h2 : P f ∈ (IntermediateField.adjoin k (t : Set K)).map P := ⟨f, hf, rfl⟩
    rw [IntermediateField.adjoin_map] at h2
    refine IntermediateField.adjoin.mono _ _ _ ?_ h2
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
  have hamem : ∀ i, a i ∈ L' := fun i => IntermediateField.subset_adjoin _ _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hle : IntermediateField.adjoin k ((evalAt P a).range : Set Ω) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hx
    induction Q using MvPolynomial.induction_on with
    | C f => rw [evalAt_apply, MvPolynomial.eval₂_C]; exact hPmem f
    | add p q hp hq => rw [map_add]; exact add_mem (hp ⟨p, rfl⟩) (hq ⟨q, rfl⟩)
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem (hp ⟨p, rfl⟩) ?_
      rw [evalAt_apply, MvPolynomial.eval₂_X]; exact hamem i
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans_lt (trdeg_lt_aleph0 k L')

theorem exists_isometric_algEquiv_evalAt_eq (hfin : Algebra.EssFiniteType k K) (hBig : LargeField k Ω)
    (κ : K →ₐ[k] Ω) (hinj : Function.Injective (evalAt P a))
    (hκ : ∀ Q, ‖evalAt κ a Q‖ = ‖evalAt P a Q‖) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ Q, g (evalAt P a Q) = evalAt κ a Q := by
  set e₁ := AlgEquiv.ofInjective (evalAt P a) hinj
  let φ : (evalAt P a).range →ₐ[k] Ω := (evalAt κ a).comp e₁.symm.toAlgHom
  have he₁ : ∀ Q, ((e₁ Q : (evalAt P a).range) : Ω) = evalAt P a Q := fun Q => rfl
  have hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖ := by
    intro x
    obtain ⟨Q, rfl⟩ := e₁.surjective x
    show ‖evalAt κ a (e₁.symm (e₁ Q))‖ = _
    rw [AlgEquiv.symm_apply_apply, hκ, he₁]
  obtain ⟨σ', hσ', hσx⟩ := exists_isometric_extension_adjoin _ φ hφ
  obtain ⟨j, hj, hjσ⟩ := hBig.ext _ (trdeg_adjoin_range_evalAt_lt_cardinal_omega hfin P a) σ' hσ'
  refine ⟨j, hj, fun Q => ?_⟩
  have hmem : evalAt P a Q ∈ (evalAt P a).range := ⟨Q, rfl⟩
  have h1 := hjσ ⟨_, IntermediateField.subset_adjoin k _ hmem⟩
  rw [hσx _ hmem] at h1
  refine h1.trans ?_
  show evalAt κ a (e₁.symm ⟨_, hmem⟩) = _
  congr 1
  rw [AlgEquiv.symm_apply_eq]; exact Subtype.ext rfl
end

end Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
