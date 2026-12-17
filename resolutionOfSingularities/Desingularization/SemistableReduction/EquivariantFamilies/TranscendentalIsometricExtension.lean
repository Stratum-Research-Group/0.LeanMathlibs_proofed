import Desingularization.SemistableReduction.EquivariantFamilies.UltrametricNorm
open Polynomial
open scoped NNReal IntermediateField

namespace Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
universe u

section
variable {k κ S : Type u} [Field k] [Field κ] [Algebra k κ] [NormedField S] [IsUltrametricDist S]
  [Algebra k S]

theorem norm_eval₂_eq_norm_aeval (L : IntermediateField k S) [IsAlgClosed L] (σ : L →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z : L, ‖σ z‖ = ‖(z : S)‖) (x : S) (x' : Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hx' : ∀ c : L, ‖x' - σ c‖ = ‖x - c‖) (g : L[X]) :
    ‖g.eval₂ (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) x'‖ = ‖aeval x g‖ := by
  have hs : ∀ s : Multiset L, ‖((s.map fun a => X - C a).prod).eval₂ (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) x'‖ =
      ‖aeval x ((s.map fun a => X - C a).prod)‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval₂_mul, map_mul, norm_mul, ih,
        eval₂_sub, eval₂_X, eval₂_C, map_sub, aeval_X, aeval_C]
      congr 1
      exact hx' r
  have hg := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← hg, eval₂_mul, map_mul, norm_mul, norm_mul, hs, eval₂_C, aeval_C]
  congr 1
  exact hσ _

theorem exists_isometric_extension_adjoin_of_transcendental [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (L : IntermediateField k S) [IsAlgClosed L] (hL : Algebra.trdeg k L < Cardinal.aleph0)
    (σ : L →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hσ : ∀ z : L, ‖σ z‖ = ‖(z : S)‖) (x : S) (hxt : Transcendental L x) :
    ∃ τ : (IntermediateField.adjoin L {x}).restrictScalars k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ c : L, τ ⟨algebraMap L S c, IntermediateField.algebraMap_mem _ c⟩ = σ c) ∧
      ∀ z, ‖τ z‖ = ‖(z : S)‖ := by
  have hxL : ∀ c : L, x ≠ c := by
    intro c h
    apply hxt
    rw [h]
    exact isAlgebraic_algebraMap (R := L) (A := S) c
  obtain ⟨x', hx'⟩ := exists_norm_sub_map_eq hinf L hL σ hσ x hxL
  letI : Algebra L (Desingularization.AbsorbingWords.RealHahnSeries κ) := (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).toAlgebra
  have key' : ∀ g : L[X], ‖aeval x' g‖ = ‖aeval x g‖ := fun g => by
    rw [aeval_def]; exact norm_eval₂_eq_norm_aeval L σ hσ x x' hx' g
  have hx't : Transcendental L x' := by
    rintro ⟨g, hg0, hg⟩
    apply hxt
    refine ⟨g, hg0, ?_⟩
    have := key' g
    rw [hg, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  haveI : IsScalarTower k L (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
    IsScalarTower.of_algebraMap_eq (fun c => (σ.commutes c).symm)
  let e₁ := RatFunc.algEquivOfTranscendental x hxt
  let e₂ := RatFunc.algEquivOfTranscendental x' hx't
  let τ₀ : L⟮x⟯ →ₐ[L] Desingularization.AbsorbingWords.RealHahnSeries κ :=
    (IntermediateField.val _).comp (e₂.toAlgHom.comp e₁.symm.toAlgHom)
  refine ⟨τ₀.restrictScalars k, fun c => ?_, fun z => ?_⟩
  · change τ₀ (algebraMap L L⟮x⟯ c) = σ c
    rw [τ₀.commutes]; rfl
  · change ‖τ₀ z‖ = ‖(z : S)‖
    obtain ⟨u, rfl⟩ := e₁.surjective z
    have h1 : τ₀ (e₁ u) = (e₂ u : Desingularization.AbsorbingWords.RealHahnSeries κ) := by
      simp [τ₀]
    rw [h1, RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply,
      norm_div, norm_div, key', key']

end
end Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
