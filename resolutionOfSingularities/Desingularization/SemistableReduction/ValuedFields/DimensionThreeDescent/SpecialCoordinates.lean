import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundPresentation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthogonalCoordinates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthogonalCoordinates

lemma supNorm_C {σ : Type} {E : Type u} [NormedField E] (c : E) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (C c : MvPowerSeries σ E) = ‖c‖ := by
  classical
  have hb : BddAbove (Set.range fun I : σ →₀ ℕ => ‖coeff I (C c : MvPowerSeries σ E)‖) := by
    refine ⟨‖c‖, ?_⟩
    rintro _ ⟨I, rfl⟩
    show ‖coeff I (C c : MvPowerSeries σ E)‖ ≤ ‖c‖
    rw [coeff_C]; split_ifs <;> simp
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  apply le_antisymm
  · apply ciSup_le; intro I
    show ‖coeff I (C c : MvPowerSeries σ E)‖ ≤ ‖c‖
    rw [coeff_C]; split_ifs <;> simp
  · have := le_ciSup hb 0
    simpa [coeff_C] using this

lemma finite_graded {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K NNReal} {p n j : ℕ}
    {t : Fin n → K} (hg : gradedBasis v p t j) (hj : j ≤ n) (a : (Fin j → Fin p) → K) (J : Fin j → Fin p) :
    v ((∏ m, t (Fin.castLE hj m) ^ (J m : ℕ)) * a J ^ p) ≤
      v (∑ I, (∏ m, t (Fin.castLE hj m) ^ (I m : ℕ)) * a I ^ p) := by
  let eB : Fin j ≃ basisSet n j :=
    { toFun := fun m => ⟨Fin.castLE hj m, m.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun m => rfl
      right_inv := fun b => rfl }
  let E2 : (Fin j → Fin p) ≃ (basisSet n j → Fin p) := eB.arrowCongr (Equiv.refl _)
  have key : ∀ I : Fin j → Fin p, ∏ m : basisSet n j, t m.1 ^ ((E2 I m : Fin p) : ℕ) =
      ∏ m, t (Fin.castLE hj m) ^ (I m : ℕ) := by
    intro I
    rw [← Equiv.prod_comp eB]
    rfl
  have h := hg.1 (fun I' => a (E2.symm I')) (E2 J)
  simp only [Equiv.symm_apply_apply, key] at h
  rw [← Equiv.sum_comp E2] at h
  simpa only [Equiv.symm_apply_apply, key] using h

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthogonalCoordinates

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthogonalCoordinates

theorem exists_special_coordinates {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : AffineSemistableModels.TensorProductStable k p) : splittingCoordinates k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs
  subst hjs
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  set τ : Fin j → P := fun m => η (t (Fin.castLE hj m)) with hτdef
  set θ : Fin j → P := fun m => Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) with hθdef
  have hθP : ∀ m, θ m ∈ Y.T.P₀ := fun m => (Y.P₀_eq _).2 ⟨_, rfl⟩
  choose ρ hρ hρθ using fun m => Y.T.P₀_perf (θ m) (hθP m)
  have hiso : ∀ c, ‖Y.i₀ c‖ = ‖c‖ := fun c => by rw [← Y.ξ_C, Y.ξ_iso]; exact supNorm_C c
  have hnθ : ∀ m, ‖θ m‖ = ‖τ m‖ := fun m => by simp only [θ, τ]; rw [hiso, Y.iso₀]
  have ht0 : ∀ m, t (Fin.castLE hj m) ≠ 0 := fun m => hfr.gr.2.1 ⟨Fin.castLE hj m, m.2⟩
  have hτ0 : ∀ m, τ m ≠ 0 := fun m => (map_ne_zero η).2 (ht0 m)
  have hθ0 : ∀ m, θ m ≠ 0 := fun m h => hτ0 m (norm_eq_zero.1 (by rw [← hnθ m, h, norm_zero]))
  have hτK : ∀ m, τ m ∈ Y.T.K' := fun m => Y.T.B₀_le _ (by
    rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩)
  have hθK : ∀ m, θ m ∈ Y.T.K' := fun m => Y.T.le₁ (hθP m)
  have hwK : ∀ m, τ m / θ m - 1 ∈ Y.T.K' := fun m =>
    Y.T.K'.sub_mem (Y.T.K'.div_mem (hτK m) (hθK m)) Y.T.K'.one_mem
  have hτL : ∀ m, τ m ∈ η.fieldRange.toSubfield := fun m => ⟨_, rfl⟩
  have hgr : ∀ g : (Fin j → Fin p) → P, (∀ I, g I ∈ η.fieldRange.toSubfield) → ∀ J,
      ‖(∏ m, τ m ^ (J m : ℕ)) * g J ^ p‖ ≤ ‖∑ I, (∏ m, τ m ^ (I m : ℕ)) * g I ^ p‖ := by
    intro g hg J
    choose b hb using hg
    have h := finite_graded (k := k) hfr.gr hj b J
    have hb' : ∀ I, η (b I) = g I := hb
    have h' : (v ((∏ m, t (Fin.castLE hj m) ^ (J m : ℕ)) * b J ^ p) : ℝ) ≤
        v (∑ I, (∏ m, t (Fin.castLE hj m) ^ (I m : ℕ)) * b I ^ p) := by exact_mod_cast h
    rw [← hv, ← hv] at h'
    simp only [map_mul, map_sum, map_prod, map_pow, hb'] at h'
    exact h'
  have hten := hT K P η n 0 j (n - j) Y.T hfr.vff.1 1
  have hw := isOrthogonal_second_coordinates _ Y.T.K' Y.T.KK hten Y.T.le₂ τ θ ρ hτL (fun m => Y.T.le₁ (hρ m)) hρθ hθ0 hnθ hgr
  have hz := fun a ha J => isOrthogonal_first_coordinates Y.T.K' (fun m => τ m / θ m) hw a ha J
  set z : Fin j → Y.T.K' := fun m => ⟨τ m / θ m - 1, hwK m⟩
  have horth : ∀ (a : (Fin j → Fin p) → Y.T.K') J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p‖ := by
    intro a J
    have e : ((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : Y.T.K') : P) =
        ∑ I, (∏ m, (τ m / θ m - 1) ^ (I m : ℕ)) * (a I : P) ^ p := by
      push_cast; rfl
    calc ‖a J‖ ^ p = ‖(a J : P)‖ ^ p := rfl
      _ ≤ _ := hz (fun I => (a I : P)) (fun I => (a I).2) J
      _ = ‖((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : Y.T.K') : P)‖ := by rw [e]
  refine ⟨z, ⟨fun x => span_eq_top_of_linearIndependent Y.T.u z Y.T.opb.1 (fun a ha I => ?_) x,
    fun a J => ⟨horth a J, fun m => ?_⟩⟩, fun m => rfl⟩
  · have h := horth a I
    rw [ha, norm_zero] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1
      (le_antisymm h (by positivity)))
  · show ‖τ m / θ m - 1‖ ≤ 1
    have h1 : ‖τ m / θ m‖ = 1 := by rw [norm_div, hnθ, div_self (norm_ne_zero_iff.2 (hτ0 m))]
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [h1, norm_neg, norm_one, max_self]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
