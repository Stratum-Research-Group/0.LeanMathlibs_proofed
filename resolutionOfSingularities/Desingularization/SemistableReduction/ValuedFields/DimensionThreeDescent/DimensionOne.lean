import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiniteValueRange
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DimensionZero
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem exists_of_dim_one {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hFin : IsFiniteEndomorphism.{u} p) (hSplittingCoordinates : splittingCoordinates.{u} k p) (hWoundInvariance : traceOfWound.{u} p) (hGlobalFrame : GlobalFrames.ExistsGlobalFrame.{u} k p)
    (hBA : AdditiveCurves.BestApproximation.{u}) : linearEndomorphism.{u} k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs F Δ hO hW Γ hΓ r c h hsup
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hbig : LargeAction k P := Y.T.big
  let G : GlobalFrame p n P := Classical.choice (hGlobalFrame n P hbig)
  let G' : GlobalFrame p j P := Classical.choice (hGlobalFrame j P hbig)
  obtain ⟨z, hz, hzf⟩ := hSplittingCoordinates K P v η n t s j hj hv hfr hsj Y hjs
  have d : InitialEndomorphismData Y.T.toReductionSetting F Δ z := Classical.choice (BasePolynomialFrobenius.exists_of_dim_zero Y F Δ z hzf hfr.sep)
  have hi₀ : ∀ x, ‖Y.i₀ x‖ = ‖x‖ := fun x => by
    have h1 := Y.ξ_iso (algebraMap Y.P₀ Y.O x)
    rw [Y.ξ_C] at h1
    rw [h1]
    change supNorm (algebraMap Y.P₀ (series n Y.P₀) x) = _
    rw [algebraMap_powerSeries, supNorm_C]
  have ht0 : ∀ m : Fin j, t (Fin.castLE hj m) ≠ 0 := fun m => by
    have := hfr.gr.2.1 ⟨Fin.castLE hj m, by simp; omega⟩
    exact this
  have hηt : ∀ m : Fin j, η (t (Fin.castLE hj m)) ≠ 0 := fun m => by
    rw [map_ne_zero]; exact ht0 m
  have hcn : ∀ m : Fin j, ‖Y.i₀ (Y.ι₀ (t (Fin.castLE hj m)))‖ = ‖η (t (Fin.castLE hj m))‖ :=
    fun m => by rw [hi₀, Y.iso₀]
  have hc0 : ∀ m : Fin j, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ≠ 0 := fun m h0 => by
    have := hcn m; rw [h0, norm_zero] at this
    exact hηt m (norm_eq_zero.mp this.symm)
  have hcP : ∀ m : Fin j, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.P₀ := fun m =>
    (Y.P₀_eq _).2 ⟨_, rfl⟩
  have hz1 : ∀ m, ‖1 + (z m : P)‖ = 1 := fun m => by
    rw [hzf m, add_sub_cancel, norm_div, hcn m, div_self (norm_ne_zero_iff.mpr (hηt m))]
  have hform := fun m => linearTerm_eq Y.T.toReductionSetting G G' Y.tay' Y.tay'_le Y.tay'_eq Y.tay'_c z m
    (t (Fin.castLE hj m)) _ (hcP m) (hηt m) (hc0 m) (hzf m)
  exact finite_range_values Y.T.toReductionSetting F Δ G G' Y.tay' Y.tay'_le Y.tay'_eq Y.tay'_c Y.tay'_u hbig z hz hz1 d
    hO hBA (fun m => t (Fin.castLE hj m)) hform hFin hWoundInvariance hW Γ hΓ r c h hsup

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
