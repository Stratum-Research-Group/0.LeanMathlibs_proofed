import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.WeightedGaussCompletion.TensorApproximation
import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparableTranscendenceExistence
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem finiteResiduesOfOrbit_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hFin : FiniteOrbitsOnResidueClasses.{u} p) (hNormalizedCoordsOrthonormal : NormalizedCoordsOrthonormalPBasis.{u} k p) (hWoundInvariance : IsWoundInvariance.{u} p) (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists.{u} k p)
    (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u}) : FiniteResiduesOfOrbit.{u} k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs F Δ hO hW Γ hΓ r c h hsup
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  let G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P := Classical.choice (hGaussFieldExists n P hbig)
  let G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P := Classical.choice (hGaussFieldExists j P hbig)
  obtain ⟨z, hz, hzf⟩ := hNormalizedCoordsOrthonormal K P v η n t s j hj hv hfr hsj Y hjs
  have d : SeparableTranscendenceData Y.T.toTangentSetting F Δ z := Classical.choice (PerfectSubfieldTaylorSubstitution.separableTranscendenceData_nonempty Y F Δ z hzf hfr.sep)
  have hi₀ : ∀ x, ‖Y.i₀ x‖ = ‖x‖ := fun x => by
    have h1 := Y.ξ_iso (algebraMap Y.P₀ Y.O x)
    rw [Y.ξ_C] at h1
    rw [h1]
    change Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap Y.P₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) x) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  have ht0 : ∀ m : Fin j, t (Fin.castLE hj m) ≠ 0 := fun m => by
    have := hfr.gr.2.1 ⟨Fin.castLE hj m, by simp; omega⟩
    exact this
  have hηt : ∀ m : Fin j, η (t (Fin.castLE hj m)) ≠ 0 := fun m => by
    rw [map_ne_zero]; exact ht0 m
  have hcn : ∀ m : Fin j, ‖Y.i₀ (Y.ι₀ (t (Fin.castLE hj m)))‖ = ‖η (t (Fin.castLE hj m))‖ :=
    fun m => by rw [hi₀, Y.iso₀]
  have hc0 : ∀ m : Fin j, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ≠ 0 := fun m h0 => by
    have := hcn m
    rw [h0, norm_zero] at this
    exact hηt m (norm_eq_zero.mp this.symm)
  have hcP : ∀ m : Fin j, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.P₀ := fun m =>
    (Y.P₀_eq _).2 ⟨_, rfl⟩
  have hz1 : ∀ m, ‖1 + (z m : P)‖ = 1 := fun m => by
    rw [hzf m, add_sub_cancel, norm_div, hcn m, div_self (norm_ne_zero_iff.mpr (hηt m))]
  have hform := fun m => thetaDiffQuotient_eq_div_sub_one Y.T.toTangentSetting G G' Y.tay' Y.tay'_le Y.tay'_eq Y.tay'_c z m
    (t (Fin.castLE hj m)) _ (hcP m) (hηt m) (hc0 m) (hzf m)
  exact exists_finset_norm_sub_lt_one_of_supNorm_le_one Y.T.toTangentSetting F Δ G G' Y.tay' Y.tay'_le Y.tay'_eq Y.tay'_c Y.tay'_u hbig z hz hz1 d
    hO hBA (fun m => t (Fin.castLE hj m)) hform hFin hWoundInvariance hW Γ hΓ r c h hsup

end Desingularization.SemistableReduction.AdditivePolynomials
