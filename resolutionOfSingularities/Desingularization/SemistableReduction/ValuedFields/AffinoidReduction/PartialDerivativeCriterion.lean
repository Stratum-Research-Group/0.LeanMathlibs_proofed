import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BaseTaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives

theorem partialDerivative_criterion {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : ExtensionKind) (hChartTargetRing : chartTargetRing k p κ) (hStandardPropertyDatum : HullDynamics.standardPropertyDatum k p) (hUE : HullDynamics.universalExtension.{u}) (hBE : HullDynamics.largeExtension k) :
    chartPropertyDatum k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y G
  obtain ⟨-, -, -, -, h5, h6⟩ := hChartTargetRing K P v η n t s j hj hv hF hs Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hxm : ∀ m : Fin j, η (t (Fin.castLE hj m)) ∈ Y.T.K' := fun m =>
    Y.T.B₀_le _ (by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, by simp, rfl⟩)
  let xs : Fin j → Y.T.K' := fun m => ⟨_, hxm m⟩
  have hβ : ∀ m, Y.β' m = Y.tay' (xs m) := fun m => (h6 m (xs m) rfl).symm
  have hdec : decomposition p Y.T.u := Y.T.opb.1
  have hBig := Y.T.big
  have hbdd : ∀ m, IsBounded (Y.β' m) := fun m => (Y.st.fac m).1
  refine ⟨fun m => ⟨Y.β' m, (G.O_eq _).2 (hbdd m)⟩, fun m => rfl, hBig, ?_, ?_, ?_⟩
  · show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => Y.β' m)
    have hfun : (fun m => Y.β' m) = fun m => Y.tay' (xs m) := funext hβ
    rw [hfun]
    refine jacobian_criterion (p := p) Y.T.K' Y.T.u Y.tay' hdec h5 Y.tay'_c Y.tay'_u Y.tay'_le xs ?_
    rw [← hfun]
    obtain ⟨β₀, hβ₀, hH⟩ := hStandardPropertyDatum K P v η hF.vff hF.thick hv n t j hj Y.S G hBig hF.sep
    have := completeSpace_of_sphericallyComplete hBig.sph
    have hjc := hH.jc.1
    have hfun0 : (fun m => (β₀ m : series j P)) = fun m => subst Y.w (Y.β' m) :=
      funext fun m => (hβ₀ m).trans (Y.st.fac m).2
    rw [hfun0, jacobian_subst_const Y.st.quot.1 hbdd] at hjc
    exact left_ne_zero_of_mul hjc
  · intro Q _ _ _ i hQ hi a ha
    have := hQ.ac
    have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
    have := completeSpace_of_sphericallyComplete hQ.sph
    obtain ⟨g, hg, hconj⟩ := all_conjugates (p := p) Y.T.K' Y.T.u Y.tay' hQ.sph hdec Y.tay'_c Y.tay'_u
      Y.tay'_le i hi a ha
    obtain ⟨ρ, h0, h1, hra⟩ := exists_radius ha
    have hjac : jacobian (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) = 1 := by
      rw [← jacobian_X (j := j) (P := Q)]
      unfold jacobian; congr 1
      refine Matrix.ext fun x y => ?_
      simp only [Matrix.of_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, pderiv_eq, map_add, pderiv_C, zero_add]
    refine ⟨g, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a, fun m => by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter], hg,
      isAutomorphism_of_isAdmissible h1 (isAdmissible_recenter h1.le hra) (by rw [hjac, map_one, norm_one]), fun m => ?_,
      by simp, by simp⟩
    show comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (map i (Y.β' m)) = map (g : Q →+* Q) (map i (Y.β' m))
    rw [hβ]; exact hconj (xs m)
  · obtain ⟨Q, _, _, _, ξ, g, hQ, hξ, hg, hGeneratorConj⟩ := generator_conj (p := p) Y.T.K' Y.T.u Y.tay' hBig hUE hBE
      hdec h5 Y.tay'_c Y.tay'_u Y.tay'_le G
    have hXint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j Q) := fun m I => by
      classical
      rw [coeff_X]; split_ifs <;> simp
    refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, fun m => X m, hQ, hξ,
      fun m => constantCoeff_X m, hg,
      ⟨fun m => ⟨hXint m, by rw [constantCoeff_X, norm_zero]; exact zero_lt_one⟩,
        by rw [jacobian_X, map_one, norm_one]⟩, fun m => ?_, by simp, by simp⟩
    rw [comp_X_eq_self]
    have key : ∀ (f : series j P) (hf : f ∈ G.O), f = Y.tay' (xs m) →
        map ξ (G.taylor (G.ψ ⟨f, hf⟩)) = map (g : Q →+* Q) (map ((ξ.comp G.ψ).comp (algebraMap P G.O)) f) := by
      rintro f hf rfl; exact hGeneratorConj _ hf
    exact key _ _ (hβ m)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
