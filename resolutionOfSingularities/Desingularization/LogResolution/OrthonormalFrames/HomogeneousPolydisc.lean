import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.TaylorLift
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.TaylorCoeffField Desingularization.FiniteGeneration.FormalPartialDerivatives

theorem isHomogeneousPolydisc_of_taylorMapsCompatible {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) (hLevelTaylorMapProperties : TaylorMapsCompatible k p κ) (hExistsHomogeneousPolydisc : FiberSystems.TangentIsHomogeneousPolydisc k p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension k) :
    IsHomogeneousPolydisc k p κ := by
  intro K P _ _ _ _ _ v G₀ η n t s e' j hj hv hF hs Y hsF heF hkap G
  obtain ⟨-, -, -, -, h5, h6⟩ := hLevelTaylorMapProperties K P v G₀ η n t s e' j hj hv hF hs Y hsF heF hkap
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hxm : ∀ m : Fin j, η (t (Fin.castLE hj m)) ∈ Y.T.K' := fun m =>
    Y.T.B₀_le _ (by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, by simp, rfl⟩)
  let xs : Fin j → Y.T.K' := fun m => ⟨_, hxm m⟩
  have hβ : ∀ m, Y.β' m = Y.tay' (xs m) := fun m => (h6 m (xs m) rfl).symm
  have hdec : Desingularization.FiniteGeneration.FormalPartialDerivatives.SpansOverPthPowers p Y.T.u := Y.T.opb.1
  have hBig := Y.T.big
  have hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.β' m) := fun m => (Y.st.fac m).1
  refine ⟨fun m => ⟨Y.β' m, (G.O_eq _).2 (hbdd m)⟩, fun m => rfl, hBig, ?_, ?_, ?_⟩
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => Y.β' m)
    have hfun : (fun m => Y.β' m) = fun m => Y.tay' (xs m) := funext hβ
    rw [hfun]
    refine Desingularization.FiniteGeneration.FormalPartialDerivatives.hasConstantNorm_jacobian_of_constantCoeff_ne_zero (p := p) Y.T.K' Y.T.u Y.tay' hdec h5 Y.tay'_c Y.tay'_u Y.tay'_le xs ?_
    rw [← hfun]
    have hsmall : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) :=
      ⟨(Cardinal.mk_le_mk_of_subset (by rintro _ ⟨h, rfl⟩; exact Y.T.L_le h)).trans_lt Y.T.small.1, Y.T.small.2⟩
    obtain ⟨β₀, hβ₀, hH⟩ := hExistsHomogeneousPolydisc K P v G₀ η hF.vff hF.thick hv hsmall n t j hj Y.S G hBig
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
    have hjc := hH.jc.1
    have hfun0 : (fun m => (β₀ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => subst Y.w (Y.β' m) :=
      funext fun m => (hβ₀ m).trans (Y.st.fac m).2
    rw [hfun0, Desingularization.FiniteGeneration.FormalPartialDerivatives.constantCoeff_jacobian_subst Y.st.quot.1 hbdd] at hjc
    exact left_ne_zero_of_mul hjc
  · intro Q _ _ _ i hQ hi a ha
    have := hQ.ac
    have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
    obtain ⟨g, hg, hconj⟩ := Desingularization.FiniteGeneration.FormalPartialDerivatives.exists_isometry_comp_translateSubst_eq_map (p := p) Y.T.K' Y.T.u Y.tay' hQ.sph hdec Y.tay'_c Y.tay'_u
      Y.tay'_le i hi a ha
    obtain ⟨ρ, h0, h1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    have hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) = 1 := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X (j := j) (P := Q)]
      unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; congr 1
      refine Matrix.ext fun x y => ?_
      simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, map_add, pderiv_C, zero_add]
    refine ⟨g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a, fun m => by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst], hg,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hra) (by rw [hjac, map_one, norm_one]), fun m => ?_,
      by simp, by simp⟩
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (map i (Y.β' m)) = map (g : Q →+* Q) (map i (Y.β' m))
    rw [hβ]; exact hconj (xs m)
  · obtain ⟨Q, _, _, _, ξ, g, hQ, hξ, hg, hTaylor⟩ := exists_ringEquiv_map_taylor_eq (p := p) Y.T.K' Y.T.u Y.tay' hBig hUE hBE
      hdec h5 Y.tay'_c Y.tay'_u Y.tay'_le G
    have hXint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := fun m I => by
      classical
      rw [coeff_X]; split_ifs <;> simp
    refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, fun m => X m, hQ, hξ,
      fun m => constantCoeff_X m, hg,
      ⟨fun m => ⟨hXint m, by rw [constantCoeff_X, norm_zero]; exact zero_lt_one⟩,
        by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X, map_one, norm_one]⟩, fun m => ?_, by simp, by simp⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    have key : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : f ∈ G.O), f = Y.tay' (xs m) →
        map ξ (G.taylor (G.ψ ⟨f, hf⟩)) = map (g : Q →+* Q) (map ((ξ.comp G.ψ).comp (algebraMap P G.O)) f) := by
      rintro f hf rfl; exact hTaylor _ hf
    exact key _ _ (hβ m)

end Desingularization.LogResolution.DeckTransformations
