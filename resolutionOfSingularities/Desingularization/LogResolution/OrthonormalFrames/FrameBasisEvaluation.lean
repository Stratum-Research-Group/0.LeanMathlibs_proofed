import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrame
import Desingularization.LogResolution.AdditivePolynomials.GeneratorSeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.GeneratorSeriesEvaluation

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m} (F : OrthonormalFlagFrame T.toUltrametricSetting)

omit [Fact p.Prime] [CharP P p] in
lemma evalMap_eq_evalMap {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf)
    (G : MvPowerSeries (Fin m) E) : Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap ι x G = Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap ι x G := rfl

omit [Fact p.Prime] [CharP P p] in
lemma norm_coeffField_subtype (y : T.K') : ‖T.K'.subtype y‖ = ‖y‖ := rfl

omit [Fact p.Prime] [CharP P p] in
lemma completeSpace (T : SettingWithHull p η n n' j m) : CompleteSpace P := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete T.big.sph

omit [Fact p.Prime] in
lemma charP_of_algHom (η : K →ₐ[k] P) : CharP K p := RingHom.charP (η : K →+* P) (η : K →+* P).injective p

omit [Fact p.Prime] [CharP P p] in
lemma eval₂_eq_ringHom_eval₂ {R S S' : Type u} {σ : Type} [CommSemiring R] [CommSemiring S] [CommSemiring S']
    (ψ : R →+* S') (g : σ → S') (s : R →+* S) (h : σ → S) (e : S →+* S') (hψ : ∀ c, ψ c = e (s c))
    (hg : ∀ q, g q = e (h q)) (Q : MvPolynomial σ R) : MvPolynomial.eval₂ ψ g Q = e (MvPolynomial.eval₂ s h Q) := by
  rw [show ψ = e.comp s from RingHom.ext hψ, show g = e ∘ h from funext hg, MvPolynomial.eval₂_comp_left]

def frameBasis : Fin (fFiniteGroundFrame F).m → P := F.x

lemma norm_frameBasis_le_one (l : Fin (fFiniteGroundFrame F).m) : ‖frameBasis F l‖ ≤ 1 := F.x_le l

lemma frameBasis_zero_eq_one : frameBasis F ⟨0, (fFiniteGroundFrame F).m_pos⟩ = 1 := basis_zero F

lemma evalMap_setYZero_generatorSeries_inl_frameBasis (l : Fin (fFiniteGroundFrame F).m) :
    Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F) (setYZero (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a (Sum.inl l))) = η (F.h l) := by
  haveI := completeSpace T
  rw [evalMap_setYZero_generatorSeries_inl (fFiniteGroundFrame F) T.K'.subtype norm_coeffField_subtype (frameBasis F) (norm_frameBasis_le_one F) (frameBasis_zero_eq_one F) l]
  exact (congrFun (map_generators_eq_invFlagMatrix_mulVec F) l).symm

lemma evalMap_setYZero_generatorSeries_frameBasis (i : Fin (fFiniteGroundFrame F).m ⊕ Fin (fFiniteGroundFrame F).M1) :
    Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F) (setYZero (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a i)) = η (Sum.elim F.h F.h1 i) := by
  haveI := completeSpace T
  cases i with
  | inl l => exact evalMap_setYZero_generatorSeries_inl_frameBasis F l
  | inr r =>
    rw [evalMap_setYZero_generatorSeries_inr (fFiniteGroundFrame F) T.K'.subtype norm_coeffField_subtype (frameBasis F) (norm_frameBasis_le_one F) r]
    simp_rw [evalMap_setYZero_generatorSeries_inl_frameBasis F]
    exact (F.a_eq r).symm

lemma evalMap_setYZero_groundTaylorHom_frameBasis (c : T.an.kst) :
    Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F) (setYZero ((fFiniteGroundFrame F).alT c)) = η (c : K) := by
  haveI := completeSpace T
  haveI := charP_of_algHom (p := p) η
  have : CharP T.an.kst p := RingHom.charP T.an.kst.subtype Subtype.val_injective p
  set ψ := groundEvalHom (fFiniteGroundFrame F) T.K'.subtype norm_coeffField_subtype (frameBasis F) (norm_frameBasis_le_one F) with hψdef
  let φ : T.an.kst →+* P := η.toRingHom.comp T.an.kst.subtype
  obtain ⟨r, hr1, hr⟩ := (fFiniteGroundFrame F).alT_cong 1 0 le_rfl le_rfl zero_lt_one (by simpa using (fFiniteGroundFrame F).ρ_lt)
  let ρ : NNReal := ⟨max (max T.an.ρ0 r) 0, le_max_right _ _⟩
  have hρ : ρ < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact max_lt (max_lt T.an.ρ0_lt hr1) one_pos
  have hadd : ∀ a b : P, ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := fun a b => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    simpa using IsUltrametricDist.norm_add_le_max a b
  have hφ : ∀ g, ‖φ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K)‖ ≤ 1
    by_cases hg : (g : K) = 0
    · rw [hg, map_zero, norm_zero]; exact zero_le_one
    · rw [T.an.triv _ g.2 hg]
  have hψ : ∀ g, ‖ψ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    refine norm_evalMap_le T.K'.subtype norm_coeffField_subtype _ (norm_frameBasis_le_one F) zero_le_one fun J => ?_
    rw [Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.coeff_setYZero]
    exact (fFiniteGroundFrame F).alT_le g _
  have hd : ∀ g, ‖φ g - ψ g‖₊ ≤ ρ := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K) - ψ g‖ ≤ max (max T.an.ρ0 r) 0
    have h1 : ‖η.toRingHom (g : K) - (((fFiniteGroundFrame F).al g : T.K') : P)‖ ≤ T.an.ρ0 := T.an.al_lnk g
    have h2 : ‖(((fFiniteGroundFrame F).al g : T.K') : P) - ψ g‖ ≤ max r 0 := by
      rw [← norm_neg, neg_sub, hψdef, groundEvalHom_apply]
      have e1 : (((fFiniteGroundFrame F).al g : T.K') : P) = Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F) (C ((fFiniteGroundFrame F).al g)) :=
        (evalMap_C T.K'.subtype (frameBasis F) ((fFiniteGroundFrame F).al g)).symm
      rw [e1, ← evalMap_sub T.K'.subtype norm_coeffField_subtype _ (norm_frameBasis_le_one F) (isRestricted_setYZero _ (memWeightedSpace_groundTaylorHom _ g)) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _),
        ← setYZero_C (M1 := (fFiniteGroundFrame F).M1), ← Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.setYZero_sub]
      refine norm_evalMap_le T.K'.subtype norm_coeffField_subtype _ (norm_frameBasis_le_one F) (le_max_right _ _) fun J => ?_
      rw [Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.coeff_setYZero]
      have := hr g (Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.inlExponent J)
      change ‖_‖ * 1 ^ Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.degreeX (Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.inlExponent J) *
        0 ^ Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.degreeY (Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.inlExponent J) ≤ r at this
      rw [one_pow, mul_one, Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.degreeY_inlExponent, pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    calc ‖η.toRingHom (g : K) - ψ g‖
        = ‖(η.toRingHom (g : K) - (((fFiniteGroundFrame F).al g : T.K') : P)) + ((((fFiniteGroundFrame F).al g : T.K') : P) - ψ g)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖η.toRingHom (g : K) - (((fFiniteGroundFrame F).al g : T.K') : P)‖ ‖(((fFiniteGroundFrame F).al g : T.K') : P) - ψ g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (max T.an.ρ0 r) 0 := by
          refine max_le (h1.trans ((le_max_left _ _).trans (le_max_left _ _))) (h2.trans (max_le ?_ ?_))
          · exact (le_max_right _ _).trans (le_max_left _ _)
          · exact le_max_right _ _
  have hag : ∀ i, φ (Sum.elim (fFiniteGroundFrame F).s0 (fFiniteGroundFrame F).ss i) = ψ (Sum.elim (fFiniteGroundFrame F).s0 (fFiniteGroundFrame F).ss i) := by
    intro i
    cases i with
    | inl i =>
      show η.toRingHom ((fFiniteGroundFrame F).s0 i : K) = ψ ((fFiniteGroundFrame F).s0 i)
      rw [hψdef, groundEvalHom_apply, (fFiniteGroundFrame F).alT_s0, setYZero_C, evalMap_C]
      exact (T.an.al_s0 i).symm
    | inr b =>
      show η.toRingHom ((fFiniteGroundFrame F).ss b : K) = ψ ((fFiniteGroundFrame F).ss b)
      rw [hψdef, groundEvalHom_apply, (fFiniteGroundFrame F).alT_ss, evalMap_setYZero_generatorSeries_frameBasis F]
      exact congrArg η (sum_elim_varPBasisIndex F b).symm
  have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p T.an.kst P (Sum.elim (fFiniteGroundFrame F).s0 (fFiniteGroundFrame F).ss) (fFiniteGroundFrame F).pbst
    (fun y => ‖y‖₊) hadd (fun a b => (nnnorm_mul a b).le) (fun a => (nnnorm_pow a p).le) (fun a h => nnnorm_eq_zero.1 h)
    φ ψ ρ hρ hφ hψ hd hag
  exact (RingHom.congr_fun key c).symm

theorem evalMap_setYZero_groundTaylorHom (c : T.an.kst) :
    Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).alT c)) = η (c : K) :=
  evalMap_setYZero_groundTaylorHom_frameBasis F c

lemma evalMap_setYZero_eval₂_generatorSeries (Q : MvPolynomial (Fin (fFiniteGroundFrame F).m ⊕ Fin (fFiniteGroundFrame F).M1) T.an.kst) :
    Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F) (setYZero (MvPolynomial.eval₂ (fFiniteGroundFrame F).alT (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a) Q)) =
      η.toRingHom (MvPolynomial.eval₂ T.an.kst.subtype (Sum.elim F.h F.h1) Q) := by
  haveI := completeSpace T
  rw [Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.GeneratorSeriesEvaluation.evalMap_setYZero_eval₂_generatorSeries (fFiniteGroundFrame F) T.K'.subtype norm_coeffField_subtype (frameBasis F) (norm_frameBasis_le_one F)]
  exact eval₂_eq_ringHom_eval₂ _ _ _ _ _ (evalMap_setYZero_groundTaylorHom_frameBasis F) (evalMap_setYZero_generatorSeries_frameBasis F) Q

theorem evalMap_relationSeriesAtYZero_eq_zero (i : Fin (fFiniteGroundFrame F).nf) : Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap T.K'.subtype F.x ((fFiniteGroundFrame F).relationSeriesAtYZero i) = 0 := by
  show Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F)
    (setYZero (MvPolynomial.eval₂ (fFiniteGroundFrame F).alT (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a) ((fFiniteGroundFrame F).f i))) = 0
  rw [evalMap_setYZero_eval₂_generatorSeries F]
  exact (congrArg η ((evalGenerators_eq_zero_iff F (F.f i)).2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero η)

theorem evalMap_setYZero_ringPBasisSeries (b : Fin (fFiniteGroundFrame F).mτ) :
    Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).ringPBasisSeries b)) = η (ringPBasis F b) := by
  show Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.evalMap T.K'.subtype (frameBasis F)
    (setYZero (MvPolynomial.eval₂ (fFiniteGroundFrame F).alT (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a) ((fFiniteGroundFrame F).Tpol b))) = _
  rw [evalMap_setYZero_eval₂_generatorSeries F]
  exact congrArg η (evalGenerators_ringPBasisPoly F b)

theorem evalMap_relationSeries_and_groundTaylorHom :
    (∀ i, Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap T.K'.subtype F.x ((fFiniteGroundFrame F).relationSeriesAtYZero i) = 0) ∧
    ∀ c : T.an.kst, Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).alT c)) = η (c : K) :=
  ⟨evalMap_relationSeriesAtYZero_eq_zero F, evalMap_setYZero_groundTaylorHom F⟩

end Desingularization.LogResolution.DeckTransformations.FrameBasis
