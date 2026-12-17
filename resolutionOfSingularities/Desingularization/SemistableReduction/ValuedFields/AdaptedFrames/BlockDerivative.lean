import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TwistDerivative
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma pi_norm_congr {ι : Type*} [Fintype ι] {P : Type u} [NormedField P] {u w : ι → P}
    (h : ∀ i, ‖u i‖ = ‖w i‖) : ‖u‖ = ‖w‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).le.trans (norm_le_pi_norm w i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).ge.trans (norm_le_pi_norm u i))

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

lemma hasBoundedCoeffs_initialMap (h : Y.S₀.M) : IsBounded (Y.S₀.Φ h) := ⟨_, Y.S₀.vc.contr h⟩

lemma derivative_eq_of_baseField_invariant {δ₀ : Fin j → series j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) {d : Y.Kj ≃+* Y.Kj}
    (hd : BaseFieldExtension Y δ₀ d) (m : Fin j) :
    ∃ hm : η (t (Fin.castLE hj m)) ∈ Y.Kj, (d ⟨_, hm⟩ : P) = η (t (Fin.castLE hj m)) := by
  let tm0 : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hup0 : Y.S₀.Φ tm0 = chartLift hj (beta Y.S₀ hj m) :=
    eq_embed_of_varsIn hj (Y.S₀.base ⟨Fin.castLE hj m, m.2⟩)
  let f := order Y (hasBoundedCoeffs_initialMap Y tm0)
  have hξ : Y.ξ f = η (t (Fin.castLE hj m)) := Y.ξ_L tm0 f rfl
  have hm : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
    rw [Y.Kj_eq]
    exact (le_sup_right : Subfield.closure _ ≤ _)
      (Subfield.subset_closure ⟨f, beta Y.S₀ hj m, hup0, hξ.symm⟩)
  refine ⟨hm, ?_⟩
  rw [hd.1 f f (beta Y.S₀ hj m) ⟨_, hm⟩ hup0 (by rw [hδ.2.1 m]; exact hup0) hξ.symm, hξ]

variable [CompleteSpace P] [CharP P p]

theorem sameBlock_of_deckTransformation (hUU : HullDynamics.unitSubgroup.{u} p) (hUE : HullDynamics.universalExtension.{u}) (hT : TaylorData Y)
    (hPolynomialHom : polynomialHom Y.S hj)
    {δ₀ : Fin j → series j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1) {d : Y.Kj ≃+* Y.Kj}
    (hd : BaseFieldExtension Y δ₀ d) {a : Fin j → P} (hval : valuationAt Y δ₀ a) : IsInSameBlock Y.S hj 0 a := by
  set ρ := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => SeriesComposition.supNorm_nonneg _
  have haρ := norm_scalar_le Y hδ.1 hval
  have ha : IsInDomain a := fun m => (haρ m).trans_lt hdisp
  obtain ⟨g, hgiso, hgK⟩ := exists_generator Y hUE hT ha hρ0 hdisp haρ
  have hgd : ∀ x : Y.Kj, g x = d x := fun x => by
    have := hgK (Subfield.inclusion Y.Kj_le x)
    rw [approximationMap_eq_derivative Y hUU hδ.1 hdisp hval hd ha x] at this; exact this
  have hA : IsInDomain (basePoint hj a) := fun i => by
    unfold basePoint; split_ifs
    · exact ha _
    · simp
  have hgη : ∀ h : Y.S.M, g (η h) = evalAt (basePoint hj a) (Y.S.Φ h) := fun h => by
    have := hgK ⟨η h, hT.memK h⟩; rw [approximationMap_apply, hT.hasTaylorExpansion h _ rfl] at this; exact this
  have hconst : ∀ h : Y.S.M, evalAt 0 (Y.S.Φ h) = η h := fun h => by
    rw [evalAt_zero_eq_constantCoeff]; exact Y.S.vc.const h
  have h0D : IsInDomain (0 : Fin n → P) := fun i => by simp
  have hP := (hPolynomialHom.1 g (basePoint hj a) hgiso hA hgη).2 0 (basePoint hj a) 0 (basePoint hj a) h0D hA h0D hA
    (fun h => by rw [hconst, hgη]) (fun h => by rw [hconst, hgη])
  have hpa : (fun m => basePoint hj a (Fin.castLE hj m)) = a := funext (point_castLE hj a)
  have hblk : ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → Y.S.M),
      blockBound Y.S hj a (fun s => g (x s)) h = blockBound Y.S hj 0 x h := fun r x h => by
    have := hP.2 r x h; rw [hpa] at this; exact this
  refine ⟨⟨fun m => by simp, ha, fun m => ?_⟩, fun r x h => ?_⟩
  · let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hup : Y.S.Φ tm = chartLift hj (beta Y.S hj m) :=
      eq_embed_of_varsIn hj (Y.S.base ⟨Fin.castLE hj m, m.2⟩)
    obtain ⟨hm, hdm⟩ := derivative_eq_of_baseField_invariant Y hδ hd m
    have e1 : evalAt a (beta Y.S hj m) = g (η tm) := by
      rw [hgη, hup, evalAt_lift, hpa]
    have e2 : evalAt 0 (beta Y.S hj m) = η tm := by
      rw [evalAt_zero_eq_constantCoeff, ← constantCoeff_embed hj, ← hup, ← evalAt_zero_eq_constantCoeff, hconst]
    rw [e1, e2]
    have : g (η tm) = d ⟨_, hm⟩ := hgd ⟨_, hm⟩
    rw [this, hdm]
  · obtain ⟨O⟩ := exists_orthogonalBasis Y r h
    have e := hblk r (fun s => g.symm (x s)) h
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, O.block_zero hT (fun s => g.symm (x s)), (O.twist hdisp hd).block_zero hT x]
    show ‖(fun l : Fin O.t' => ∑ s, x s * (d ⟨O.B s l, O.hB s l⟩ : P))‖ =
      ‖(fun l : Fin O.t' => ∑ s, g.symm (x s) * O.B s l)‖
    refine (pi_norm_congr fun l => ?_).symm
    calc ‖∑ s, g.symm (x s) * O.B s l‖ = ‖g (∑ s, g.symm (x s) * O.B s l)‖ := (hgiso _).symm
      _ = _ := by
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, AlgEquiv.apply_symm_apply]
        congr 1
        exact hgd ⟨O.B s l, O.hB s l⟩
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
