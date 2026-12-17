import Desingularization.LogResolution.AdditivePolynomials.IsometricDeckExtensionNorm
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma pi_norm_eq_of_norm_eq {ι : Type*} [Fintype ι] {P : Type u} [NormedField P] {u w : ι → P}
    (h : ∀ i, ‖u i‖ = ‖w i‖) : ‖u‖ = ‖w‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (h i).le.trans (norm_le_pi_norm w i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (h i).ge.trans (norm_le_pi_norm u i)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma hasBoundedCoeffs_baseState_seriesMap (h : Y.S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h) := ⟨_, Y.S₀.vc.contr h⟩

lemma exists_mem_coeffField_apply_eq_of_isDeckTransformation {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d)
    (m : Fin j) : ∃ hm : η (t (Fin.castLE hj m)) ∈ Y.Kj, (d ⟨_, hm⟩ : P) = η (t (Fin.castLE hj m)) := by
  let tm0 : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hup0 : Y.S₀.Φ tm0 = baseToAll hj (baseMap Y.S₀ hj m) :=
    eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S₀.base ⟨Fin.castLE hj m, m.2⟩)
  let f := ofBounded Y (hasBoundedCoeffs_baseState_seriesMap Y tm0)
  have hξ : Y.ξ f = η (t (Fin.castLE hj m)) := Y.ξ_L tm0 f rfl
  have hm : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
    rw [Y.Kj_eq]
    exact (le_sup_right : Subfield.closure _ ≤ _)
      (Subfield.subset_closure ⟨f, baseMap Y.S₀ hj m, hup0, hξ.symm⟩)
  refine ⟨hm, ?_⟩
  rw [hd.1 f f (baseMap Y.S₀ hj m) ⟨_, hm⟩ hup0 (by rw [hδ.2.1 m]; exact hup0) hξ.symm, hξ]

variable [CompleteSpace P] [CharP P p]

theorem sameBlock_zero_of_displacement_lt_one (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hT : TaylorExpansionProperties Y) (hFiberPreserving : IsometriesPermuteFibers Y.S hj)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj}
    (hd : IsIsometricExtensionOfDeck Y δ₀ d) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) : SameBlock Y.S hj 0 a := by
  set ρ := displacement δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have haρ := norm_le_displacement_of_isDeckDisplacementValue Y hδ.1 hval
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => (haρ m).trans_lt hdisp
  obtain ⟨g, hgiso, hgK⟩ := exists_isometric_algEquiv_eq_evalTaylorAtBasePoint Y hUE hT ha hρ0 hdisp haρ
  have hgd : ∀ x : Y.Kj, g x = d x := fun x => by
    have := hgK (Subfield.inclusion Y.Kj_le x)
    rw [evalTaylorAtBasePoint_eq_of_isIsometricExtensionOfDeck Y hUU hδ.1 hdisp hval hd ha x] at this; exact this
  have hA : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (extendByZero hj a) := fun i => by
    unfold extendByZero; split_ifs
    · exact ha _
    · simp
  have hgη : ∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero hj a) (Y.S.Φ h) := fun h => by
    have := hgK ⟨η h, hT.memK h⟩; rw [evalTaylorAtBasePoint_apply, hT.taylor_eq_seriesMap h _ rfl] at this; exact this
  have hconst : ∀ h : Y.S.M, Desingularization.NonarchimedeanAnalysis.evalTsum 0 (Y.S.Φ h) = η h := fun h => by
    rw [evalTsum_zero]; exact Y.S.vc.const h
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin n → P) := fun i => by simp
  have hP := (hFiberPreserving.1 g (extendByZero hj a) hgiso hA hgη).2 0 (extendByZero hj a) 0 (extendByZero hj a) h0D hA h0D hA
    (fun h => by rw [hconst, hgη]) (fun h => by rw [hconst, hgη])
  have hpa : (fun m => extendByZero hj a (Fin.castLE hj m)) = a := funext (extendByZero_castLE hj a)
  have hblk : ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → Y.S.M),
      blockNorm Y.S hj a (fun s => g (x s)) h = blockNorm Y.S hj 0 x h := fun r x h => by
    have := hP.2 r x h; rw [hpa] at this; exact this
  refine ⟨⟨fun m => by simp, ha, fun m => ?_⟩, fun r x h => ?_⟩
  · let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hup : Y.S.Φ tm = baseToAll hj (baseMap Y.S hj m) :=
      eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S.base ⟨Fin.castLE hj m, m.2⟩)
    obtain ⟨hm, hdm⟩ := exists_mem_coeffField_apply_eq_of_isDeckTransformation Y hδ hd m
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap Y.S hj m) = g (η tm) := by
      rw [hgη, hup, evalTsum_baseToAll, hpa]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap Y.S hj m) = η tm := by
      rw [evalTsum_zero, ← constantCoeff_baseToAll hj, ← hup, ← evalTsum_zero, hconst]
    rw [e1, e2]
    have : g (η tm) = d ⟨_, hm⟩ := hgd ⟨_, hm⟩
    rw [this, hdm]
  · obtain ⟨O⟩ := nonempty_subfieldOrthonormalBasis Y r h
    have e := hblk r (fun s => g.symm (x s)) h
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, O.blockNorm_zero_eq_norm_sum_mul_coords hT (fun s => g.symm (x s)), (O.map hdisp hd).blockNorm_zero_eq_norm_sum_mul_coords hT x]
    show ‖(fun l : Fin O.t' => ∑ s, x s * (d ⟨O.B s l, O.hB s l⟩ : P))‖ =
      ‖(fun l : Fin O.t' => ∑ s, g.symm (x s) * O.B s l)‖
    refine (pi_norm_eq_of_norm_eq fun l => ?_).symm
    calc ‖∑ s, g.symm (x s) * O.B s l‖ = ‖g (∑ s, g.symm (x s) * O.B s l)‖ := (hgiso _).symm
      _ = _ := by
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, AlgEquiv.apply_symm_apply]
        congr 1
        exact hgd ⟨O.B s l, O.hB s l⟩
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
