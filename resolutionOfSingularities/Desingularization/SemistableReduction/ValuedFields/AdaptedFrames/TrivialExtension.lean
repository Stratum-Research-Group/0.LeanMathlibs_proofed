import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeltaFactor
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesBounds
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma constantCoeff_partialDeriv (b : Fin m) (f : series m P) : constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show ((((0 : Fin m →₀ ℕ) b + 1 : ℕ) : P) * coeff (0 + Finsupp.single b 1) f) = _
  simp

lemma det_linearPart_of_isAutomorphism {cc : Fin m → series m P} (h : IsAutomorphism cc) :
    ‖(Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.linearPart cc).det‖ = 1 := by
  have h2 := h.2
  unfold jacobian at h2
  rw [RingHom.map_det] at h2
  convert h2 using 3
  ext a b
  simp [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.linearPart, RingHom.mapMatrix_apply, constantCoeff_partialDeriv]

lemma integral_of_isAutomorphism {cc : Fin m → series m P} (h : IsAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0) :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.IntegralSubring cc := ⟨fun i I => (h.1 i).1 I, h0⟩

lemma supNorm_subst_automorphism {cc : Fin m → series m P} (h : IsAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0)
    {f : series m P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst cc f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.supNorm_subst_eq (integral_of_isAutomorphism h h0) (det_linearPart_of_isAutomorphism h) hf

lemma subst_sum_smul {cc : Fin m → series m P} (h0 : ∀ l, constantCoeff (cc l) = 0) {r : ℕ}
    (c : Fin r → P) (f : Fin r → series m P) :
    subst cc (∑ s, c s • f s) = ∑ s, c s • subst cc (f s) := by
  have hs := hasSubst_of_constantCoeff_zero h0
  rw [← coe_substAlgHom hs, map_sum]
  simp only [map_smul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

lemma fiber_zero (f : series n P) : fiberAt hj 0 f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f := by
  ext I
  show evalAt (0 : Fin j → P) (coordinateValuation hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [eval_at_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma exists_bound (Y : ChartDatum p η t j hj κ) (h : Y.S.M) : IsBounded (Y.Hj.ex h) :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isBounded_of_isRestricted (Y.Hj.restr h)

theorem block_zero_eq (Y : ChartDatum p η t j hj κ) {r : ℕ} (c : Fin r → P) (h : Fin r → Y.S.M) :
    blockBound Y.S hj 0 c h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have hGb : IsBounded (∑ s, c s • Y.Hj.ex (h s)) :=
    hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (exists_bound Y (h s))
  rw [← supNorm_subst_automorphism hcc hcc0 hGb, subst_sum_smul hcc0]
  simp_rw [hccΨ]
  unfold blockBound
  simp_rw [fiber_zero]
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  refine (Equiv.iSup_comp (g := fun J => ‖coeff J (∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))‖)
    (Finsupp.domCongr e).toEquiv).symm.trans ?_
  congr 1; funext I
  rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  simp only [map_sum, map_smul, hΨ]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

def trivialExtension (hP : LargeAction k P) : FieldExtensionData k P where
  Q := P
  big := hP
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma map_trivial (hP : LargeAction k P) {σ : Type} (f : MvPowerSeries σ P) :
    map ((trivialExtension hP).i : P →+* (trivialExtension hP).Q) f = f := by
  ext I; rfl

lemma isIso_of_mem_group {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := hg x hx
    have : g x = x + (g x - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
    exact max_eq_left h1.le

lemma phi_zero (S : AdditiveCurves.ChartPredatum p η t j) (h : S.M) : evalAt (0 : Fin n → P) (S.Φ h) = η h := by
  rw [eval_at_zero, S.vc.const]; rfl

lemma trans_trivial (Y : ChartDatum p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ (∀ h : Y.S.M, g (η h) = evalAt z (Y.Hj.ex h)) ∧
      ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g (c s) • Y.Hj.ex (h s)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨g, h1, h2, h3⟩ := Y.Hj.trans (trivialExtension Y.T.big) z hz
  refine ⟨g, h1, fun h => ?_, fun r c h => ?_⟩
  · have := h2 h; rw [map_trivial] at this; exact this
  · have := h3 r c h; simp only [map_trivial] at this; exact this

theorem sameBlock_of_point (Y : ChartDatum p η t j hj κ) (hP : polynomialHom Y.S hj) {z : Fin (n - j) → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) {bb : Fin n → P} (hbb : ∀ m, ‖bb m‖ < 1)
    (hQ : ∀ h : Y.S.M, evalAt z (Y.Hj.ex h) = evalAt bb (Y.S.Φ h)) :
    IsInSameBlock Y.S hj 0 (fun m => bb (Fin.castLE hj m)) := by
  have := completeSpace_of_inverseLimit Y
  obtain ⟨g, hgG, hgη, hgN⟩ := trans_trivial Y hz
  have hgη' : ∀ h : Y.S.M, g (η h) = evalAt bb (Y.S.Φ h) := fun h => (hgη h).trans (hQ h)
  have hiso : ∀ x, ‖g x‖ = ‖x‖ := isIso_of_mem_group hgG
  have h0 : ∀ m, ‖(0 : Fin n → P) m‖ < 1 := fun m => by simp
  have H0 : ∀ h : Y.S.M, g (evalAt 0 (Y.S.Φ h)) = evalAt bb (Y.S.Φ h) := fun h => by
    rw [phi_zero]; exact hgη' h
  have hblk := ((hP.1 g bb hiso hbb hgη').2 0 bb 0 bb h0 hbb h0 hbb H0 H0).2
  refine ⟨⟨fun m => by simp, fun m => hbb _, fun m => ?_⟩, fun r c h => ?_⟩
  · set tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hmem : ((tm : Y.S.M) : K) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩
    have e1 : evalAt (0 : Fin j → P) (beta Y.S hj m) = η tm := by
      rw [eval_at_zero]; unfold beta; rw [constantCoeff_varChange, Y.S.vc.const]; rfl
    have e2 : evalAt (fun m => bb (Fin.castLE hj m)) (beta Y.S hj m) = η tm := by
      unfold beta
      rw [← eval_base hj bb (Y.S.base ⟨Fin.castLE hj m, m.2⟩), ← hQ tm, Y.Hj.base tm hmem, eval_C]
    rw [e1, e2]
  · have key := hblk r (fun s => g.symm (c s)) h
    simp only [AlgEquiv.apply_symm_apply] at key
    rw [key]
    show blockBound Y.S hj 0 c h = blockBound Y.S hj 0 _ h
    rw [block_zero_eq, block_zero_eq, ← hgN r (fun s => g.symm (c s)) h]
    simp only [AlgEquiv.apply_symm_apply]
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
