import Desingularization.LogResolution.AdditivePolynomials.TaylorExpansionOfDeck
import Desingularization.BoundedPowerSeries.IntegralSubstInverse
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma constantCoeff_formalPartialDeriv (b : Fin m) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show ((((0 : Fin m →₀ ℕ) b + 1 : ℕ) : P) * coeff (0 + Finsupp.single b 1) f) = _
  simp

lemma norm_det_linearPartMatrix_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) :
    ‖(Desingularization.PolydiscAutomorphisms.SubstitutionInverse.linearPartMatrix cc).det‖ = 1 := by
  have h2 := h.2
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian at h2
  rw [RingHom.map_det] at h2
  convert h2 using 3
  ext a b
  simp [Desingularization.PolydiscAutomorphisms.SubstitutionInverse.linearPartMatrix, RingHom.mapMatrix_apply, constantCoeff_formalPartialDeriv]

lemma isIntegralZeroConst_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0) :
    Desingularization.PolydiscAutomorphisms.SubstitutionInverse.IsIntegralZeroConst cc := ⟨fun i I => (h.1 i).1 I, h0⟩

lemma supNorm_subst_of_isPolydiscAutomorphism {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism cc) (h0 : ∀ l, constantCoeff (cc l) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst cc f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.PolydiscAutomorphisms.SubstitutionInverse.supNorm_subst_eq (isIntegralZeroConst_of_isPolydiscAutomorphism h h0) (norm_det_linearPartMatrix_of_isPolydiscAutomorphism h) hf

lemma subst_sum_smul {cc : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ l, constantCoeff (cc l) = 0) {r : ℕ}
    (c : Fin r → P) (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst cc (∑ s, c s • f s) = ∑ s, c s • subst cc (f s) := by
  have hs := hasSubst_of_constantCoeff_zero h0
  rw [← coe_substAlgHom hs, map_sum]
  simp only [map_smul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma fiberAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictToFiberAt hj 0 f = restrictToFiber (j := j) f := by
  ext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (fiberCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  rw [evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
  simp

lemma hasBoundedCoeffs_hull_expansion (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.Hj.ex h) :=
  Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.hasBoundedCoeffs_of_isRestricted (Y.Hj.restr h)

theorem blockNorm_zero (Y : DescentLevel p η t j hj κ) {r : ℕ} (c : Fin r → P) (h : Fin r → Y.S.M) :
    blockNorm Y.S hj 0 c h = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Y.Hj.ex (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_hull_expansion Y (h s))
  rw [← supNorm_subst_of_isPolydiscAutomorphism hcc hcc0 hGb, subst_sum_smul hcc0]
  simp_rw [hccΨ]
  unfold blockNorm
  simp_rw [fiberAt_zero]
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  refine (Equiv.iSup_comp (g := fun J => ‖coeff J (∑ s, c s • restrictToFiber (j := j) (Y.S.Φ (h s)))‖)
    (Finsupp.domCongr e).toEquiv).symm.trans ?_
  congr 1; funext I
  rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  simp only [map_sum, map_smul, hΨ]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

def trivialExtension (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : BigIsometricExtension k P where
  Q := P
  big := hP
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma map_trivialExtension_embedding (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {σ : Type} (f : MvPowerSeries σ P) :
    map ((trivialExtension hP).i : P →+* (trivialExtension hP).Q) f = f := by
  ext I; rfl

lemma norm_map_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := hg x hx
    have : g x = x + (g x - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
    exact max_eq_left h1.le

lemma evalTsum_zero_seriesMap (S : AlgClosedValuedFields.TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (S.Φ h) = η h := by
  rw [evalTsum_zero, S.vc.const]; rfl

lemma exists_algEquiv_trivialOnGraded_eq_evalTsum (Y : DescentLevel p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)) ∧
      ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Y.Hj.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s)) := by
  obtain ⟨g, h1, h2, h3⟩ := Y.Hj.trans (trivialExtension Y.T.big) z hz
  refine ⟨g, h1, fun h => ?_, fun r c h => ?_⟩
  · have := h2 h; rw [map_trivialExtension_embedding] at this; exact this
  · have := h3 r c h; simp only [map_trivialExtension_embedding] at this; exact this

theorem sameBlock_of_evalTsum_eq (Y : DescentLevel p η t j hj κ) (hP : IsometriesPermuteFibers Y.S hj) {z : Fin (n - j) → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) {bb : Fin n → P} (hbb : ∀ m, ‖bb m‖ < 1)
    (hQ : ∀ h : Y.S.M, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h)) :
    SameBlock Y.S hj 0 (fun m => bb (Fin.castLE hj m)) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨g, hgG, hgη, hgN⟩ := exists_algEquiv_trivialOnGraded_eq_evalTsum Y hz
  have hgη' : ∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h) := fun h => (hgη h).trans (hQ h)
  have hiso : ∀ x, ‖g x‖ = ‖x‖ := norm_map_of_trivialOnGraded hgG
  have h0 : ∀ m, ‖(0 : Fin n → P) m‖ < 1 := fun m => by simp
  have H0 : ∀ h : Y.S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (Y.S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum bb (Y.S.Φ h) := fun h => by
    rw [evalTsum_zero_seriesMap]; exact hgη' h
  have hblk := ((hP.1 g bb hiso hbb hgη').2 0 bb 0 bb h0 hbb h0 hbb H0 H0).2
  refine ⟨⟨fun m => by simp, fun m => hbb _, fun m => ?_⟩, fun r c h => ?_⟩
  · set tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hmem : ((tm : Y.S.M) : K) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (baseMap Y.S hj m) = η tm := by
      rw [evalTsum_zero]; unfold baseMap; rw [constantCoeff_fiberCoeff, Y.S.vc.const]; rfl
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => bb (Fin.castLE hj m)) (baseMap Y.S hj m) = η tm := by
      unfold baseMap
      rw [← evalTsum_eq_fiberCoeff_of_varsSubset hj bb (Y.S.base ⟨Fin.castLE hj m, m.2⟩), ← hQ tm, Y.Hj.base tm hmem, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    rw [e1, e2]
  · have key := hblk r (fun s => g.symm (c s)) h
    simp only [AlgEquiv.apply_symm_apply] at key
    rw [key]
    show blockNorm Y.S hj 0 c h = blockNorm Y.S hj 0 _ h
    rw [blockNorm_zero, blockNorm_zero, ← hgN r (fun s => g.symm (c s)) h]
    simp only [AlgEquiv.apply_symm_apply]
end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
