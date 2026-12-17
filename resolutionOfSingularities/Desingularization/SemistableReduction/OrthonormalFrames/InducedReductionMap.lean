import Desingularization.SemistableReduction.OrthonormalFrames.CombinationOfImages
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsCombinationOfImages ex (X l : MvPowerSeries (Fin m) Q))

abbrev ResiduePolynomialRing (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] := MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)

include hr in
lemma IsCombinationOfImages.sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hf' : IsCombinationOfImages ex f') : IsCombinationOfImages ex (f - f') := by
  have := hf.add hr (hf'.smul hr (-1)); simpa [sub_eq_add_neg] using this

include hr in
lemma isCombinationOfImages_one : IsCombinationOfImages ex (1 : MvPowerSeries (Fin m) Q) := by
  have := isCombinationOfImages_image hr 1; rwa [map_one] at this

include hr in
lemma isCombinationOfImages_C (c : Q) : IsCombinationOfImages ex (C c : MvPowerSeries (Fin m) Q) := by
  have := (isCombinationOfImages_one hr).smul hr c
  rwa [smul_eq_C_mul, mul_one] at this

include hr hX in
lemma exists_lift_isCombinationOfImages (x : ResiduePolynomialRing m Q) : ∃ f, IsCombinationOfImages ex f ∧ f ∈ integralRestrictedSubring (Fin m) Q ∧ reduction f = x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, rfl⟩ := exists_residueOrZero_eq a
    exact ⟨C c, isCombinationOfImages_C hr c, C_mem_integralRestrictedSubring hc, reduction_C hc⟩
  | add p q hp hq =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp; obtain ⟨f', hf', hf'I, rfl⟩ := hq
    exact ⟨f + f', hf.add hr hf', (integralRestrictedSubring _ Q).add_mem hfI hf'I, reduction_add hfI hf'I⟩
  | mul_X p l hp =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp
    exact ⟨f * X l, hf.mul hr (hX l), (integralRestrictedSubring _ Q).mul_mem hfI (X_mem_integralRestrictedSubring l), by rw [reduction_mul hfI (X_mem_integralRestrictedSubring l), reduction_X]⟩

noncomputable def chosenLift (x : ResiduePolynomialRing m Q) : MvPowerSeries (Fin m) Q := (exists_lift_isCombinationOfImages hr hX x).choose
lemma chosenLift_spec (x : ResiduePolynomialRing m Q) : IsCombinationOfImages ex (chosenLift hr hX x) ∧ chosenLift hr hX x ∈ integralRestrictedSubring (Fin m) Q ∧ reduction (chosenLift hr hX x) = x :=
  (exists_lift_isCombinationOfImages hr hX x).choose_spec

noncomputable def inducedReductionMap (g : Q ≃+* Q) (x : ResiduePolynomialRing m Q) : ResiduePolynomialRing m Q := reduction (actOnCombination ex g (chosenLift hr hX x))

variable {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g)
include hr hg

lemma actOnCombination_mem_integralRestrictedSubring {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hfI : f ∈ integralRestrictedSubring (Fin m) Q) :
    actOnCombination ex g f ∈ integralRestrictedSubring (Fin m) Q :=
  mem_integralRestrictedSubring_of_supNorm_le_one ((hf.actOnCombination hr hg).isRestricted hr) (by rw [supNorm_actOnCombination hr hg hf]; exact supNorm_le_one_of_mem_integralRestrictedSubring hfI)

lemma inducedReductionMap_reduction {f : MvPowerSeries (Fin m) Q} (hf : IsCombinationOfImages ex f) (hfI : f ∈ integralRestrictedSubring (Fin m) Q) :
    inducedReductionMap hr hX g (reduction f) = reduction (actOnCombination ex g f) := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX (reduction f)
  unfold inducedReductionMap
  apply reduction_congr_of_supNorm_sub_lt_one (actOnCombination_mem_integralRestrictedSubring hr hg h1 h2) (actOnCombination_mem_integralRestrictedSubring hr hg hf hfI)
  rw [← actOnCombination_sub hr hg h1 hf, supNorm_actOnCombination hr hg (h1.sub hr hf)]
  exact (reduction_eq_zero_iff ((integralRestrictedSubring _ Q).sub_mem h2 hfI)).1 (by rw [reduction_sub h2 hfI, h3, sub_self])

noncomputable def inducedRingHom : ResiduePolynomialRing m Q →+* ResiduePolynomialRing m Q where
  toFun := inducedReductionMap hr hX g
  map_one' := by
    rw [← reduction_one, inducedReductionMap_reduction hr hX hg (isCombinationOfImages_one hr) ((integralRestrictedSubring _ Q).one_mem), actOnCombination_one hr hg, reduction_one]
  map_mul' x y := by
    obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := chosenLift_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_mul h2 h2']
    rw [inducedReductionMap_reduction hr hX hg (h1.mul hr h1') ((integralRestrictedSubring _ Q).mul_mem h2 h2'), actOnCombination_mul hr hg h1 h1',
      reduction_mul (actOnCombination_mem_integralRestrictedSubring hr hg h1 h2) (actOnCombination_mem_integralRestrictedSubring hr hg h1' h2')]
    rfl
  map_zero' := by
    rw [← reduction_zero, inducedReductionMap_reduction hr hX hg (by simpa using isCombinationOfImages_C hr (0 : Q)) ((integralRestrictedSubring _ Q).zero_mem)]
    have : actOnCombination ex g 0 = 0 := by
      have := actOnCombination_smul hr hg 0 (isCombinationOfImages_one hr); simpa using this
    rw [this, reduction_zero]
  map_add' x y := by
    obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := chosenLift_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_add h2 h2']
    rw [inducedReductionMap_reduction hr hX hg (h1.add hr h1') ((integralRestrictedSubring _ Q).add_mem h2 h2'), actOnCombination_add hr hg h1 h1',
      reduction_add (actOnCombination_mem_integralRestrictedSubring hr hg h1 h2) (actOnCombination_mem_integralRestrictedSubring hr hg h1' h2')]
    rfl

lemma inducedReductionMap_C (a : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) : inducedReductionMap hr hX g (MvPolynomial.C a) = MvPolynomial.C a := by
  obtain ⟨c, hc, rfl⟩ := exists_residueOrZero_eq a
  have : actOnCombination ex g (C c) = C (g c) := by
    have := actOnCombination_smul hr hg c (isCombinationOfImages_one hr); simpa [smul_eq_C_mul, actOnCombination_one hr hg] using this
  have hgc : ‖g c‖ ≤ 1 := by rw [norm_map_of_preservesSupNormOfCombinations hg]; exact hc
  have h0 : MvPolynomial.C (residueOrZero c) = reduction (C c : MvPowerSeries (Fin m) Q) := (reduction_C hc).symm
  rw [h0, inducedReductionMap_reduction hr hX hg (isCombinationOfImages_C hr c) (C_mem_integralRestrictedSubring hc), this, reduction_C hgc, reduction_C hc]
  congr 1
  by_cases h0 : c = 0
  · simp [h0]
  · exact residueOrZero_eq_of_norm_sub_lt_one hgc hc ((hg.1 c h0).trans_le hc)

noncomputable def inducedAlgHom : ResiduePolynomialRing m Q →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResiduePolynomialRing m Q :=
  { inducedRingHom hr hX hg with commutes' := fun a => inducedReductionMap_C hr hX hg a }

lemma inducedAlgHom_apply (x : ResiduePolynomialRing m Q) : inducedAlgHom hr hX hg x = inducedReductionMap hr hX g x := rfl

lemma inducedReductionMap_symm_apply_inducedReductionMap (x : ResiduePolynomialRing m Q) : inducedReductionMap hr hX g.symm (inducedReductionMap hr hX g x) = x := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x
  conv_lhs => rw [← h3]
  rw [inducedReductionMap_reduction hr hX hg h1 h2, inducedReductionMap_reduction hr hX hg.symm (h1.actOnCombination hr hg) (actOnCombination_mem_integralRestrictedSubring hr hg h1 h2)]
  obtain ⟨r, c, h, hf⟩ := h1
  rw [actOnCombination_eq_sum hr hg hf, actOnCombination_eq_sum hr hg.symm rfl]
  simp only [RingEquiv.symm_apply_apply]
  rw [← hf, h3]

noncomputable def inducedAlgEquiv : ResiduePolynomialRing m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResiduePolynomialRing m Q :=
  AlgEquiv.ofAlgHom (inducedAlgHom hr hX hg) (inducedAlgHom hr hX hg.symm)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, inducedAlgHom_apply, AlgHom.id_apply]
      have := inducedReductionMap_symm_apply_inducedReductionMap hr hX hg.symm x
      simpa only [RingEquiv.symm_symm] using this)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, inducedAlgHom_apply, AlgHom.id_apply]
      exact inducedReductionMap_symm_apply_inducedReductionMap hr hX hg x)

lemma inducedAlgEquiv_apply (x : ResiduePolynomialRing m Q) : inducedAlgEquiv hr hX hg x = inducedReductionMap hr hX g x := rfl
lemma inducedAlgEquiv_symm_apply (x : ResiduePolynomialRing m Q) : (inducedAlgEquiv hr hX hg).symm x = inducedReductionMap hr hX g.symm x := rfl

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsCombinationOfImages ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def frameElement (a : Fin M) : MvPowerSeries (Fin m) Q := ∑ l, B a l • ex (hfam l)

lemma isCombinationOfImages_frameElement (a : Fin M) : IsCombinationOfImages ex (frameElement (ex := ex) hfam B a) := ⟨M, B a, hfam, rfl⟩

include hr in
theorem inducedAlgEquiv_mem_adjoin_frame {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) (hxr : ∀ a, frameElement (ex := ex) hfam B a ∈ integralRestrictedSubring (Fin m) Q)
    (U : Matrix (Fin M) (Fin M) Q) (hU : ∀ a b, ‖U a b‖ ≤ 1)
    (hgB : ∀ a l, g (B a l) = ∑ b, U a b * B b l) :
    ∀ y ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameElement (ex := ex) hfam B a)),
      inducedAlgEquiv hr hX hg y ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameElement (ex := ex) hfam B a)) := by
  set S := Set.range fun a => reduction (frameElement (ex := ex) hfam B a)
  have hgen : ∀ a, inducedAlgEquiv hr hX hg (reduction (frameElement (ex := ex) hfam B a)) ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S := by
    intro a
    rw [inducedAlgEquiv_apply, inducedReductionMap_reduction hr hX hg (isCombinationOfImages_frameElement hfam B a) (hxr a),
      actOnCombination_eq_sum hr hg (f := frameElement (ex := ex) hfam B a) (c := B a) (h := hfam) rfl]
    have : ∑ l, g (B a l) • ex (hfam l) = ∑ b, U a b • frameElement (ex := ex) hfam B b := by
      simp only [hgB, frameElement, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [this, reduction_sum _ _ fun b _ => smul_mem_integralRestrictedSubring (hU a b) (hxr b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hU a b) (hxr b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  intro y hy
  have h1 : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S ≤ (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S).comap (inducedAlgEquiv hr hX hg : ResiduePolynomialRing m Q →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResiduePolynomialRing m Q) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hgen a
  exact h1 hy

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsCombinationOfImages ex (X l : MvPowerSeries (Fin m) Q))

include hr in
lemma evalAt_sum_smul {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ s, c s • ex (h s)) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (ex (h s)) := by
  classical
  have : ∀ T : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ s ∈ T, c s • ex (h s)) = ∑ s ∈ T, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (ex (h s)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        evalAt_add_of_isRestricted hz (isRestricted_smul _ (hr _)) (isRestr_sum _ _ fun s _ => isRestricted_smul _ (hr _)),
        evalAt_smul_eq_mul hz, ih]
  exact this Finset.univ

include hr in
theorem eval_residue_eq_eval_zero_of_inducedReductionMap_eq_self {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) (x : ResiduePolynomialRing m Q) (hx : inducedReductionMap hr hX g x = x)
    {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgz : ∀ h, g (constantCoeff (ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) :
    MvPolynomial.eval (fun l => residueOrZero (z l)) x = MvPolynomial.eval 0 x := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x
  set f := chosenLift hr hX x
  have hx' : inducedReductionMap hr hX g.symm x = x := by
    have := inducedReductionMap_symm_apply_inducedReductionMap hr hX hg x; rw [hx] at this; exact this
  have hm : reduction (actOnCombination ex g.symm f) = reduction f := by
    rw [← inducedReductionMap_reduction hr hX hg.symm h1 h2, h3, hx']
  have hmI := actOnCombination_mem_integralRestrictedSubring hr hg.symm h1 h2
  have hsd : Desingularization.NonarchimedeanAnalysis.supNorm (actOnCombination ex g.symm f - f) < 1 :=
    (reduction_eq_zero_iff ((integralRestrictedSubring _ Q).sub_mem hmI h2)).1 (by rw [reduction_sub hmI h2, hm, sub_self])
  have hcc : ‖constantCoeff (actOnCombination ex g.symm f) - constantCoeff f‖ < 1 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestr ((integralRestrictedSubring _ Q).sub_mem hmI h2).2) 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub] at this
    exact this.trans_lt hsd
  obtain ⟨r, c, h, hf⟩ := h1
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum z f = g (constantCoeff (actOnCombination ex g.symm f)) := by
    rw [actOnCombination_eq_sum hr hg.symm hf, hf, evalAt_sum_smul hr hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [smul_eq_C_mul, map_mul, constantCoeff_C, RingEquiv.apply_symm_apply, hgz]
  have hle1 : ‖constantCoeff (actOnCombination ex g.symm f)‖ ≤ 1 := by
    have := hmI.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hle2 : ‖constantCoeff f‖ ≤ 1 := by
    have := h2.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hg1 : ‖g (constantCoeff (actOnCombination ex g.symm f)) - constantCoeff (actOnCombination ex g.symm f)‖ < 1 := by
    by_cases h0 : constantCoeff (actOnCombination ex g.symm f) = 0
    · rw [h0, map_zero, sub_zero, norm_zero]; exact one_pos
    · exact (hg.1 _ h0).trans_le hle1
  have hdist : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - constantCoeff f‖ < 1 := by
    rw [hev]
    have := IsUltrametricDist.norm_add_le_max
      (g (constantCoeff (actOnCombination ex g.symm f)) - constantCoeff (actOnCombination ex g.symm f))
      (constantCoeff (actOnCombination ex g.symm f) - constantCoeff f)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt hg1 hcc)
  obtain ⟨hev1, hev2⟩ := residueOrZero_evalAt h2 hz
  rw [← h3, ← hev2, residueOrZero_eq_of_norm_sub_lt_one hev1 hle2 hdist, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq, coeff_reduction h2.2, coeff_zero_eq_constantCoeff_apply]

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
