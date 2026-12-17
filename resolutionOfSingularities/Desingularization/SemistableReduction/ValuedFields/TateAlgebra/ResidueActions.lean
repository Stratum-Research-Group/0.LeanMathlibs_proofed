import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.GroupActions
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
  (hX : ∀ l, IsInvariant ex (X l : MvPowerSeries (Fin m) Q))

abbrev ambientRing (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] := MvPolynomial (Fin m) (residue Q)

include hr in
lemma IsInvariant.sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hf' : IsInvariant ex f') : IsInvariant ex (f - f') := by
  have := hf.add hr (hf'.smul hr (-1)); simpa [sub_eq_add_neg] using this

include hr in
lemma one_mem_integers : IsInvariant ex (1 : MvPowerSeries (Fin m) Q) := by
  have := exists_mem_integers hr 1; rwa [map_one] at this

include hr in
lemma C_mem_integers (c : Q) : IsInvariant ex (C c : MvPowerSeries (Fin m) Q) := by
  have := (one_mem_integers hr).smul hr c
  rwa [smul_eq_C_mul, mul_one] at this

include hr hX in
lemma exists_lift_integers (x : ambientRing m Q) : ∃ f, IsInvariant ex f ∧ f ∈ integerRing (Fin m) Q ∧ reduction f = x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, rfl⟩ := residueCoeff_surjective a
    exact ⟨C c, C_mem_integers hr c, C_mem_integralSubring hc, reduction_C hc⟩
  | add p q hp hq =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp; obtain ⟨f', hf', hf'I, rfl⟩ := hq
    exact ⟨f + f', hf.add hr hf', (integerRing _ Q).add_mem hfI hf'I, reduction_add hfI hf'I⟩
  | mul_X p l hp =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp
    exact ⟨f * X l, hf.mul hr (hX l), (integerRing _ Q).mul_mem hfI (X_mem_integralSubring l), by rw [reduction_mul hfI (X_mem_integralSubring l), reduction_X]⟩

noncomputable def level (x : ambientRing m Q) : MvPowerSeries (Fin m) Q := (exists_lift_integers hr hX x).choose
lemma liftValuation_spec (x : ambientRing m Q) : IsInvariant ex (level hr hX x) ∧ level hr hX x ∈ integerRing (Fin m) Q ∧ reduction (level hr hX x) = x :=
  (exists_lift_integers hr hX x).choose_spec

noncomputable def reducedGroupElement (g : Q ≃+* Q) (x : ambientRing m Q) : ambientRing m Q := reduction (groupAction ex g (level hr hX x))

variable {g : Q ≃+* Q} (hg : grading ex g)
include hr hg

lemma action_mem_ideal {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hfI : f ∈ integerRing (Fin m) Q) :
    groupAction ex g f ∈ integerRing (Fin m) Q :=
  mem_integralSubring_of_norm_le_one ((hf.action hr hg).restrict hr) (by rw [supNorm_action hr hg hf]; exact gaussNorm_le_one_of_mem hfI)

lemma residueAction_reduction {f : MvPowerSeries (Fin m) Q} (hf : IsInvariant ex f) (hfI : f ∈ integerRing (Fin m) Q) :
    reducedGroupElement hr hX g (reduction f) = reduction (groupAction ex g f) := by
  obtain ⟨h1, h2, h3⟩ := liftValuation_spec hr hX (reduction f)
  unfold reducedGroupElement
  apply reduction_congr (action_mem_ideal hr hg h1 h2) (action_mem_ideal hr hg hf hfI)
  rw [← action_sub hr hg h1 hf, supNorm_action hr hg (h1.sub hr hf)]
  exact (reduction_eq_zero_iff ((integerRing _ Q).sub_mem h2 hfI)).1 (by rw [reduction_sub h2 hfI, h3, sub_self])

noncomputable def ringHomOfGroup : ambientRing m Q →+* ambientRing m Q where
  toFun := reducedGroupElement hr hX g
  map_one' := by
    rw [← reduction_one, residueAction_reduction hr hX hg (one_mem_integers hr) ((integerRing _ Q).one_mem), action_one hr hg, reduction_one]
  map_mul' x y := by
    obtain ⟨h1, h2, h3⟩ := liftValuation_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := liftValuation_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_mul h2 h2']
    rw [residueAction_reduction hr hX hg (h1.mul hr h1') ((integerRing _ Q).mul_mem h2 h2'), action_mul hr hg h1 h1',
      reduction_mul (action_mem_ideal hr hg h1 h2) (action_mem_ideal hr hg h1' h2')]
    rfl
  map_zero' := by
    rw [← reduction_zero, residueAction_reduction hr hX hg (by simpa using C_mem_integers hr (0 : Q)) ((integerRing _ Q).zero_mem)]
    have : groupAction ex g 0 = 0 := by
      have := action_smul hr hg 0 (one_mem_integers hr); simpa using this
    rw [this, reduction_zero]
  map_add' x y := by
    obtain ⟨h1, h2, h3⟩ := liftValuation_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := liftValuation_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_add h2 h2']
    rw [residueAction_reduction hr hX hg (h1.add hr h1') ((integerRing _ Q).add_mem h2 h2'), action_add hr hg h1 h1',
      reduction_add (action_mem_ideal hr hg h1 h2) (action_mem_ideal hr hg h1' h2')]
    rfl

lemma residueAction_C (a : residue Q) : reducedGroupElement hr hX g (MvPolynomial.C a) = MvPolynomial.C a := by
  obtain ⟨c, hc, rfl⟩ := residueCoeff_surjective a
  have : groupAction ex g (C c) = C (g c) := by
    have := action_smul hr hg c (one_mem_integers hr); simpa [smul_eq_C_mul, action_one hr hg] using this
  have hgc : ‖g c‖ ≤ 1 := by rw [norm_map hg]; exact hc
  have h0 : MvPolynomial.C (residueClass c) = reduction (C c : MvPowerSeries (Fin m) Q) := (reduction_C hc).symm
  rw [h0, residueAction_reduction hr hX hg (C_mem_integers hr c) (C_mem_integralSubring hc), this, reduction_C hgc, reduction_C hc]
  congr 1
  by_cases h0 : c = 0
  · simp [h0]
  · exact residueCoeff_congr hgc hc ((hg.1 c h0).trans_le hc)

noncomputable def algHomOfGroup : ambientRing m Q →ₐ[residue Q] ambientRing m Q :=
  { ringHomOfGroup hr hX hg with commutes' := fun a => residueAction_C hr hX hg a }

lemma algHom_apply (x : ambientRing m Q) : algHomOfGroup hr hX hg x = reducedGroupElement hr hX g x := rfl

lemma residueAction_symm_residueAction (x : ambientRing m Q) : reducedGroupElement hr hX g.symm (reducedGroupElement hr hX g x) = x := by
  obtain ⟨h1, h2, h3⟩ := liftValuation_spec hr hX x
  conv_lhs => rw [← h3]
  rw [residueAction_reduction hr hX hg h1 h2, residueAction_reduction hr hX hg.symm (h1.action hr hg) (action_mem_ideal hr hg h1 h2)]
  obtain ⟨r, c, h, hf⟩ := h1
  rw [action_eq hr hg hf, action_eq hr hg.symm rfl]
  simp only [RingEquiv.symm_apply_apply]
  rw [← hf, h3]

noncomputable def ringEquivOfGroup : ambientRing m Q ≃ₐ[residue Q] ambientRing m Q :=
  AlgEquiv.ofAlgHom (algHomOfGroup hr hX hg) (algHomOfGroup hr hX hg.symm)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, algHom_apply, AlgHom.id_apply]
      have := residueAction_symm_residueAction hr hX hg.symm x
      simpa only [RingEquiv.symm_symm] using this)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, algHom_apply, AlgHom.id_apply]
      exact residueAction_symm_residueAction hr hX hg x)

lemma algEquiv_apply (x : ambientRing m Q) : ringEquivOfGroup hr hX hg x = reducedGroupElement hr hX g x := rfl
lemma algEquiv_symm_apply (x : ambientRing m Q) : (ringEquivOfGroup hr hX hg).symm x = reducedGroupElement hr hX g.symm x := rfl

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
  (hX : ∀ l, IsInvariant ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def basisElement (a : Fin M) : MvPowerSeries (Fin m) Q := ∑ l, B a l • ex (hfam l)

lemma generator_mem_integers (a : Fin M) : IsInvariant ex (basisElement (ex := ex) hfam B a) := ⟨M, B a, hfam, rfl⟩

include hr in
theorem residueAction_adjoin {g : Q ≃+* Q} (hg : grading ex g) (hxr : ∀ a, basisElement (ex := ex) hfam B a ∈ integerRing (Fin m) Q)
    (U : Matrix (Fin M) (Fin M) Q) (hU : ∀ a b, ‖U a b‖ ≤ 1)
    (hgB : ∀ a l, g (B a l) = ∑ b, U a b * B b l) :
    ∀ y ∈ Algebra.adjoin (residue Q) (Set.range fun a => reduction (basisElement (ex := ex) hfam B a)),
      ringEquivOfGroup hr hX hg y ∈ Algebra.adjoin (residue Q) (Set.range fun a => reduction (basisElement (ex := ex) hfam B a)) := by
  set S := Set.range fun a => reduction (basisElement (ex := ex) hfam B a)
  have hgen : ∀ a, ringEquivOfGroup hr hX hg (reduction (basisElement (ex := ex) hfam B a)) ∈ Algebra.adjoin (residue Q) S := by
    intro a
    rw [algEquiv_apply, residueAction_reduction hr hX hg (generator_mem_integers hfam B a) (hxr a),
      action_eq hr hg (f := basisElement (ex := ex) hfam B a) (c := B a) (h := hfam) rfl]
    have : ∑ l, g (B a l) • ex (hfam l) = ∑ b, U a b • basisElement (ex := ex) hfam B b := by
      simp only [hgB, basisElement, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [this, reduction_sum _ _ fun b _ => smul_mem_integralSubring (hU a b) (hxr b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hU a b) (hxr b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  intro y hy
  have h1 : Algebra.adjoin (residue Q) S ≤ (Algebra.adjoin (residue Q) S).comap (ringEquivOfGroup hr hX hg : ambientRing m Q →ₐ[residue Q] ambientRing m Q) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hgen a
  exact h1 hy

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
  (hX : ∀ l, IsInvariant ex (X l : MvPowerSeries (Fin m) Q))

include hr in
lemma eval_linearCombination {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    evalAt z (∑ s, c s • ex (h s)) = ∑ s, c s * evalAt z (ex (h s)) := by
  classical
  have : ∀ T : Finset (Fin r), evalAt z (∑ s ∈ T, c s • ex (h s)) = ∑ s ∈ T, c s * evalAt z (ex (h s)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [eval_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add hz (isRestricted_smul _ (hr _)) (isRestricted_sum _ _ fun s _ => isRestricted_smul _ (hr _)),
        eval_smul hz, ih]
  exact this Finset.univ

include hr in
theorem eval_of_isInvariant {g : Q ≃+* Q} (hg : grading ex g) (x : ambientRing m Q) (hx : reducedGroupElement hr hX g x = x)
    {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgz : ∀ h, g (constantCoeff (ex h)) = evalAt z (ex h)) :
    MvPolynomial.eval (fun l => residueClass (z l)) x = MvPolynomial.eval 0 x := by
  obtain ⟨h1, h2, h3⟩ := liftValuation_spec hr hX x
  set f := level hr hX x
  have hx' : reducedGroupElement hr hX g.symm x = x := by
    have := residueAction_symm_residueAction hr hX hg x; rw [hx] at this; exact this
  have hm : reduction (groupAction ex g.symm f) = reduction f := by
    rw [← residueAction_reduction hr hX hg.symm h1 h2, h3, hx']
  have hmI := action_mem_ideal hr hg.symm h1 h2
  have hsd : supNorm (groupAction ex g.symm f - f) < 1 :=
    (reduction_eq_zero_iff ((integerRing _ Q).sub_mem hmI h2)).1 (by rw [reduction_sub hmI h2, hm, sub_self])
  have hcc : ‖constantCoeff (groupAction ex g.symm f) - constantCoeff f‖ < 1 := by
    have := norm_coeff_le_supNorm (isBounded_of_isRestricted ((integerRing _ Q).sub_mem hmI h2).2) 0
    rw [coeff_zero_eq_constantCoeff_apply, _root_.map_sub] at this
    exact this.trans_lt hsd
  obtain ⟨r, c, h, hf⟩ := h1
  have hev : evalAt z f = g (constantCoeff (groupAction ex g.symm f)) := by
    rw [action_eq hr hg.symm hf, hf, eval_linearCombination hr hz, _root_.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [smul_eq_C_mul, _root_.map_mul, constantCoeff_C, RingEquiv.apply_symm_apply, hgz]
  have hle1 : ‖constantCoeff (groupAction ex g.symm f)‖ ≤ 1 := by
    have := hmI.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hle2 : ‖constantCoeff f‖ ≤ 1 := by
    have := h2.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hg1 : ‖g (constantCoeff (groupAction ex g.symm f)) - constantCoeff (groupAction ex g.symm f)‖ < 1 := by
    by_cases h0 : constantCoeff (groupAction ex g.symm f) = 0
    · rw [h0, _root_.map_zero, sub_zero, norm_zero]; exact one_pos
    · exact (hg.1 _ h0).trans_le hle1
  have hdist : ‖evalAt z f - constantCoeff f‖ < 1 := by
    rw [hev]
    have := IsUltrametricDist.norm_add_le_max
      (g (constantCoeff (groupAction ex g.symm f)) - constantCoeff (groupAction ex g.symm f))
      (constantCoeff (groupAction ex g.symm f) - constantCoeff f)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt hg1 hcc)
  obtain ⟨hev1, hev2⟩ := residueCoeff_eval h2 hz
  rw [← h3, ← hev2, residueCoeff_congr hev1 hle2 hdist, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq, coeff_reduction h2.2, coeff_zero_eq_constantCoeff_apply]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
