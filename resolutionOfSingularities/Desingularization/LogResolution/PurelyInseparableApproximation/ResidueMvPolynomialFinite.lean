import Desingularization.LogResolution.PurelyInseparableApproximation.NormalizedFlagBasis
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsFiniteCombination ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} {hfam : Fin M → L} (Fb : NormalizedFlagBasis ex hfam)

include hr in
theorem NormalizedFlagBasis.inducedReductionMap_sub_reducedMember_mem_span {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) (s : Fin M) :
    inducedReductionMap hr hX g (Fb.reducedMember s) - Fb.reducedMember s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reducedMember '' {j | j < s}) := by
  by_cases hF : Fb.F s = 0
  · have h0 : Fb.reducedMember s = 0 := by rw [NormalizedFlagBasis.reducedMember, NormalizedFlagBasis.normalizedElem, hF, smul_zero, reduction_zero]
    rw [h0, show inducedReductionMap hr hX g 0 = 0 from (inducedReductionRingHom hr hX hg).map_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨huV, huI⟩ := Fb.normalized_isFiniteCombination_and_mem hr s
  have hun := Fb.supNorm_normalized_eq_one hr hF
  set lam := Fb.lam s
  have hlam : lam ≠ 0 := by
    intro h; have := Fb.lam_norm s; rw [← show lam = Fb.lam s from rfl, h, norm_zero] at this
    exact (inv_pos.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd s) hF)).ne' this.symm
  set S : Set (Fin M) := {j | j < s}
  set w := Fb.F s - ex (hfam s)
  have hw : w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := Fb.flag s
  have hwspan : w ∈ Submodule.span Q (Set.range fun a => ex (hfam a)) :=
    Submodule.span_mono (Set.image_subset_range _ _) hw
  have hwV := (isFiniteCombination_and_isRestricted_of_mem_span hr hwspan).1
  have hFs : Fb.F s = ex (hfam s) + w := by simp [w]
  have hgw : actOnCombination ex g w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := by
    obtain ⟨c, hc, hwc⟩ := exists_sum_smul_eq_of_mem_span_image _ S hw
    rw [actOnCombination_sum_smul hr hg hwc]
    exact sum_smul_mem_span_image (fun a => ex (hfam a)) S (fun j => g (c j))
      (fun j hj => by rw [hc j hj, map_zero])
  have hgu : actOnCombination ex g (Fb.normalizedElem s) = g lam • (ex (hfam s) + actOnCombination ex g w) := by
    rw [NormalizedFlagBasis.normalizedElem, actOnCombination_smul hr hg _ (Fb.elem_isFiniteCombination_and_isRestricted hr s).1, hFs, actOnCombination_add hr hg (isFiniteCombination_generator hr _) hwV, actOnCombination_generator hr hg]
  set μ := g lam * lam⁻¹
  have hμu : μ • Fb.normalizedElem s = g lam • (ex (hfam s) + w) := by
    rw [NormalizedFlagBasis.normalizedElem, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one, hFs]
  set r := actOnCombination ex g (Fb.normalizedElem s) - μ • Fb.normalizedElem s
  have hr_eq : r = g lam • (actOnCombination ex g w - w) := by
    simp only [r, hgu, hμu, smul_add, smul_sub]; abel
  have hrspan : r ∈ Submodule.span Q (Fb.F '' S) := by
    rw [Fb.fl_eq, hr_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgw hw)
  have hμn : ‖μ‖ = 1 := by
    rw [norm_mul, norm_inv, norm_apply_eq_norm hg, mul_inv_cancel₀ (norm_ne_zero_iff.2 hlam)]
  have hgI := actOnCombination_mem_integralRestrictedSeries hr hg huV huI
  have hμI : μ • Fb.normalizedElem s ∈ integralRestrictedSeries (Fin m) Q := smul_mem_integralRestrictedSeries hμn.le huI
  have hrI : r ∈ integralRestrictedSeries (Fin m) Q := (integralRestrictedSeries _ Q).sub_mem hgI hμI
  have hrd := Fb.reduction_mem_span_reducedMember hr S hrspan (supNorm_le_one_of_mem hrI)
  have hμ1 : residueOrZero μ = 1 := by
    rw [← residueOrZero_one (E := Q)]
    refine residueOrZero_eq_of_norm_sub_lt_one hμn.le (by simp) ?_
    have : μ - 1 = (g lam - lam) * lam⁻¹ := by
      simp only [μ]; field_simp
    rw [this, norm_mul, norm_inv]
    rw [mul_inv_lt_iff₀ (norm_pos_iff.2 hlam), one_mul]
    exact hg.1 lam hlam
  have hsplit : actOnCombination ex g (Fb.normalizedElem s) = μ • Fb.normalizedElem s + r := by simp [r]
  rw [NormalizedFlagBasis.reducedMember, inducedReductionMap_reduction hr hX hg huV huI, hsplit, reduction_add hμI hrI, reduction_smul hμn.le huI, hμ1, map_one,
    one_mul, add_sub_cancel_left]
  exact hrd

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def frameReductionAdjoin : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (ResidueMvPolynomial m Q) :=
  Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameSeries (ex := ex) hfam B a))

omit [CompleteSpace Q] in
lemma apply_mem_span_lt_of_sub_mem_span {κ : Type u} [Field κ] {N : ℕ} {A : Type u} [CommRing A] [Algebra κ A] (a : Fin N → A)
    (φ : A ≃ₐ[κ] A) (hφ : ∀ s, φ (a s) - a s ∈ Submodule.span κ (a '' {j | j < s})) (s : Fin N)
    (y : A) (hy : y ∈ Submodule.span κ (a '' {j | j < s})) : φ y ∈ Submodule.span κ (a '' {j | j < s}) := by
  have : Submodule.span κ (a '' {j | j < s}) ≤
      (Submodule.span κ (a '' {j | j < s})).comap φ.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    show φ (a j) ∈ Submodule.span κ (a '' {j | j < s})
    have h1 : φ (a j) = (φ (a j) - a j) + a j := by abel
    rw [h1]
    refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨j, hj, rfl⟩)
    refine Submodule.span_mono (Set.image_mono fun j' (hj' : j' ∈ Set.Iio j) => ?_) (hφ j)
    exact lt_trans (show j' < j from hj') (show j < s from hj)
  exact this hy

include hr in
theorem moduleFinite_residueMvPolynomial (hFiniteUnipotent : FiniteOfUnipotentAction.{u}) {κ₀ : Type u} [Field κ₀] [Infinite κ₀] (ι : κ₀ →+* Desingularization.NonarchimedeanAnalysis.NormResidueField Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Q, ‖x‖ = r)
    (hXs : ∀ l, (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range fun a => ex (hfam a)))
    (hxr : ∀ a, frameSeries (ex := ex) hfam B a ∈ integralRestrictedSeries (Fin m) Q)
    (ht : ∃ t : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField Q, IsGenericOver ι t)
    (hgen : ∀ w : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField Q, IsGenericOver ι w → ∃ (g : Q ≃+* Q) (z : Fin m → Q), IsNormPreservingGradedTrivial ex g ∧
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, residueOrZero (z l) = w l) ∧ (∀ h, g (constantCoeff (ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l))
    (halg : ∀ x : ResidueMvPolynomial m Q, IsAlgebraic (frameReductionAdjoin (ex := ex) hfam B) x) :
    Module.Finite (frameReductionAdjoin (ex := ex) hfam B) (ResidueMvPolynomial m Q) := by
  have hX : ∀ l, IsFiniteCombination ex (X l : MvPowerSeries (Fin m) Q) := fun l => (isFiniteCombination_and_isRestricted_of_mem_span hr (hXs l)).1
  obtain ⟨Fb⟩ := nonempty_normalizedFlagBasis hr hfam hsph honto
  set A₀ := frameReductionAdjoin (ex := ex) hfam B
  let P : (ResidueMvPolynomial m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResidueMvPolynomial m Q) → Prop := fun φ =>
    (∀ s, φ (Fb.reducedMember s) - Fb.reducedMember s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reducedMember '' {j | j < s})) ∧ ∀ y ∈ A₀, φ y ∈ A₀
  have Pmul : ∀ φ ψ, P φ → P ψ → P (φ * ψ) := by
    intro φ ψ hφ hψ
    refine ⟨fun s => ?_, fun y hy => hφ.2 _ (hψ.2 y hy)⟩
    rw [AlgEquiv.mul_apply]
    have : φ (ψ (Fb.reducedMember s)) - Fb.reducedMember s = φ (ψ (Fb.reducedMember s) - Fb.reducedMember s) + (φ (Fb.reducedMember s) - Fb.reducedMember s) := by
      rw [map_sub]; abel
    rw [this]
    exact Submodule.add_mem _ (apply_mem_span_lt_of_sub_mem_span Fb.reducedMember φ hφ.1 s _ (hψ.1 s)) (hφ.1 s)
  have Pone : P 1 := ⟨fun s => by simp, fun y hy => by simpa using hy⟩
  let Γ : Subgroup (ResidueMvPolynomial m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResidueMvPolynomial m Q) :=
    { carrier := {φ | P φ ∧ P φ⁻¹}
      mul_mem' := fun {φ ψ} hφ hψ => ⟨Pmul φ ψ hφ.1 hψ.1, by rw [mul_inv_rev]; exact Pmul _ _ hψ.2 hφ.2⟩
      one_mem' := ⟨Pone, by rw [inv_one]; exact Pone⟩
      inv_mem' := fun {φ} hφ => ⟨hφ.2, by rw [inv_inv]; exact hφ.1⟩ }
  refine hFiniteUnipotent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (ResidueMvPolynomial m Q) Γ M Fb.reducedMember A₀ (Fb.adjoin_reducedMember_eq_top hr hXs) (fun φ hφ s => hφ.1.1 s)
    (fun x hx => ?_) (fun φ hφ => hφ.1.2) halg
  obtain ⟨t, ht⟩ := ht
  have hc := eq_C_eval_zero_of_isGenericOver ι ht x (fun w hw => ?_)
  · rw [hc]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨g, z, hg, hz1, hzw, hgz, ⟨U, hU, hgB⟩, ⟨U', hU', hgB'⟩⟩ := hgen w hw
  have hmem : inducedReductionAlgEquiv hr hX hg ∈ Γ := by
    refine ⟨⟨fun s => Fb.inducedReductionMap_sub_reducedMember_mem_span hr hX hg s, inducedReductionAlgEquiv_mem_adjoin_frameSeries hr hX hfam B hg hxr U hU hgB⟩, ?_⟩
    refine ⟨fun s => ?_, fun y hy => ?_⟩
    · exact Fb.inducedReductionMap_sub_reducedMember_mem_span hr hX hg.symm s
    · exact inducedReductionAlgEquiv_mem_adjoin_frameSeries hr hX hfam B hg.symm hxr U' hU' hgB' y hy
  have hfix : inducedReductionMap hr hX g x = x := hx _ hmem
  have := eval_residue_eq_eval_zero_of_inducedReductionMap_eq hr hX hg x hfix hz1 hgz
  have hzw' : (fun l => residueOrZero (z l)) = w := funext hzw
  rw [hzw'] at this; exact this

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
