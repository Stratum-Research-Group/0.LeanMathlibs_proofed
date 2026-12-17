import Desingularization.SemistableReduction.OrthonormalFrames.NormalizedFlagBasis
import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsCombinationOfImages ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} {hfam : Fin M → L} (Fb : NormalizedFlagBasis ex hfam)

include hr in
theorem NormalizedFlagBasis.inducedReductionMap_sub_mem_span_lt {g : Q ≃+* Q} (hg : PreservesSupNormOfCombinations ex g) (s : Fin M) :
    inducedReductionMap hr hX g (Fb.reductionNormalized s) - Fb.reductionNormalized s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reductionNormalized '' {j | j < s}) := by
  by_cases hF : Fb.F s = 0
  · have h0 : Fb.reductionNormalized s = 0 := by rw [NormalizedFlagBasis.reductionNormalized, NormalizedFlagBasis.normalizedMember, hF, smul_zero, reduction_zero]
    rw [h0, show inducedReductionMap hr hX g 0 = 0 from (inducedRingHom hr hX hg).map_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨huV, huI⟩ := Fb.isCombinationOfImages_normalizedMember hr s
  have hun := Fb.supNorm_normalizedMember hr hF
  set lam := Fb.lam s
  have hlam : lam ≠ 0 := by
    intro h; have := Fb.lam_norm s; rw [← show lam = Fb.lam s from rfl, h, norm_zero] at this
    exact (inv_pos.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd s) hF)).ne' this.symm
  set S : Set (Fin M) := {j | j < s}
  set w := Fb.F s - ex (hfam s)
  have hw : w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := Fb.flag s
  have hwspan : w ∈ Submodule.span Q (Set.range fun a => ex (hfam a)) :=
    Submodule.span_mono (Set.image_subset_range _ _) hw
  have hwV := (isCombinationOfImages_and_isRestricted_of_mem_span hr hwspan).1
  have hFs : Fb.F s = ex (hfam s) + w := by simp [w]
  have hgw : actOnCombination ex g w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := by
    obtain ⟨c, hc, hwc⟩ := exists_coeffs_eq_sum_of_mem_span_image _ S hw
    rw [actOnCombination_eq_sum hr hg hwc]
    exact sum_smul_mem_span_image (fun a => ex (hfam a)) S (fun j => g (c j))
      (fun j hj => by rw [hc j hj, map_zero])
  have hgu : actOnCombination ex g (Fb.normalizedMember s) = g lam • (ex (hfam s) + actOnCombination ex g w) := by
    rw [NormalizedFlagBasis.normalizedMember, actOnCombination_smul hr hg _ (Fb.isCombinationOfImages_vectors hr s).1, hFs, actOnCombination_add hr hg (isCombinationOfImages_image hr _) hwV, actOnCombination_of_image hr hg]
  set μ := g lam * lam⁻¹
  have hμu : μ • Fb.normalizedMember s = g lam • (ex (hfam s) + w) := by
    rw [NormalizedFlagBasis.normalizedMember, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one, hFs]
  set r := actOnCombination ex g (Fb.normalizedMember s) - μ • Fb.normalizedMember s
  have hr_eq : r = g lam • (actOnCombination ex g w - w) := by
    simp only [r, hgu, hμu, smul_add, smul_sub]; abel
  have hrspan : r ∈ Submodule.span Q (Fb.F '' S) := by
    rw [Fb.fl_eq, hr_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgw hw)
  have hμn : ‖μ‖ = 1 := by
    rw [norm_mul, norm_inv, norm_map_of_preservesSupNormOfCombinations hg, mul_inv_cancel₀ (norm_ne_zero_iff.2 hlam)]
  have hgI := actOnCombination_mem_integralRestrictedSubring hr hg huV huI
  have hμI : μ • Fb.normalizedMember s ∈ integralRestrictedSubring (Fin m) Q := smul_mem_integralRestrictedSubring hμn.le huI
  have hrI : r ∈ integralRestrictedSubring (Fin m) Q := (integralRestrictedSubring _ Q).sub_mem hgI hμI
  have hrd := Fb.reduction_mem_span_reductionNormalized hr S hrspan (supNorm_le_one_of_mem_integralRestrictedSubring hrI)
  have hμ1 : residueOrZero μ = 1 := by
    rw [← residueOrZero_one (E := Q)]
    refine residueOrZero_eq_of_norm_sub_lt_one hμn.le (by simp) ?_
    have : μ - 1 = (g lam - lam) * lam⁻¹ := by
      simp only [μ]; field_simp
    rw [this, norm_mul, norm_inv]
    rw [mul_inv_lt_iff₀ (norm_pos_iff.2 hlam), one_mul]
    exact hg.1 lam hlam
  have hsplit : actOnCombination ex g (Fb.normalizedMember s) = μ • Fb.normalizedMember s + r := by simp [r]
  rw [NormalizedFlagBasis.reductionNormalized, inducedReductionMap_reduction hr hX hg huV huI, hsplit, reduction_add hμI hrI, reduction_smul hμn.le huI, hμ1, map_one,
    one_mul, add_sub_cancel_left]
  exact hrd

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def adjoinFrameReductions : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (ResiduePolynomialRing m Q) :=
  Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameElement (ex := ex) hfam B a))

omit [CompleteSpace Q] in
lemma map_mem_span_lt_of_sub_mem_span_lt {κ : Type u} [Field κ] {N : ℕ} {A : Type u} [CommRing A] [Algebra κ A] (a : Fin N → A)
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
    exact Submodule.span_mono (Set.image_mono (by intro j' hj'; exact lt_trans (show j' < j from hj') (show j < s from hj))) (hφ j)
  exact this hy

include hr in
theorem finite_residuePolynomialRing_of_isAlgebraic (hFiniteUnipotent : FiniteOfUnipotentAction.{u}) {κ₀ : Type u} [Field κ₀] [Infinite κ₀] (ι : κ₀ →+* Desingularization.NonarchimedeanAnalysis.NormResidueField Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Q, ‖x‖ = r)
    (hXs : ∀ l, (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range fun a => ex (hfam a)))
    (hxr : ∀ a, frameElement (ex := ex) hfam B a ∈ integralRestrictedSubring (Fin m) Q)
    (ht : ∃ t : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField Q, IsGenericPoint ι t)
    (hgen : ∀ w : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField Q, IsGenericPoint ι w → ∃ (g : Q ≃+* Q) (z : Fin m → Q), PreservesSupNormOfCombinations ex g ∧
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, residueOrZero (z l) = w l) ∧ (∀ h, g (constantCoeff (ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l))
    (halg : ∀ x : ResiduePolynomialRing m Q, IsAlgebraic (adjoinFrameReductions (ex := ex) hfam B) x) :
    Module.Finite (adjoinFrameReductions (ex := ex) hfam B) (ResiduePolynomialRing m Q) := by
  have hX : ∀ l, IsCombinationOfImages ex (X l : MvPowerSeries (Fin m) Q) := fun l => (isCombinationOfImages_and_isRestricted_of_mem_span hr (hXs l)).1
  obtain ⟨Fb⟩ := normalizedFlagBasis_nonempty hr hfam hsph honto
  set A₀ := adjoinFrameReductions (ex := ex) hfam B
  let P : (ResiduePolynomialRing m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResiduePolynomialRing m Q) → Prop := fun φ =>
    (∀ s, φ (Fb.reductionNormalized s) - Fb.reductionNormalized s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reductionNormalized '' {j | j < s})) ∧ ∀ y ∈ A₀, φ y ∈ A₀
  have Pmul : ∀ φ ψ, P φ → P ψ → P (φ * ψ) := by
    intro φ ψ hφ hψ
    refine ⟨fun s => ?_, fun y hy => hφ.2 _ (hψ.2 y hy)⟩
    rw [AlgEquiv.mul_apply]
    have : φ (ψ (Fb.reductionNormalized s)) - Fb.reductionNormalized s = φ (ψ (Fb.reductionNormalized s) - Fb.reductionNormalized s) + (φ (Fb.reductionNormalized s) - Fb.reductionNormalized s) := by
      rw [map_sub]; abel
    rw [this]
    exact Submodule.add_mem _ (map_mem_span_lt_of_sub_mem_span_lt Fb.reductionNormalized φ hφ.1 s _ (hψ.1 s)) (hφ.1 s)
  have Pone : P 1 := ⟨fun s => by simp, fun y hy => by simpa using hy⟩
  let Γ : Subgroup (ResiduePolynomialRing m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResiduePolynomialRing m Q) :=
    { carrier := {φ | P φ ∧ P φ⁻¹}
      mul_mem' := fun {φ ψ} hφ hψ => ⟨Pmul φ ψ hφ.1 hψ.1, by rw [mul_inv_rev]; exact Pmul _ _ hψ.2 hφ.2⟩
      one_mem' := ⟨Pone, by rw [inv_one]; exact Pone⟩
      inv_mem' := fun {φ} hφ => ⟨hφ.2, by rw [inv_inv]; exact hφ.1⟩ }
  refine hFiniteUnipotent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (ResiduePolynomialRing m Q) Γ M Fb.reductionNormalized A₀ (Fb.adjoin_reductionNormalized_eq_top hr hXs) (fun φ hφ s => hφ.1.1 s)
    (fun x hx => ?_) (fun φ hφ => hφ.1.2) halg
  obtain ⟨t, ht⟩ := ht
  have hc := eq_C_of_eval_isGenericPoint_eq ι ht x (fun w hw => ?_)
  · rw [hc]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨g, z, hg, hz1, hzw, hgz, ⟨U, hU, hgB⟩, ⟨U', hU', hgB'⟩⟩ := hgen w hw
  have hmem : inducedAlgEquiv hr hX hg ∈ Γ := by
    refine ⟨⟨fun s => Fb.inducedReductionMap_sub_mem_span_lt hr hX hg s, inducedAlgEquiv_mem_adjoin_frame hr hX hfam B hg hxr U hU hgB⟩, ?_⟩
    refine ⟨fun s => ?_, fun y hy => ?_⟩
    · exact Fb.inducedReductionMap_sub_mem_span_lt hr hX hg.symm s
    · exact inducedAlgEquiv_mem_adjoin_frame hr hX hfam B hg.symm hxr U' hU' hgB' y hy
  have hfix : inducedReductionMap hr hX g x = x := hx _ hmem
  have := eval_residue_eq_eval_zero_of_inducedReductionMap_eq_self hr hX hg x hfix hz1 hgz
  have hzw' : (fun l => residueOrZero (z l)) = w := funext hzw
  rw [hzw'] at this; exact this

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
