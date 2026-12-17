import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.NormOnExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

lemma isRestricted_span {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
    {hj : j ≤ n} {κ : ExtensionKind} (Y : ChartDatum p η t j hj κ) {f : series (n - j) P}
    (hf : f ∈ Submodule.span Y.T.K' (Set.range Y.T.H.ex)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact Y.T.H.restr g
  | zero => exact isRestricted_zero
  | add x y _ _ hx hy => exact isRestricted_add hx hy
  | smul c x _ hx =>
    rw [Subfield.smul_def]
    exact isRestricted_smul _ hx

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem constantEndomorphism_of_isNormalCrossingsEndomorphism {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hIsNormalCrossingsEndo : IsNormalCrossingsEndomorphism.{u} p) (hSplittingCoordinates : splittingCoordinates k p) : constantEndomorphism k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs hjn F Δ hW
  classical
  obtain ⟨z, hzo, hz⟩ := hSplittingCoordinates K P v η n t s j hj hv hfr hsj Y hjs
  obtain ⟨D⟩ := exists_of_dim_zero Y F Δ z hz hfr.sep
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  haveI : CharP P p := charP_of_residueField (k := k) p
  haveI : IsAlgClosed P := Y.T.big.ac
  haveI : IsAlgClosed (residue P) := Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.isAlgClosed_residueField
  haveI : IsDomain (MvPowerSeries (Fin (n - j)) (residue P)) := NoZeroDivisors.to_isDomain _
  by_contra hcon
  push_neg at hcon
  set Z := initialEndomorphismData Y F Δ z hz hzo D with hZ
  have hPL : ∀ y : ballSet Y.T.KK,
      (y : P) ∈ Subring.closure ((Z.F.P.map Z.K'.subtype : Set P) ∪ Z.L) →
      restrictionMap Y y ∈ constant (Fin (n - j)) (residue P) := by
    intro y hy
    have hset : ((Z.F.P.map Z.K'.subtype : Subfield P) : Set P) ∪ (Z.L : Set P) =
        (Y.T.P₀.toSubring : Set P) ∪ Set.range η := by
      congr 1
      · ext x; constructor
        · rintro ⟨x', hx', rfl⟩; exact (Δ.P_eq x').1 hx'
        · intro hx; exact ⟨⟨x, Y.T.le₁ hx⟩, (Δ.P_eq _).2 hx, rfl⟩
    rw [hset] at hy
    obtain ⟨r, c, h, hc, hyc⟩ := representative_mem_closure η Y.T.P₀.toSubring hy
    have hcK : ∀ i, c i ∈ Y.T.K' := fun i => Y.T.le₁ (hc i)
    have hyK : (⟨y.1, y.2.1⟩ : Y.T.KK) = ⟨∑ i, c i * η (h i), Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius.sum_mem Y c hcK h⟩ :=
      Subtype.ext hyc
    rw [mem_iff_norm_le, hyK, map_sum_eq Y c hcK h]
    have hy1 : ‖∑ i, c i * η (h i)‖ ≤ 1 := hyc ▸ y.2.2
    have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • Y.T.Φ (h a)) ≤ 1 :=
      supNorm_le zero_le_one fun I => (coeff_le Y c hc h I).trans hy1
    have hint : IntegralityCondition (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩) := by
      intro I
      rw [← map_sum_eq Y c hcK h]
      exact (coeff_psi_le Y _ I).trans hy1
    intro I hI
    exact lt_of_le_of_ne (hint I) (hcon r c h hsup hint I hI)
  have hNC' := hIsNormalCrossingsEndo P Z hW Y.T.KK (ballSet Y.T.KK) Y.T.closed Y.T.le₂
    (fun x hx => by obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hx; exact Y.T.L_le h)
    (fun y => Iff.rfl) (MvPowerSeries (Fin (n - j)) (residue P)) (constant (Fin (n - j)) (residue P)) (restrictionMap Y)
    isField_constants (fun d hd => isIntegrallyClosed_constants d hd) (norm_lt_of_small Y) (fun y hy => norm_eq_on_extension Y y hy) hPL
  have hxO : ∀ a', F.x a' ∈ ballSet Y.T.KK := fun a' =>
    ⟨by rw [F.x_eq]; exact Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius.sum_mem Y (fun l => F.A a' l) (fun l => F.A_mem a' l) F.h, F.x_le a'⟩
  have hxC : ∀ a', restrictionMap Y ⟨F.x a', hxO a'⟩ ∈ constant (Fin (n - j)) (residue P) := by
    intro a'
    refine hNC' ⟨F.x a', hxO a'⟩ (Fin.cast Δ.em.symm a') ?_
    show F.x a' = ∑ l, (Δ.Fr.M (Fin.cast Δ.em.symm a') l : P) * η (F.h (Fin.cast Δ.em l))
    rw [x_sum F Δ]
    congr 1
  have hl : 0 < n - j := by omega
  obtain ⟨ys, hys1, hys2⟩ := Y.T.indep
  obtain ⟨W, hWc, hW⟩ := span_representatives Y (hys1 ⟨0, hl⟩).1
  have hW1 : ‖(W : P)‖ ≤ 1 := by
    have := (hys1 ⟨0, hl⟩).2 0
    rwa [coeff_zero_eq_constantCoeff_apply, ← hW, constantCoeff_psi] at this
  obtain ⟨Q, hQ1, hQ2⟩ := trunc_spec F (subset_closure hWc) hW1
  let qO : ballSet Y.T.KK := ∑ d ∈ Q.support,
    (⟨((Q.coeff d : Y.T.K') : P), Y.T.le₂ (Q.coeff d).2, hQ1 d⟩ : ballSet Y.T.KK) *
      ∏ i ∈ d.support, (⟨F.x i, hxO i⟩ : ballSet Y.T.KK) ^ d i
  have hqO : (qO : P) = MvPolynomial.eval₂ Y.T.K'.subtype F.x Q := by
    rw [MvPolynomial.eval₂_eq]
    simp [qO]
  have hqC : restrictionMap Y qO ∈ constant (Fin (n - j)) (residue P) := by
    have : qO ∈ (constant (Fin (n - j)) (residue P)).comap (restrictionMap Y) :=
      Subring.sum_mem _ fun d _ => Subring.mul_mem _ (norm_eq_on_extension Y _ (Q.coeff d).2)
        (Subring.prod_mem _ fun i _ => Subring.pow_mem _
          (show (⟨F.x i, hxO i⟩ : ballSet Y.T.KK) ∈ (constant (Fin (n - j)) (residue P)).comap (restrictionMap Y) from hxC i) _)
    exact this
  let wO : ballSet Y.T.KK := ⟨W, W.2, hW1⟩
  have hdiff : ‖((wO - qO : ballSet Y.T.KK) : P)‖ < 1 := by
    show ‖(W : P) - (qO : P)‖ < 1
    rw [hqO]
    exact lt_of_le_of_lt hQ2 (by norm_num)
  have hwC : restrictionMap Y wO ∈ constant (Fin (n - j)) (residue P) := by
    have : wO = (wO - qO) + qO := by abel
    rw [this, map_add, norm_lt_of_small Y _ hdiff, zero_add]
    exact hqC
  rw [mem_iff_norm_le] at hwC
  have hlt : ∀ I, I ≠ 0 → ‖coeff I (ys ⟨0, hl⟩)‖ < 1 := by
    intro I hI
    have := hwC I hI
    rwa [show (⟨wO.1, wO.2.1⟩ : Y.T.KK) = W from rfl, hW] at this
  have hres : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ys ⟨0, hl⟩) := isRestricted_span Y (hys1 ⟨0, hl⟩).1
  have hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (ys ⟨0, hl⟩ - C (constantCoeff (ys ⟨0, hl⟩))) < 1 := by
    refine supNorm_lt_one (isRestricted_sub_C hres _) fun I => ?_
    by_cases hI : I = 0
    · subst hI; simp
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hlt I hI
  have key := hys2 (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩)))
    (Finsupp.single ⟨0, hl⟩ 1)
  have hc1 : (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩)) :
      MvPolynomial (Fin (n - j)) P).coeff (Finsupp.single ⟨0, hl⟩ 1) = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero, if_pos rfl]
  have hae : MvPolynomial.aeval ys (MvPolynomial.X ⟨0, hl⟩ - MvPolynomial.C (constantCoeff (ys ⟨0, hl⟩))) =
      ys ⟨0, hl⟩ - C (constantCoeff (ys ⟨0, hl⟩)) := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hc1, hae, norm_one] at key
  linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
