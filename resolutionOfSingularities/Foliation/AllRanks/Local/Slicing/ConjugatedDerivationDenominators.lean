import Foliation.AllRanks.Local.Slicing.VectorFieldTransportOfParts
import Foliation.AllRanks.Local.Slicing.HenselizationDerivations

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Conj

variable {k EH : Type u} [Field k] [Field EH] [Algebra k EH] {K : IntermediateField k EH}

noncomputable def conjDerivation (g : EH ≃ₐ[K] EH) (δ : Derivation k EH EH) : Derivation k EH EH :=
  Derivation.mk' ((g.restrictScalars k).toLinearMap ∘ₗ δ.toLinearMap ∘ₗ (g.symm.restrictScalars k).toLinearMap)
    (fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.coe_restrictScalars,
        map_mul]
      show g (δ (g.symm a * g.symm b)) = a * g (δ (g.symm b)) + b * g (δ (g.symm a))
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply])

theorem conjDerivation_apply (g : EH ≃ₐ[K] EH) (δ : Derivation k EH EH) (w : EH) : conjDerivation g δ w = g (δ (g.symm w)) := rfl

end Conj

section Alg

open Polynomial

variable {k EH : Type u} [Field k] [CharZero k] [Field EH] [Algebra k EH]

theorem derivation_mem_of_isAlgebraic_subfield (Δ : Derivation k EH EH) (F : IntermediateField k EH) (M : Subalgebra k EH)
    (hFM : ∀ x ∈ F, x ∈ M) (K0 : IntermediateField k EH) (hK0 : K0 ≤ derivationPreimageSubfield Δ F M hFM) (z : EH)
    (hz : z ∈ F) (ha : IsAlgebraic K0 z) : Δ z ∈ M := by
  have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective
  have hi : IsIntegral K0 z := ha.isIntegral
  set q := minpoly K0 z
  have hsep : q.Separable := (minpoly.irreducible hi).separable
  have hq0 : Polynomial.aeval z q = 0 := minpoly.aeval K0 z
  have hd : Polynomial.aeval z (derivative q) ≠ 0 := hsep.aeval_derivative_ne_zero hq0
  have hcF : ∀ i, ((q.coeff i : K0) : EH) ∈ F := fun i => (hK0 (q.coeff i).2).1
  have hdF : Polynomial.aeval z (derivative q) ∈ F := by
    rw [aeval_eq_sum_range]
    exact F.sum_mem (fun i _ => F.mul_mem (hK0 ((derivative q).coeff i).2).1 (pow_mem hz i))
  have e1 : ∀ p : K0[X], eval z (p.map (algebraMap K0 EH)) = Polynomial.aeval z p := fun p => eval_map_algebraMap p z
  refine derivation_mem_of_root Δ M (q.map (algebraMap K0 EH)) (fun i => ?_) z (hFM z hz) ?_ ?_ ?_
  · rw [Polynomial.coeff_map]; exact (hK0 (q.coeff i).2).2
  · rw [e1]; exact hq0
  · rw [derivative_map, e1]; exact hd
  · rw [derivative_map, e1]; exact hFM _ (F.inv_mem hdF)

theorem exists_common_denominator (R : Subalgebra k EH) {ι : Type*} [Fintype ι] (x : ι → EH)
    (hx : ∀ i, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x i * b = a) : ∃ h ∈ R, h ≠ 0 ∧ ∀ i, h * x i ∈ R := by
  classical
  choose a ha b hb hb0 hab using hx
  refine ⟨∏ i, b i, R.prod_mem (fun i _ => hb i), Finset.prod_ne_zero_iff.mpr (fun i _ => hb0 i), fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (b i), _root_.mul_assoc, mul_comm (b i), hab i]
  exact R.mul_mem (R.prod_mem (fun j _ => hb j)) (ha i)

theorem exists_den_of_mem_adjoin (R : Subalgebra k EH) {x : EH} (hx : x ∈ IntermediateField.adjoin k (R : Set EH)) :
    ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a := by
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [e, h0, div_zero, MulZeroClass.zero_mul]⟩
  · exact ⟨r, hr, s, hs, h0, by rw [e, div_mul_cancel₀ _ h0]⟩

end Alg

section Thu

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

set_option maxHeartbeats 1000000 in

theorem exists_logDerivation_transport_of_sliceScaleMonomial {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (th : Derivation k Q.sliceChart.R Q.sliceChart.R)
    (hth : th (sliceScaleMonomial Q.sliceChart Q.scaleExponent) ∈ Ideal.span {sliceScaleMonomial Q.sliceChart Q.scaleExponent}) :
    ∃ thu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous thu ∧ thu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ z : Q.sliceChart.R, thu (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th z))) := by
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, hβu⟩ := postHolds_components Q hQ
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hH : IsHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars := hRat.1.isHenselizationAtOrigin
  have hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R := hH.1
  set e := optionEquivLeft (ChartVars Q.sliceChart) Q.sliceChart.κ
  set Th' := completionDerivation Q.sliceChart hk hH hcmpH th
  have hTh' : ∀ z, Th' (Q.sliceCompletionMap z) = Q.sliceCompletionMap (th z) := chartCompletionDerivation_cmp hk hH hcmpH th
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hth
  set cP : PowerSeries (ChartCompletion Q.sliceChart) := -(PowerSeries.X * PowerSeries.C (Q.sliceCompletionMap q))
  set T := optionVarDerivation Th' cP
  refine ⟨(Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer T, ⟨1, one_ne_zero, T, fun x => by rw [map_one, _root_.one_mul]; rfl,
    fun N => ⟨N + 1, fun x hx => (isTwistedDerivation_of_derivation T).map_mem_pow _ N x hx⟩⟩, ?_, fun z => ?_⟩
  · show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (T (Q.βb Q.completedSliceElement)) = 0
    have hm : Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) = e.symm (PowerSeries.C (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))) := incl_eq_optionEquivLeft_symm_C Q hincl _
    have hXn : e.symm PowerSeries.X = X none := by rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_none]
    have hTX : T (X none) = -(X none * e.symm (PowerSeries.C (Q.sliceCompletionMap q))) := by
      rw [optionVarDerivation_apply, optionVarDerivationFun_X_none, map_neg, map_mul, hXn]
    have hTm : T (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))) =
        e.symm (PowerSeries.C (Q.sliceCompletionMap q)) * Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) := by
      have hq' : th (sliceScaleMonomial Q.sliceChart Q.scaleExponent) = q * sliceScaleMonomial Q.sliceChart Q.scaleExponent := hq.symm
      rw [hm, optionVarDerivation_apply, optionVarDerivationFun_C, hTh', hq', map_mul, map_mul, map_mul]
    rw [hβu, Derivation.leibniz, hTX, hTm, smul_eq_mul, smul_eq_mul]
    rw [← map_zero (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)]
    congr 1
    ring
  · show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (T (Q.completionInclusion (Q.sliceCompletionMap z))) = _
    rw [incl_eq_optionEquivLeft_symm_C Q hincl, optionVarDerivation_apply, optionVarDerivationFun_C, hTh', ← incl_eq_optionEquivLeft_symm_C Q hincl]

end Thu

end Foliation.AllRanks.Local.Slicing
