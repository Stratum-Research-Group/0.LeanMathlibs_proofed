import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueData
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PointExistence
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.KernelIdeal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct MvPolynomial

theorem matrixEmbedding_algebraMap {κ M A : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
    [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : ResidueData κ M) (c : κ) :
    moduleInclusion hR (algebraMap κ M c) = algebraInclusion (A := A) hR (algebraMap κ A c) := by
  show tensorInclusion hR (algebraMap κ M c ⊗ₜ[κ] (1 : A)) = tensorInclusion hR ((1 : M) ⊗ₜ[κ] algebraMap κ A c)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem eval_coords {κ L : Type u} [Field κ] [Field L] [Algebra κ L] {Z : Type} {ι : Type u}
    (eL : Module.Basis ι κ L) (G : Z → κ) (H : MvPolynomial Z L) :
    eval (fun z => algebraMap κ L (G z)) H =
      ∑ b ∈ seriesCoeff eL H, eL b * algebraMap κ L (eval G (polynomialCoeff eL H b)) := by
  have e := eval_expand eL L (RingHom.id L) (fun z => algebraMap κ L (G z)) H
  have hr : (eval₂Hom ((RingHom.id L).comp (algebraMap κ L)) (fun z => algebraMap κ L (G z)) :
      MvPolynomial Z κ →+* L) = (algebraMap κ L).comp (eval G) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro z; simp
  show eval₂ (RingHom.id L) _ H = _
  rw [e]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrArg (fun φ => φ (polynomialCoeff eL H b)) hr
  simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
  rw [this, RingHom.id_apply]

set_option maxHeartbeats 1600000 in
theorem exists_genericPoint {κ L M : Type u} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L]
    [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] [Algebra κ M] (hR : ResidueData κ M)
    [IsDomain (M ⊗[κ] L)] (s : M)
    (hs : ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ (algebraMap κ M) s ≠ 0)
    {Z : Type} [Finite Z] {Γ' : Type u} (U : Ultrafilter Γ') (Gm : Γ' → Z → κ) (z0 : Z)
    (hz : ∀ F : Finset κ, ∀ᶠ g in (U : Filter Γ'), Gm g z0 ∉ F)
    (dd : MvPolynomial Z L)
    (hdd : ∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ L (Gm g z)) dd ≠ 0) :
    ∃ G' : Z → M, G' z0 = s ∧ eval₂ (algebraInclusion hR) (fun z => moduleInclusion hR (G' z)) dd ≠ 0 ∧
      ∀ H : MvPolynomial Z L,
        (∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ L (Gm g z)) H = 0) →
          eval₂ (algebraInclusion hR) (fun z => moduleInclusion hR (G' z)) H = 0 := by
  classical
  set eL := Module.Basis.ofVectorSpace κ L
  set 𝔭 := kernelIdeal U Gm
  let R := MvPolynomial Z κ ⧸ 𝔭
  have hb0 : ∃ b ∈ seriesCoeff eL dd, polynomialCoeff eL dd b ∉ 𝔭 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ g in (U : Filter Γ'), ∀ b ∈ seriesCoeff eL dd, eval (Gm g) (polynomialCoeff eL dd b) = 0 :=
      (Filter.eventually_all_finset _).mpr fun b hb => (mem_coefficientIdeal U Gm).mp (hcon b hb)
    obtain ⟨g, hg1, hg2⟩ := (hall.and hdd).exists
    apply hg2
    rw [eval_coords eL (Gm g) dd]
    exact Finset.sum_eq_zero fun b hb => by rw [hg1 b hb, map_zero, mul_zero]
  obtain ⟨b0, hb0S, hb0⟩ := hb0
  set c : R := Ideal.Quotient.mk 𝔭 (polynomialCoeff eL dd b0)
  have hc : c ≠ 0 := fun h => hb0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let Rc := Localization.Away c
  have hle : Submonoid.powers c ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hc
  have : IsDomain Rc := IsLocalization.isDomain_localization hle
  have hinj : Function.Injective (algebraMap R Rc) := IsLocalization.injective Rc hle
  set σ0 := algebraMap R Rc (Ideal.Quotient.mk 𝔭 (X z0))
  have hσ : ∀ f : Polynomial κ, f ≠ 0 → Polynomial.aeval σ0 f ≠ 0 := by
    intro f hf h0
    have : Polynomial.aeval σ0 f = algebraMap R Rc (Polynomial.aeval (Ideal.Quotient.mk 𝔭 (X z0)) f) := by
      rw [Polynomial.aeval_algebraMap_apply]
    rw [this] at h0
    exact coords_transfer U Gm z0 hz f hf (hinj (h0.trans (map_zero _).symm))
  obtain ⟨ρ, hρc, hρs⟩ := exists_point_of_nonempty (algebraMap κ M) σ0 hσ s hs
  set θR : R →+* M := ρ.comp (algebraMap R Rc)
  have hθψ : ∀ c', (moduleInclusion hR).comp θR (Ideal.Quotient.mk 𝔭 (C c')) = algebraInclusion hR (algebraMap κ L c') := by
    intro c'
    simp only [RingHom.comp_apply, θR]
    rw [show algebraMap R Rc (Ideal.Quotient.mk 𝔭 (C c')) = algebraMap κ Rc c' from rfl, hρc, matrixEmbedding_algebraMap]
  refine ⟨fun z => θR (Ideal.Quotient.mk 𝔭 (X z)), hρs, ?_, fun H hH => ?_⟩
  · have hring : (eval₂Hom ((algebraInclusion hR).comp (algebraMap κ L))
        (fun z => moduleInclusion hR (θR (Ideal.Quotient.mk 𝔭 (X z)))) : MvPolynomial Z κ →+* galoisField L hR) =
          ((moduleInclusion hR).comp θR).comp (Ideal.Quotient.mk 𝔭) := by
      apply MvPolynomial.ringHom_ext
      · intro c'
        simp only [coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
        exact (hθψ c').symm
      · intro z; simp
    rw [eval_expand eL (galoisField L hR) (algebraInclusion hR) _ dd]
    have hsum : ∑ b ∈ seriesCoeff eL dd, algebraInclusion hR (eL b) * eval₂ ((algebraInclusion hR).comp (algebraMap κ L))
        (fun z => moduleInclusion hR (θR (Ideal.Quotient.mk 𝔭 (X z)))) (polynomialCoeff eL dd b) =
          ∑ b : seriesCoeff eL dd, moduleInclusion hR (θR (Ideal.Quotient.mk 𝔭 (polynomialCoeff eL dd b))) * algebraInclusion hR (eL b) := by
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := congrArg (fun φ => φ (polynomialCoeff eL dd b)) hring
      simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
      rw [this, mul_comm]
    rw [hsum]
    intro h0
    have hor := isOrthogonal hR (fun b : seriesCoeff eL dd => eL b) (eL.linearIndependent.comp _ Subtype.val_injective)
      (fun b => θR (Ideal.Quotient.mk 𝔭 (polynomialCoeff eL dd b))) ⟨b0, hb0S⟩
    rw [h0, norm_zero] at hor
    have hu : IsUnit (θR c) := (IsLocalization.Away.algebraMap_isUnit c).map ρ
    exact hu.ne_zero (norm_le_zero_iff.mp hor)
  · exact exists_transfer eL U Gm ((moduleInclusion hR).comp θR) (algebraInclusion hR) hθψ H hH

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
