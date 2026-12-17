import Desingularization.WeightedSupNorm.GaussField
import Desingularization.SemistableReduction.WeightedGaussCompletion.TranscendentalExtension
import Desingularization.WeightedSupNorm.UltrafilterVanishingIdeal

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct MvPolynomial

theorem embeddings_algebraMap_eq {κ M A : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
    [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M) (c : κ) :
    Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (algebraMap κ M c) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField (A := A) hR (algebraMap κ A c) := by
  show Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (algebraMap κ M c ⊗ₜ[κ] (1 : A)) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR ((1 : M) ⊗ₜ[κ] algebraMap κ A c)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem eval_algebraMap_eq_sum_basis_mul {κ L : Type u} [Field κ] [Field L] [Algebra κ L] {Z : Type} {ι : Type u}
    (eL : Module.Basis ι κ L) (G : Z → κ) (H : MvPolynomial Z L) :
    eval (fun z => algebraMap κ L (G z)) H =
      ∑ b ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL H, eL b * algebraMap κ L (eval G (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL H b)) := by
  have e := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.eval₂_eq_sum_coordPolynomial eL L (RingHom.id L) (fun z => algebraMap κ L (G z)) H
  have hr : (eval₂Hom ((RingHom.id L).comp (algebraMap κ L)) (fun z => algebraMap κ L (G z)) :
      MvPolynomial Z κ →+* L) = (algebraMap κ L).comp (eval G) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro z; simp
  show eval₂ (RingHom.id L) _ H = _
  rw [e]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrArg (fun φ => φ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL H b)) hr
  simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
  rw [this, RingHom.id_apply]

set_option maxHeartbeats 1600000 in
theorem exists_genericPoint_of_ultrafilter {κ L M : Type u} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L]
    [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] [Algebra κ M] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M)
    [IsDomain (M ⊗[κ] L)] (s : M)
    (hs : ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ (algebraMap κ M) s ≠ 0)
    {Z : Type} [Finite Z] {Γ' : Type u} (U : Ultrafilter Γ') (Gm : Γ' → Z → κ) (z0 : Z)
    (hz : ∀ F : Finset κ, ∀ᶠ g in (U : Filter Γ'), Gm g z0 ∉ F)
    (dd : MvPolynomial Z L)
    (hdd : ∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ L (Gm g z)) dd ≠ 0) :
    ∃ G' : Z → M, G' z0 = s ∧ eval₂ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (G' z)) dd ≠ 0 ∧
      ∀ H : MvPolynomial Z L,
        (∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ L (Gm g z)) H = 0) →
          eval₂ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (G' z)) H = 0 := by
  classical
  set eL := Module.Basis.ofVectorSpace κ L
  set 𝔭 := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.ultrafilterVanishingIdeal U Gm
  let R := MvPolynomial Z κ ⧸ 𝔭
  have hb0 : ∃ b ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL dd, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b ∉ 𝔭 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ g in (U : Filter Γ'), ∀ b ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL dd, eval (Gm g) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b) = 0 :=
      (Filter.eventually_all_finset _).mpr fun b hb => (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.mem_ultrafilterVanishingIdeal U Gm).mp (hcon b hb)
    obtain ⟨g, hg1, hg2⟩ := (hall.and hdd).exists
    apply hg2
    rw [eval_algebraMap_eq_sum_basis_mul eL (Gm g) dd]
    exact Finset.sum_eq_zero fun b hb => by rw [hg1 b hb, map_zero, mul_zero]
  obtain ⟨b0, hb0S, hb0⟩ := hb0
  set c : R := Ideal.Quotient.mk 𝔭 (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b0)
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
    exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.aeval_mk_X_ne_zero U Gm z0 hz f hf (hinj (h0.trans (map_zero _).symm))
  obtain ⟨ρ, hρc, hρs⟩ := exists_ringHom_extends_eq_of_transcendental (algebraMap κ M) σ0 hσ s hs
  set θR : R →+* M := ρ.comp (algebraMap R Rc)
  have hθψ : ∀ c', (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR).comp θR (Ideal.Quotient.mk 𝔭 (C c')) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (algebraMap κ L c') := by
    intro c'
    simp only [RingHom.comp_apply, θR]
    rw [show algebraMap R Rc (Ideal.Quotient.mk 𝔭 (C c')) = algebraMap κ Rc c' from rfl, hρc, embeddings_algebraMap_eq]
  refine ⟨fun z => θR (Ideal.Quotient.mk 𝔭 (X z)), hρs, ?_, fun H hH => ?_⟩
  · have hring : (eval₂Hom ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp (algebraMap κ L))
        (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (θR (Ideal.Quotient.mk 𝔭 (X z)))) : MvPolynomial Z κ →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR) =
          ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR).comp θR).comp (Ideal.Quotient.mk 𝔭) := by
      apply MvPolynomial.ringHom_ext
      · intro c'
        simp only [coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
        exact (hθψ c').symm
      · intro z; simp
    rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.eval₂_eq_sum_coordPolynomial eL (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) _ dd]
    have hsum : ∑ b ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL dd, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (eL b) * eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp (algebraMap κ L))
        (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (θR (Ideal.Quotient.mk 𝔭 (X z)))) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b) =
          ∑ b : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL dd, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (θR (Ideal.Quotient.mk 𝔭 (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b))) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (eL b) := by
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := congrArg (fun φ => φ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b)) hring
      simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
      rw [this, mul_comm]
    rw [hsum]
    intro h0
    have hor := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_le_norm_sum_of_linearIndependent hR (fun b : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eL dd => eL b) (eL.linearIndependent.comp _ Subtype.val_injective)
      (fun b => θR (Ideal.Quotient.mk 𝔭 (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eL dd b))) ⟨b0, hb0S⟩
    rw [h0, norm_zero] at hor
    have hu : IsUnit (θR c) := (IsLocalization.Away.algebraMap_isUnit c).map ρ
    exact hu.ne_zero (norm_le_zero_iff.mp hor)
  · exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.eval₂_eq_zero_of_eventually_eval_eq_zero eL U Gm ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR).comp θR) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) hθψ H hH

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
