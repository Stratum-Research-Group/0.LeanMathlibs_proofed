import Foliation.EquivariantResolution.QuotientDerivationStatements
import Foliation.EquivariantResolution.DerivationPreservedIdeals
import ResolutionCharZero.Derivations.QuotientDerivation

universe u v w

namespace Foliation.EquivariantResolution

open Hironaka AlgebraicGeometry

theorem preservingDerivationsSubmodule : PreservingDerivationsSubmodule.{u, v} := by
  intro k _ S _ _ J
  refine ⟨fun a _ => by simp, fun θ₁ θ₂ h₁ h₂ => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun r θ h a ha => ?_⟩
  · rw [Derivation.add_apply]; exact J.add_mem (h₁ a ha) (h₂ a ha)
  · rw [Derivation.sub_apply]; exact J.sub_mem (h₁ a ha) (h₂ a ha)
  · rw [Derivation.smul_apply, smul_eq_mul]; exact J.mul_mem_left r (h a ha)

theorem derivIdealIterSpanPowMulLe : DerivIdealIterSpanPowMulLe.{u, v} := by
  intro k _ S _ _ e W μ j hj
  induction j with
  | zero => simp [derivIdealIter_zero]
  | succ j ih =>
      rw [derivIdealIter_succ]
      refine le_trans (derivIdeal_mono k (ih (by omega))) ?_
      obtain ⟨a, ha⟩ : ∃ a, μ - j = a + 1 := ⟨μ - j - 1, by omega⟩
      have hμ : μ - (j + 1) = a := by omega
      rw [ha, hμ]
      refine le_trans (derivIdeal_mul_le k _ _) (sup_le ?_ ?_)
      · rw [derivIdealIter_succ]
        exact Ideal.mul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl
      · refine le_trans (Ideal.mul_mono_right (derivIdeal_pow_succ_le k (Ideal.span {e}) a)) ?_
        calc derivIdealIter k j W * (Ideal.span {e} ^ a * derivIdeal k (Ideal.span {e}))
            ≤ derivIdealIter k j W * Ideal.span {e} ^ a := Ideal.mul_mono_right Ideal.mul_le_left
          _ = Ideal.span {e} ^ a * derivIdealIter k j W := mul_comm _ _
          _ ≤ Ideal.span {e} ^ a * derivIdealIter k (j + 1) W :=
              Ideal.mul_mono_right (derivIdealIter_le_succ k j W)

theorem existsUniqueQuotientDerivation : ExistsUniqueQuotientDerivation.{u, v} := by
  intro k _ S _ _ θ J hJ
  have hD : ∀ s ∈ RingHom.ker (Ideal.Quotient.mkₐ k J).toRingHom,
      θ s ∈ RingHom.ker (Ideal.Quotient.mkₐ k J).toRingHom := by
    intro s hs
    rw [RingHom.mem_ker] at hs ⊢
    have hs' : s ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ s hs')
  refine ⟨inducedDerivation (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J) θ hD,
    fun s => inducedDerivation_apply (Ideal.Quotient.mkₐ k J) _ θ hD s, fun E hE => ?_⟩
  ext t
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [hE x]
  exact (inducedDerivation_apply (Ideal.Quotient.mkₐ k J) _ θ hD x).symm

theorem mvPolynomialDerivationLiftOfQuotient : MvPolynomialDerivationLiftOfQuotient.{u, v} := by
  intro k _ σ I θ
  classical
  choose g hg using fun i => Ideal.Quotient.mk_surjective (I := I)
    (θ (Ideal.Quotient.mk I (MvPolynomial.X i)))
  let θ' : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) := MvPolynomial.mkDerivation k g
  have h : (Algebra.linearMap (MvPolynomial σ k) (MvPolynomial σ k ⧸ I)).compDer θ' =
      θ.compAlgebraMap (MvPolynomial σ k) := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [θ', MvPolynomial.mkDerivation_X, hg]
  have key : ∀ f, θ (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (θ' f) := by
    intro f
    have := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k ⧸ I) => D f) h
    simpa using this.symm
  refine ⟨θ', fun f hf => ?_, key⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

theorem tunedSheafIdealEqTunedIdeal : TunedSheafIdealEqTunedIdeal.{u} := by
  intro k _ _ X p _ I m s U
  letI := sectionsAlgebra k p U.1
  have hprod : ∀ l : List X.IdealSheafData,
      l.prod.ideal U = (l.map (fun A => A.ideal U)).prod := by
    intro l
    induction l with
    | nil =>
        rw [List.prod_nil, List.map_nil, List.prod_nil, Ideal.one_eq_top]
        exact congrFun (Scheme.IdealSheafData.ideal_top (X := X)) U
    | cons a l ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
        rfl
  rw [tunedSheaf_eq, Scheme.IdealSheafData.ideal_iSup, iSup_apply, tunedIdeal_def, iSup_subtype']
  refine iSup_congr fun c => ?_
  rw [hprod, List.map_map, tuneMonomial_def, ← list_prod_map_range]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← derivIdealSheafIter_ideal k p j I U]
  exact congrFun (Scheme.IdealSheafData.ideal_pow _ _) U

end Foliation.EquivariantResolution
