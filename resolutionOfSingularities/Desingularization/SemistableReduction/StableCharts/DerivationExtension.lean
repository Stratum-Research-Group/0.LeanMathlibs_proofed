import Desingularization.SemistableReduction.StableCharts.EvalAdjoin
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} {N : ℕ}

theorem exists_derivation_extension_of_isGaussTuple {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) F.val x r)
    (D : Derivation k F Ω) (M : ℝ≥0) (hD : ∀ f : F, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) (l : Fin N → Ω)
    (hl : ∀ i, ‖l i‖₊ ≤ M) :
    ∃ D' : Derivation k (adjoinTuple F x) Ω, (∀ (f : F) (g : adjoinTuple F x), (g : Ω) = f → D' g = D f) ∧
      (∀ i (g : adjoinTuple F x), (g : Ω) = x i → D' g = l i * x i) ∧
      ∀ g : adjoinTuple F x, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  classical
  letI : Algebra (MvPolynomial (Fin N) F) (adjoinTuple F x) := (evalAdjoin x).toAlgebra
  have halg : ∀ p : MvPolynomial (Fin N) F, algebraMap (MvPolynomial (Fin N) F) (adjoinTuple F x) p = evalAdjoin x p :=
    fun _ => rfl
  have hev0 : ∀ p : MvPolynomial (Fin N) F, eval₂ (algebraMap F Ω) x p = 0 → p = 0 :=
    fun p hp => eq_zero_of_eval₂_eq_zero_of_isGaussTuple hr hG p hp
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin N) F) (adjoinTuple F x)) := by
    intro p q hpq
    have h1 : ((evalAdjoin x (p - q) : adjoinTuple F x) : Ω) = 0 := by
      rw [RingHom.map_sub, ← halg, ← halg, hpq, sub_self]; rfl
    rw [coe_evalAdjoin] at h1
    exact sub_eq_zero.1 (hev0 _ h1)
  haveI : FaithfulSMul (MvPolynomial (Fin N) F) (adjoinTuple F x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial (Fin N) F) (adjoinTuple F x) := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, h⟩ := MonomialElements.exists_eq_aeval_div_aeval_of_mem_adjoinTuple x z.2
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, halg, halg, coe_evalAdjoin, coe_evalAdjoin]
    simpa [aeval_def] using h
  set ψ := Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l with hψ
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin N) F), IsUnit (ψ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, isUnit_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y (hev0 _ h0)
  let L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin N) F)) (S := adjoinTuple F x) hunit
  have hLp : ∀ p, L (evalAdjoin x p) = ψ p := fun p => IsLocalization.lift_eq hunit p
  have hfst : ∀ z : adjoinTuple F x, (L z).fst = z := by
    have h : (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp L = ((adjoinTuple F x).val : adjoinTuple F x →+* Ω) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin N) F))
      ext p
      · simp [halg, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, coe_evalAdjoin]
      · simp [halg, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst, coe_evalAdjoin]
    intro z
    exact RingHom.congr_fun h z
  have hsndmul : ∀ a b : adjoinTuple F x, (L (a * b)).snd = (a : Ω) * (L b).snd + (L a).snd * (b : Ω) := by
    intro a b
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hkC : ∀ c : k, algebraMap k (adjoinTuple F x) c = evalAdjoin x (C (algebraMap k F c)) := by
    intro c
    apply Subtype.ext
    rw [coe_evalAdjoin, eval₂_C]
    rfl
  have hk0 : ∀ c : k, (L (algebraMap k (adjoinTuple F x) c)).snd = 0 := by
    intro c
    rw [hkC, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_C]
    simp [Desingularization.HenselianFunctions.DualNumberJacobian.toDualNumber]
  let lin : adjoinTuple F x →ₗ[k] Ω :=
    { toFun := fun z => (L z).snd
      map_add' := fun a b => by simp only [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c z => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hsndmul, hk0, zero_mul, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (adjoinTuple F x) Ω := Derivation.mk' lin fun a b => by
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [hsndmul, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hD'v : ∀ z, D' z = (L z).snd := fun _ => rfl
  refine ⟨D', fun f g hg => ?_, fun i g hg => ?_, fun g => ?_⟩
  · have : g = evalAdjoin x (C f) := Subtype.ext (by rw [coe_evalAdjoin, eval₂_C]; exact hg)
    rw [hD'v, this, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_C]
    rfl
  · have : g = evalAdjoin x (X i) := Subtype.ext (by rw [coe_evalAdjoin, eval₂_X]; exact hg)
    rw [hD'v, this, hLp, hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval, coe_eval₂Hom, eval₂_X]
    rfl
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin N) F)) g
    replace hpq : IsLocalization.mk' (adjoinTuple F x) p q = g := hpq
    have hspec := IsLocalization.mk'_spec (adjoinTuple F x) p q
    rw [hpq, halg, halg] at hspec
    have hL := congrArg L hspec
    rw [hLp] at hL
    have hsnd := congrArg TrivSqZeroExt.snd hL
    have hfs := congrArg TrivSqZeroExt.fst hL
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hLp] at hsnd
    rw [map_mul, TrivSqZeroExt.fst_mul, hfst, hLp] at hfs
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hsnd
    simp only [hψ, Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval_fst] at hfs hsnd
    set qx := eval₂ (algebraMap F Ω) x (q : MvPolynomial (Fin N) F)
    set px := eval₂ (algebraMap F Ω) x p
    have hq0 : qx ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero q (hev0 _ h0)
    have hbp := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_dualNumberEval_snd_le D x l M ‖px‖₊ hD hl p (nnnorm_coeff_mul_prod_le_of_isGaussTuple hG p)
    have hbq := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_dualNumberEval_snd_le D x l M ‖qx‖₊ hD hl (q : MvPolynomial (Fin N) F) (nnnorm_coeff_mul_prod_le_of_isGaussTuple hG _)
    have key : D' g * qx = (Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l p).snd - (g : Ω) * (Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l q).snd := by
      rw [hD'v]; linear_combination hsnd
    have hqpos : 0 < ‖qx‖₊ := nnnorm_pos.2 hq0
    have hpx : ‖px‖₊ = ‖(g : Ω)‖₊ * ‖qx‖₊ := by rw [← hfs, nnnorm_mul]
    have h1 : ‖D' g‖₊ * ‖qx‖₊ ≤ M * ‖(g : Ω)‖₊ * ‖qx‖₊ := by
      rw [← nnnorm_mul, key]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [hpx, ← mul_assoc] at hbp; exact hbp
      · rw [nnnorm_neg, nnnorm_mul]
        calc ‖(g : Ω)‖₊ * ‖(Desingularization.HenselianFunctions.DualNumberJacobian.dualNumberEval D x l q).snd‖₊ ≤ ‖(g : Ω)‖₊ * (M * ‖qx‖₊) :=
              mul_le_mul_of_nonneg_left hbq bot_le
          _ = M * ‖(g : Ω)‖₊ * ‖qx‖₊ := by ring
    exact le_of_mul_le_mul_right h1 hqpos

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
