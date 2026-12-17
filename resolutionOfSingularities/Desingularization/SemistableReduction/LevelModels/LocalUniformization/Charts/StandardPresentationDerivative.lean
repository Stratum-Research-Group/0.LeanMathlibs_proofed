import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentation
open IntermediateField Polynomial
open scoped NNReal Pointwise

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem derivative_eval_mul_mem_adjoin {P : Subalgebra (groundValuationRing k w) Ω} [IsIntegrallyClosed P] {θ : Ω}
    {Gp : P[X]} (hGpm : Gp.Monic) (hGpirr : Irreducible Gp)
    (hG0 : (Gp.map (algebraMap P Ω)).eval θ = 0)
    (hG1 : (derivative (Gp.map (algebraMap P Ω))).eval θ ≠ 0) {z : Ω}
    (hzK : z ∈ IntermediateField.adjoin k (insert θ (P : Set Ω)))
    (hz : IsIntegral P z) :
    (derivative (Gp.map (algebraMap P Ω))).eval θ * z ∈ Algebra.adjoin P {θ} := by
  classical
  set F0 := IntermediateField.adjoin k (P : Set Ω) with hF0def
  have hPF : ∀ a ∈ P, a ∈ F0 := fun a ha => IntermediateField.subset_adjoin k _ ha
  let iPF : P →+* F0 :=
    { toFun := fun a => ⟨a.1, hPF a.1 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra P F0 := iPF.toAlgebra
  have hinj : Function.Injective (algebraMap P F0) := fun a b h =>
    Subtype.ext (congrArg (fun x : F0 => (x : Ω)) h)
  have : FaithfulSMul P F0 := (faithfulSMul_iff_algebraMap_injective P F0).mpr hinj
  have : IsFractionRing P F0 := IsFractionRing.of_field _ _ (fun z => by
    have hz2 : (z : Ω) ∈ IntermediateField.adjoin k (P : Set Ω) := z.2
    rw [ValuationLeOneSubalgebra.mem_adjoin_iff_exists_div] at hz2
    obtain ⟨g, hg, h, hh, e⟩ := hz2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, Subtype.ext (by rw [e]; rfl)⟩)
  set L := IntermediateField.adjoin F0 {θ} with hLdef
  let _ : Algebra P L := ((algebraMap F0 L).comp (algebraMap P F0)).toAlgebra
  have : IsScalarTower P F0 L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set Gk : F0[X] := Gp.map (algebraMap P F0) with hGkdef
  have hcomp : (algebraMap F0 Ω).comp (algebraMap P F0) = algebraMap P Ω :=
    RingHom.ext fun _ => rfl
  have hevk : ∀ Q : P[X], aeval θ (Q.map (algebraMap P F0)) = (Q.map (algebraMap P Ω)).eval θ :=
    fun Q => by rw [aeval_def, eval₂_map, hcomp, eval_map]
  have hGk0 : aeval θ Gk = 0 := by rw [hGkdef, hevk]; exact hG0
  have hGk1 : aeval θ (derivative Gk) ≠ 0 := by
    rw [hGkdef, derivative_map, hevk, ← derivative_map]; exact hG1
  have hsep : IsSeparable F0 θ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero hGk0 hGk1
  have hθF : IsIntegral F0 θ := hsep.isIntegral
  have : FiniteDimensional F0 L := IntermediateField.adjoin.finiteDimensional hθF
  have : Algebra.IsSeparable F0 L :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F0 Ω).mpr hsep
  set θ' : L := IntermediateField.AdjoinSimple.gen F0 θ
  have hx : Algebra.adjoin F0 {θ'} = ⊤ := by
    have h := (IntermediateField.adjoin.powerBasis hθF).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at h
  have hevL : ∀ q : F0[X], ((aeval θ' q : L) : Ω) = aeval θ q := fun q =>
    (aeval_algHom_apply L.val θ' q).symm
  have hGk0' : aeval θ' Gk = 0 := Subtype.ext (by rw [hevL, hGk0]; rfl)
  have hAx : IsIntegral P θ' := ⟨Gp, hGpm, by
    rw [← aeval_def, ← aeval_map_algebraMap F0]; exact hGk0'⟩
  have hmin : Gk = minpoly F0 θ' :=
    minpoly.eq_of_irreducible_of_monic
      ((Monic.irreducible_iff_irreducible_map_fraction_map hGpm).mp hGpirr) hGk0' (hGpm.map _)
  have hdual := traceForm_dualSubmodule_adjoin P F0 hx hAx
  have hzL : z ∈ L := by
    have e : insert θ (P : Set Ω) = (P : Set Ω) ∪ {θ} := by
      rw [Set.insert_eq, Set.union_comm]
    rw [e, ← IntermediateField.adjoin_adjoin_left] at hzK
    exact hzK
  set zL : L := ⟨z, hzL⟩
  let φ : L →ₐ[P] Ω := { L.val.toRingHom with commutes' := fun a => rfl }
  have hzint : IsIntegral P zL := (isIntegral_algHom_iff φ Subtype.val_injective).mp hz
  have hmemd : zL ∈ (Algebra.traceForm F0 L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin P {θ'})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hyint : IsIntegral P y :=
      IsIntegral.of_mem_of_fg _ hAx.fg_adjoin_singleton y hy
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (hzint.mul hyint))
  have : SMulCommClass L P L :=
    ⟨fun a b c => by simp only [smul_eq_mul, Algebra.smul_def]; ring⟩
  rw [hdual, Submodule.mem_smul_pointwise_iff_exists] at hmemd
  obtain ⟨b, hb, hbz⟩ := hmemd
  set d := aeval θ' (derivative (minpoly F0 θ'))
  have hd : (d : Ω) = (derivative (Gp.map (algebraMap P Ω))).eval θ := by
    rw [show d = aeval θ' (derivative Gk) by rw [hmin], hevL, hGkdef, derivative_map, hevk,
      ← derivative_map]
  have hd0 : d ≠ 0 := fun h => hG1 (by rw [← hd, h]; rfl)
  have hbd : b = d * zL := by
    rw [← hbz, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hbB : ∀ b' : L, b' ∈ Algebra.adjoin P {θ'} → (b' : Ω) ∈ Algebra.adjoin P {θ} := by
    intro b' hb'
    induction hb' using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact Algebra.subset_adjoin rfl
    | algebraMap a => exact Subalgebra.algebraMap_mem _ a
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have h := hbB b hb
  rw [hbd] at h
  rw [← hd]
  exact h

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
