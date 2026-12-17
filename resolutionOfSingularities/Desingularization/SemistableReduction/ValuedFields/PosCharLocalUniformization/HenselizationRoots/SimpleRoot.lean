import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.PrimitiveElement
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.DirectLimitRoot
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootAlgEquiv
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.UnramifiedLift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

noncomputable def localizedAlgebra {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω)
    (W : Fin s → Ω) : IntermediateField C Ω :=
  IntermediateField.adjoin C (Set.range x ∪ Set.range W)

theorem adjoin_le_baseField {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) : localizedAlgebra C x W ≤ grothendieckGroup C x W θ :=
  adjoin_le_iff.2 fun _ ha => subset_adjoin C _ (Set.mem_union_left _ ha)

theorem isSimpleRoot_of_closure {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {s : ℕ}
    {W : Fin s → Ω} {θ : Ω} (hWn : ∀ j, w (W j) = 1) (hθ : thetaElement w C W θ)
    (K : IntermediateField C Ω) (hW : ∀ j, W j ∈ K) : rootInHenselization w K θ := by
  obtain ⟨-, P, hPc, hlc, hroot, hder⟩ := hθ
  set lc := evalWeight C W P.leadingCoeff with hlc'
  have hlc0 : lc ≠ 0 := fun h => by rw [h, map_zero] at hlc; exact zero_ne_one hlc
  set Pm := P.map (evalWeight C W) with hPm
  have hPmlc : Pm.leadingCoeff = lc := leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc0
  refine ⟨Polynomial.C lc⁻¹ * Pm, monic_C_mul_of_mul_leadingCoeff_eq_one ?_, fun i => ?_, ?_, ?_⟩
  · rw [hPmlc, inv_mul_cancel₀ hlc0]
  · rw [coeff_C_mul, hPm, coeff_map]
    refine ⟨mul_mem (inv_mem (eval_mem_integers W K hW _)) (eval_mem_integers W K hW _), ?_⟩
    rw [map_mul, map_inv₀, hlc, inv_one, one_mul]
    exact valuation_eval_le_one W (fun j => (hWn j).le) _ (hPc i)
  · rw [eval_mul, eval_C, hroot, mul_zero]
  · rw [derivative_C_mul, eval_mul, eval_C, map_mul, map_inv₀, hlc, inv_one, one_mul]
    exact hder

theorem valuation_lt_of_isRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hU : UnramifiedLift p w C) (hp : p.Prime) (hS : LocalUniformizationSetting p w C) {r s : ℕ} {x'' : Fin r → Ω}
    {W : Fin s → Ω} {θ0 θ'' : Ω} (hsh : IsSemistableShape w C x'' W θ0) (hθ : thetaElement w C W θ'') :
    ∀ b ∈ grothendieckGroup C x'' W θ'', b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧
      w b = w (γ : Ω) * ∏ i, w (x'' i) ^ a i := by
  intro b hb hb0
  let H : IntermediateField C Ω := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.henselizationField w (localizedAlgebra C x'' W)
  have hH : (H : Set Ω) = henselization w (localizedAlgebra C x'' W) := rfl
  have hLH : ∀ {a}, a ∈ localizedAlgebra C x'' W → a ∈ H := fun ha => mem_of_mem_baseField w _ H hH ha
  have hWH : ∀ j, W j ∈ H := fun j =>
    hLH (subset_adjoin C _ (Set.mem_union_right _ ⟨j, rfl⟩))
  have hxH : ∀ i, x'' i ∈ H := fun i =>
    hLH (subset_adjoin C _ (Set.mem_union_left _ ⟨i, rfl⟩))
  obtain ⟨G, hGm, hGc, hGt, hGd⟩ := isSimpleRoot_of_closure (norm_generator hsh) hθ H hWH
  obtain ⟨-, -, -, hval, -⟩ := hU hp hS H G θ'' (isRoot_map_algEquiv p w C hp hS _ H hH) hGc hθ.1 hGt hGd
  have hK : grothendieckGroup C x'' W θ'' ≤ (adjoin H ({θ''} : Set Ω)).restrictScalars C := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · exact (mem_restrictScalars C).2 ((adjoin H ({θ''} : Set Ω)).algebraMap_mem ⟨_, hxH i⟩)
    · exact (mem_restrictScalars C).2 ((adjoin H ({θ''} : Set Ω)).algebraMap_mem ⟨_, hWH j⟩)
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact (mem_restrictScalars C).2 (mem_adjoin_simple_self H θ'')
  obtain ⟨a, haH, hba⟩ := hval b ((mem_restrictScalars C).1 (hK hb)) hb0
  have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at hba; exact hb0 ((Valuation.zero_iff w).1 hba)
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  obtain ⟨c, hcL, hac⟩ := (show a ∈ henselization w (localizedAlgebra C x'' W) from haH).2 (w a) hwa
  have hwc : w c = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hwc; exact hwa.ne' hwc.symm
  obtain ⟨γ, e, hγ, hce⟩ := hsh.2.2.2.1 c (adjoin_le_baseField C x'' W θ0 hcL) hc0
  exact ⟨γ, e, hγ, by rw [hba, ← hwc, hce]⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
