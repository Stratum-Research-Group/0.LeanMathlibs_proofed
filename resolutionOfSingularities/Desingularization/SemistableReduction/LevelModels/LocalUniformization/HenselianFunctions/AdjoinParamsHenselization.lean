import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InverseParameter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem le_adjoinParams : L ≤ adjoinParams L a := le_sup_left

omit [CompleteSpace Ω] in
theorem isSeparable_of_le {E F : IntermediateField k Ω} (h : E ≤ F) {x : Ω} (hx : IsSeparable E x) : IsSeparable F x := by
  let _ : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top F

theorem mul_mem_adjoinParams : (z' : Ω) * a j ∈ adjoinParams L a :=
  mul_mem (le_adjoinParams z'.2) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a j)

theorem sum_coeff_mul_pow_mem_adjoinParams (f : L) (β : Ω) (hβ : β ∈ adjoinParams L a) (n : ℕ) :
    ∑ e ∈ Finset.range n, A.coeff e f * β ^ e ∈ adjoinParams L a :=
  sum_mem fun e _ => mul_mem (le_adjoinParams (coeffInField A e f).2) (pow_mem hβ e)

theorem evalSeries_coord_mem_adjoinParams (i : Fin A.D) : evalSeries A ((z' : Ω) * a j) (A.tt i) ∈ adjoinParams L a := by
  obtain ⟨d, hd⟩ := A.poly i
  rw [evalSeries_eq_sum_of_coeff_eq_zero A _ (d := d) fun e he => hd e he]
  exact sum_coeff_mul_pow_mem_adjoinParams A (A.tt i) _ (mul_mem_adjoinParams z' j) _

theorem map_mem_henselization_adjoinParams [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (hgL : ∀ f : L, g f = shiftAlgHom A hG z' j hz f) (hga : ∀ i, g (a i) = a i) :
    ∀ x ∈ adjoinParams L a, g x ∈ henselization (normValuation Ω) (adjoinParams L a) := by
  have hB := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  obtain ⟨E, hE⟩ := (hB (adjoinParams L a)).1
  have hF0 : (IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω))).map (g : Ω →ₐ[k] Ω) ≤ adjoinParams L a := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show g (A.tt i) ∈ adjoinParams L a
    rw [hgL, shiftAlgHom_apply_of_mem_axisRing A hG z' j hz (A.tt_mem i)]
    exact evalSeries_coord_mem_adjoinParams A z' j i
  have hsg : ∀ f : L, (f : Ω) ∈ A.Sg → g f ∈ E := by
    intro f hf
    have hsep := isSeparable_of_le hF0 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.isSeparable_map_of_isSeparable g _ (A.sepAlg f))
    rw [hgL, shiftAlgHom_apply_of_mem_axisRing A hG z' j hz hf] at hsep ⊢
    have := mem_henselization_of_hasSum hsep (sum_coeff_mul_pow_mem_adjoinParams A f _ (mul_mem_adjoinParams z' j))
      (hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hf) (nnnorm_mul_gaussTuple_le A hG z' j hz) (nnnorm_scale_lt_one A z' hz))
    rw [← hE] at this; exact this
  have hL : ∀ f : L, g f ∈ E := by
    intro f
    obtain ⟨n, d, hn, hd, h0, e⟩ := exists_mul_eq_of_mem_axisRing A f
    have hf : (f : Ω) = n / d := by rw [← e]; push_cast; field_simp
    rw [hf, map_div₀]
    exact div_mem (hsg n hn) (hsg d hd)
  have hle : adjoinParams L a ≤ E.comap (g : Ω →ₐ[k] Ω) := by
    refine sup_le (fun x hx => hL ⟨x, hx⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show g (a i) ∈ E
    rw [hga, ← SetLike.mem_coe, hE]
    exact Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization _ _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a i)
  intro x hx
  have h2 : g x ∈ E := hle hx
  rw [← hE]; exact h2

end
end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem mem_henselization_map_adjoinParams [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) (g : Ω ≃ₐ[k] Ω)
    (hgL : ∀ f : L, g f = shiftAlgHom A hG z' j hz f) (hga : ∀ i, g (a i) = a i) (hzfix : A.τ z' = PowerSeries.C z') :
    ∀ x ∈ adjoinParams L a, x ∈ henselization (normValuation Ω) ((adjoinParams L a).map (g : Ω →ₐ[k] Ω)) := by
  have hB := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  set M' := (adjoinParams L a).map (g : Ω →ₐ[k] Ω) with hM'
  obtain ⟨E, hE⟩ := (hB M').1
  have hmap : ∀ y ∈ adjoinParams L a, g y ∈ M' := fun y hy => (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have hfixL : ∀ f : L, A.τ f = PowerSeries.C f → (f : Ω) ∈ M' := by
    intro f hf
    have := hmap f (le_adjoinParams f.2)
    rwa [hgL, shiftAlgHom_eq_self_of_toPowerSeries_eq_C A hG z' j hz hf] at this
  have hβ : (z' : Ω) * a j ∈ M' := by
    refine mul_mem (hfixL z' hzfix) ?_
    have := hmap (a j) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a j)
    rwa [hga] at this
  have hc : (A.lawc : Ω) ∈ M' := hfixL A.lawc A.toPowerSeries_lawConstant
  have hγ : inverseParameter A z' j (a := a) ∈ M' := div_mem (neg_mem hβ) (add_mem (one_mem _) (mul_mem hc hβ))
  have hterm : ∀ (f : L) e, shiftAlgHom A hG z' j hz (coeffInField A e f) * inverseParameter A z' j (a := a) ^ e ∈ M' := by
    intro f e
    have := hmap (coeffInField A e f) (le_adjoinParams (coeffInField A e f).2)
    rw [hgL] at this
    exact mul_mem this (pow_mem hγ e)
  have hF0 : IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω)) ≤ M' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := A.poly i
    refine mem_of_hasSum_of_eventually_zero (hasSum_shiftAlgHom_mul_inverseParameter_pow A hG z' j hz (A.tt_mem i)) (d := d) (fun e he => ?_) (hterm _)
    have h0 : coeffInField A e (A.tt i) = 0 := Subtype.ext (hd e he)
    rw [h0, map_zero, zero_mul]
  have hsg : ∀ f : L, (f : Ω) ∈ A.Sg → (f : Ω) ∈ E := by
    intro f hf
    have := mem_henselization_of_hasSum (isSeparable_of_le hF0 (A.sepAlg f)) (fun n => sum_mem fun e _ => hterm f e)
      (hasSum_shiftAlgHom_mul_inverseParameter_pow A hG z' j hz hf)
    rw [← hE] at this; exact this
  have hL : ∀ f : L, (f : Ω) ∈ E := by
    intro f
    obtain ⟨n, d, hn, hd, h0, e⟩ := exists_mul_eq_of_mem_axisRing A f
    have hf : (f : Ω) = n / d := by rw [← e]; push_cast; field_simp
    rw [hf]; exact div_mem (hsg n hn) (hsg d hd)
  have hle : adjoinParams L a ≤ E := by
    refine sup_le (fun x hx => hL ⟨x, hx⟩) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h1 := hmap (a i) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a i)
    rw [hga] at h1
    show a i ∈ (E : Set Ω)
    rw [hE]; exact Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization _ _ h1
  intro x hx
  have h2 : x ∈ E := hle hx
  rw [← hE]; exact h2

theorem image_henselization_adjoinParams_eq [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (hgL : ∀ f : L, g f = shiftAlgHom A hG z' j hz f) (hga : ∀ i, g (a i) = a i)
    (hzfix : A.τ z' = PowerSeries.C z') :
    g '' henselization (normValuation Ω) (adjoinParams L a) = henselization (normValuation Ω) (adjoinParams L a) := by
  have hB := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_of_mem_henselization hB g hg _ _ (map_mem_henselization_adjoinParams A hG z' j hz hw g hg hgL hga) hy
  · intro hx
    have h1 : x ∈ henselization (normValuation Ω) ((adjoinParams L a).map (g : Ω →ₐ[k] Ω)) :=
      (hB _).2.2.1 (adjoinParams L a) (fun y hy => mem_henselization_map_adjoinParams A hG z' j hz hw g hgL hga hzfix y hy) hx
    have hg' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
      have := hg (g.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
    have h2 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_map g.symm hg' _ h1
    have hcomp : ((g.symm : Ω →ₐ[k] Ω).comp (g : Ω →ₐ[k] Ω)) = AlgHom.id k Ω := by ext y; simp
    rw [IntermediateField.map_map, hcomp, IntermediateField.map_id] at h2
    exact ⟨g.symm x, h2, by simp⟩

end
end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
