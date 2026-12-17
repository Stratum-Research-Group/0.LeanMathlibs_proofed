import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectedSpectrumTypeTwo
open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

variable {p : ℕ} [Fact p.Prime]

theorem isConnectedTensorSpectrum_of_sphericallyComplete (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (h2 : IsConnectedSpectrumTypeTwo.{u} p) {C N : Type u}
    [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N)
    (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete C)
    (halg : ∀ x : N, IsAlgebraic (adjoin C {a}) x) : IsConnectedTensorSpectrum C N := by
  classical
  haveI := hC.ac; haveI := hC.chr
  by_cases ha : a ∈ Set.range (algebraMap C N)
  · intro N' _ _ _; exact isConnected_tensorSpectrum_of_bijective (bijective_algebraMap_of_mem_range a ha halg)
  obtain ⟨c₀, hc₀⟩ := exists_norm_sub_algebraMap_le_of_sphericallyComplete hsph a
  set ρ := ‖a - algebraMap C N c₀‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ha ⟨c₀, h.symm⟩)
  obtain ⟨d, hd⟩ := hC.onto ρ hρ.le
  have hd0 : algebraMap C N d ≠ 0 := by
    intro h; rw [← norm_algebraMap' N, h, norm_zero] at hd; linarith
  set a' := (a - algebraMap C N c₀) / algebraMap C N d with ha'def
  have ha'1 : ‖a'‖ = 1 := by rw [norm_div, norm_algebraMap', hd]; exact div_self hρ.ne'
  have ha'c : ∀ c, 1 ≤ ‖a' - algebraMap C N c‖ := by
    intro c
    have e : a' - algebraMap C N c = (a - algebraMap C N (c₀ + d * c)) / algebraMap C N d := by
      rw [ha'def, map_add, map_mul]; field_simp; ring
    rw [e, norm_div, norm_algebraMap', hd, le_div_iff₀ hρ, one_mul]; exact hc₀ _
  have hadj : adjoin C {a'} = adjoin C {a} := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact div_mem (sub_mem (mem_adjoin_simple_self C a) (IntermediateField.algebraMap_mem _ c₀))
        (IntermediateField.algebraMap_mem _ d)
    · rw [adjoin_simple_le_iff]
      have e : a = a' * algebraMap C N d + algebraMap C N c₀ := by
        rw [ha'def]; field_simp; ring
      rw [e]
      exact add_mem (mul_mem (mem_adjoin_simple_self C a') (IntermediateField.algebraMap_mem _ d))
        (IntermediateField.algebraMap_mem _ c₀)
  have halg' : ∀ x : N, IsAlgebraic (adjoin C {a'}) x := by rw [hadj]; exact halg
  obtain ⟨S, _, _, _, _, g, hg⟩ := hAmb N
  letI : Algebra C S := (g.comp (algebraMap C N)).toAlgebra
  have hns : ∀ (c : C) (x : S), ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    intro c x
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (by rw [show algebraMap C S c = g (algebraMap C N c) from rfl, hg,
      norm_algebraMap'])
  letI : NormedAlgebra C S := { norm_smul_le := hns }
  let φ : N →ₐ[C] S := { g with commutes' := fun c => rfl }
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := hg
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  refine isConnected_tensorSpectrum_of_adjoinFinset (fun s => ?_)
  choose n P hPs hPx hPc using fun x : N => exists_separable_eval_algHom_pow_char_pow_eq_zero (p := p) φ a' (halg' x)
  set s' := s.image fun x => φ (x ^ p ^ n x)
  have hconn := h2 C S (φ a') s' hC hsph (fun c => by
      rw [← AlgHom.commutes φ, ← map_sub, hφ]; exact ha'c c) (by rw [hφ]; exact ha'1)
    (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨P x, hPs x, hPx x, hPc x⟩)
  set H := adjoin C (insert (φ a') (s' : Set S))
  have hsH : ∀ y ∈ s', y ∈ H := fun y hy => subset_adjoin C _ (Set.mem_insert_of_mem _ hy)
  set A := IntermediateField.adjoin H (φ '' (s : Set N))
  set H' : IntermediateField C S := A.restrictScalars C
  have hle : H ≤ H' := fun y hy => A.algebraMap_mem ⟨y, hy⟩
  haveI : CharP H p := (algebraMap H S).charP (algebraMap H S).injective p
  have hpi : IsPurelyInseparable H A := by
    rw [isPurelyInseparable_adjoin_iff_pow_mem (F := H) (E := S) (q := p)]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨n x, ⟨⟨φ (x ^ p ^ n x), hsH _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩, ?_⟩⟩
    show φ (x ^ p ^ n x) = φ x ^ p ^ n x
    rw [map_pow]
  have hfrob : ∀ l : H', ∃ m : ℕ, ∃ k : H, IntermediateField.inclusion hle k = l ^ p ^ m := by
    intro l
    obtain ⟨m, k, hk⟩ := IsPurelyInseparable.pow_mem H p (⟨l.1, l.2⟩ : A)
    refine ⟨m, k, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  have hconn' : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C H' N') := by
    intro N' _ _ _
    exact isConnected_tensorSpectrum_of_eq_of_comp_eq hAm (IntermediateField.inclusion hle) (fun _ => rfl)
      (fun y₁ h₁ y₂ h₂ e => eq_of_comp_tensorMapLeft_eq_of_pow_mem_range (p := p) _ hfrob h₁ h₂ e) (hconn N')
  have hmap : (adjoinFinset C s).map φ ≤ H' := by
    rw [adjoinFinset, adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact subset_adjoin H _ ⟨x, hx, rfl⟩
  let ψ : adjoinFinset C s →ₐ[C] H' := (IntermediateField.inclusion hmap).comp (equivMap (adjoinFinset C s) φ).toAlgHom
  exact isConnected_tensorSpectrum_of_isometry hAm ψ (fun x => hφ x) hconn'

theorem connAtOfSimpleAlgebraic_of_isConnectedSpectrumTypeTwo (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (h2 : IsConnectedSpectrumTypeTwo.{u} p) :
    ConnAtOfSimpleAlgebraic.{u} p :=
  connAtOfSimpleAlgebraic_of_algebraicOverSimple hAm hAmb fun _ _ _ _ _ _ a hC hsph halg => isConnectedTensorSpectrum_of_sphericallyComplete hAm hAmb h2 a hC hsph halg

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
