import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparablePowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ZeroLocusApproximation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormalizedTensorSpectrum
open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

variable {p : ℕ} [Fact p.Prime]

theorem of_isImmediate (hAm : amalgamation.{u}) (hAmb : ambientAlgebraicClosure.{u}) {C N : Type u} [NormedField C]
    [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] (a : N) (hC : BaseData p C)
    (him : ∀ x : N, x ≠ 0 → ∃ c : C, ‖x - algebraMap C N c‖ < ‖x‖)
    (halg : ∀ x : N, IsAlgebraic (adjoin C {a}) x) : IsConnectedAt C N := by
  classical
  haveI := hC.ac; haveI := hC.chr; haveI := hC.cpl
  by_cases ha : a ∈ Set.range (algebraMap C N)
  · intro N' _ _ _; exact isConnected_of_bijective (bijective_of_mem a ha halg)
  obtain ⟨δ, hδ, hδa⟩ := dist_pos_of_isComplete ha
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
  have hT : ∀ c : C, φ a - algebraMap C S c = φ (a - algebraMap C N c) := fun c => by
    rw [map_sub, AlgHom.commutes]
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap C S).injective p
  refine isConnectedAt_of_fg (fun s => ?_)
  choose n P hPs hPx hPc using fun x : N => isSeparable_pow_of_mem (p := p) φ a (halg x)
  obtain ⟨H, -, hsH, hconn⟩ := isImmediate_extension (p := p) hAm (φ a) hδ
    (fun c => by rw [hT, hφ]; exact hδa c)
    (fun c => by
      obtain ⟨c'', hc''⟩ := him (a - algebraMap C N c) (sub_ne_zero.mpr fun h => ha ⟨c, h.symm⟩)
      refine ⟨c + c'', ?_⟩
      rw [hT, hT, hφ, hφ, map_add, ← sub_sub]; exact hc'')
    (s.image fun x => φ (x ^ p ^ n x)) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨P x, hPs x, hPx x, hPc x⟩)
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
      _root_.IsConnected (specPair C H' N') := by
    intro N' _ _ _
    exact isConnected_of_residue_injective hAm (IntermediateField.inclusion hle) (fun _ => rfl)
      (fun y₁ h₁ y₂ h₂ e => residue_injective_of_inseparable (p := p) _ hfrob h₁ h₂ e) (hconn N')
  have hmap : (fiberFamily C s).map φ ≤ H' := by
    rw [fiberFamily, adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact subset_adjoin H _ ⟨x, hx, rfl⟩
  let ψ : fiberFamily C s →ₐ[C] H' := (IntermediateField.inclusion hmap).comp (equivMap (fiberFamily C s) φ).toAlgHom
  exact isConnectedAt_of_le hAm ψ (fun x => hφ x) hconn'

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
