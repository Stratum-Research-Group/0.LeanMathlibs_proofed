import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.NearRoots
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure AdmissibleGroup (S : IntermediateFieldData K) (γ : S.fieldEquiv ≃+* S.fieldEquiv) : Prop where
  iso : ∀ y, ‖(γ y : K)‖ = ‖(y : K)‖
  kc : ∀ y : S.fieldEquiv, (y : K) ∈ S.Kc0 → (γ y : K) ∈ S.Kc0
  kc' : ∀ y : S.fieldEquiv, (y : K) ∈ S.Kc0 → (γ.symm y : K) ∈ S.Kc0
  kcres : ∀ y : S.fieldEquiv, (y : K) ∈ S.Kc0 → ‖(y : K)‖ ≤ 1 → ‖(γ y : K) - y‖ < 1

namespace AdmissibleGroup
variable {S : IntermediateFieldData K} {γ : S.fieldEquiv ≃+* S.fieldEquiv} (hγ : AdmissibleGroup S γ)
include hγ

noncomputable def extension : S.fixingSubgroup ≃+* S.fixingSubgroup := Classical.choose (exists_extension_of_residue S.fieldEquiv γ hγ.iso)

theorem continuous_extend : Continuous hγ.extension := (Classical.choose_spec (exists_extension_of_residue S.fieldEquiv γ hγ.iso)).1

theorem extend_isometry : ∀ x, ‖(hγ.extension x : K)‖ = ‖(x : K)‖ :=
  (Classical.choose_spec (exists_extension_of_residue S.fieldEquiv γ hγ.iso)).2.1

theorem extend_agree : ∀ a : S.fieldEquiv, (hγ.extension (Subfield.inclusion (le_topologicalClosure S.fieldEquiv) a) : K) = γ a :=
  (Classical.choose_spec (exists_extension_of_residue S.fieldEquiv γ hγ.iso)).2.2

theorem extend_symm_agree : ∀ a : S.fieldEquiv,
    (hγ.extension.symm (Subfield.inclusion (le_topologicalClosure S.fieldEquiv) a) : K) = γ.symm a := by
  intro a
  have h := hγ.extend_agree (γ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  have e : hγ.extension (Subfield.inclusion (le_topologicalClosure S.fieldEquiv) (γ.symm a)) =
      Subfield.inclusion (le_topologicalClosure S.fieldEquiv) a :=
    Subtype.ext h
  rw [← e, RingEquiv.symm_apply_apply]
  rfl

theorem extend_symm_isometry : ∀ x, ‖(hγ.extension.symm x : K)‖ = ‖(x : K)‖ := fun x => by
  rw [← hγ.extend_isometry (hγ.extension.symm x), RingEquiv.apply_symm_apply]

theorem continuous_extend_symm : Continuous hγ.extension.symm := by
  have hI : Isometry hγ.extension.symm := Isometry.of_dist_eq fun x y => by
    simp only [dist_eq_norm]
    change ‖(hγ.extension.symm x : K) - hγ.extension.symm y‖ = ‖(x : K) - y‖
    rw [← Subfield.coe_sub, ← map_sub, hγ.extend_symm_isometry, Subfield.coe_sub]
  exact hI.continuous

theorem extend_apply_base : ∀ z : S.fixingSubgroup, (z : K) ∈ S.compositum → (hγ.extension z : K) ∈ S.compositum :=
  extension_mapsTo S.fieldEquiv S.Kc0 S.le0 hγ.extension hγ.continuous_extend γ hγ.extend_agree fun a ha => hγ.kc a ha

theorem extend_symm_apply_base : ∀ z : S.fixingSubgroup, (z : K) ∈ S.compositum → (hγ.extension.symm z : K) ∈ S.compositum :=
  extension_mapsTo S.fieldEquiv S.Kc0 S.le0 hγ.extension.symm hγ.continuous_extend_symm γ.symm hγ.extend_symm_agree
    fun a ha => hγ.kc' a ha

theorem extend_restrict_base : ∀ z : S.fixingSubgroup, (z : K) ∈ S.compositum → ‖(z : K)‖ ≤ 1 →
    ‖(hγ.extension z : K) - z‖ < 1 :=
  extension_restrict S.fieldEquiv S.Kc0 S.le0 hγ.extension hγ.extend_isometry γ hγ.extend_agree fun a ha h1 => hγ.kcres a ha h1

end AdmissibleGroup

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
