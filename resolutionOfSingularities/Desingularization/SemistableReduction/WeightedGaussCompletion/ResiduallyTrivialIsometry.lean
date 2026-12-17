import Desingularization.SemistableReduction.WeightedGaussCompletion.ClosureOfSingletonAdjoin
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure IsResiduallyTrivialIsometry (S : SimpleRootSetup K) (γ : S.compositum ≃+* S.compositum) : Prop where
  iso : ∀ y, ‖(γ y : K)‖ = ‖(y : K)‖
  kc : ∀ y : S.compositum, (y : K) ∈ S.Kc0 → (γ y : K) ∈ S.Kc0
  kc' : ∀ y : S.compositum, (y : K) ∈ S.Kc0 → (γ.symm y : K) ∈ S.Kc0
  kcres : ∀ y : S.compositum, (y : K) ∈ S.Kc0 → ‖(y : K)‖ ≤ 1 → ‖(γ y : K) - y‖ < 1

namespace IsResiduallyTrivialIsometry
variable {S : SimpleRootSetup K} {γ : S.compositum ≃+* S.compositum} (hγ : IsResiduallyTrivialIsometry S γ)
include hγ

noncomputable def extension : S.compositumClosure ≃+* S.compositumClosure := Classical.choose (exists_ringEquiv_topologicalClosure_extend S.compositum γ hγ.iso)

theorem continuous_extension : Continuous hγ.extension := (Classical.choose_spec (exists_ringEquiv_topologicalClosure_extend S.compositum γ hγ.iso)).1

theorem norm_extension : ∀ x, ‖(hγ.extension x : K)‖ = ‖(x : K)‖ :=
  (Classical.choose_spec (exists_ringEquiv_topologicalClosure_extend S.compositum γ hγ.iso)).2.1

theorem extension_inclusion : ∀ a : S.compositum, (hγ.extension (Subfield.inclusion (le_topologicalClosure S.compositum) a) : K) = γ a :=
  (Classical.choose_spec (exists_ringEquiv_topologicalClosure_extend S.compositum γ hγ.iso)).2.2

theorem extension_symm_inclusion_compositum : ∀ a : S.compositum,
    (hγ.extension.symm (Subfield.inclusion (le_topologicalClosure S.compositum) a) : K) = γ.symm a := by
  intro a
  have h := hγ.extension_inclusion (γ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  have : hγ.extension (Subfield.inclusion (le_topologicalClosure S.compositum) (γ.symm a)) =
      Subfield.inclusion (le_topologicalClosure S.compositum) a :=
    Subtype.ext h
  rw [← this, RingEquiv.symm_apply_apply]; rfl

theorem norm_extension_symm : ∀ x, ‖(hγ.extension.symm x : K)‖ = ‖(x : K)‖ := fun x => by
  rw [← hγ.norm_extension (hγ.extension.symm x), RingEquiv.apply_symm_apply]

theorem continuous_extension_symm : Continuous hγ.extension.symm := by
  have : Isometry hγ.extension.symm := Isometry.of_dist_eq fun x y => by
    simp only [dist_eq_norm]
    change ‖(hγ.extension.symm x : K) - hγ.extension.symm y‖ = ‖(x : K) - y‖
    rw [← Subfield.coe_sub, ← map_sub, hγ.norm_extension_symm, Subfield.coe_sub]
  exact this.continuous

theorem extension_mem_baseClosure : ∀ z : S.compositumClosure, (z : K) ∈ S.baseClosure → (hγ.extension z : K) ∈ S.baseClosure :=
  extension_mapsTo_closure S.compositum S.Kc0 S.le0 hγ.extension hγ.continuous_extension γ hγ.extension_inclusion fun a ha => hγ.kc a ha

theorem extension_symm_mem_baseClosure : ∀ z : S.compositumClosure, (z : K) ∈ S.baseClosure → (hγ.extension.symm z : K) ∈ S.baseClosure :=
  extension_mapsTo_closure S.compositum S.Kc0 S.le0 hγ.extension.symm hγ.continuous_extension_symm γ.symm hγ.extension_symm_inclusion_compositum
    fun a ha => hγ.kc' a ha

theorem norm_extension_sub_lt_one_of_mem_baseClosure : ∀ z : S.compositumClosure, (z : K) ∈ S.baseClosure → ‖(z : K)‖ ≤ 1 →
    ‖(hγ.extension z : K) - z‖ < 1 :=
  norm_extension_sub_lt_one S.compositum S.Kc0 S.le0 hγ.extension hγ.norm_extension γ hγ.extension_inclusion fun a ha h1 => hγ.kcres a ha h1

end IsResiduallyTrivialIsometry

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
