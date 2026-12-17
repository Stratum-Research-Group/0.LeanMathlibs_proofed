import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverProof

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def conjDerivation (σ : E ≃ₐ[k] E) (θ : Derivation k E E) : Derivation k E E where
  toFun x := σ (θ (σ.symm x))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (θ (σ.symm (x * y))) = x • σ (θ (σ.symm y)) + y • σ (θ (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

theorem conjDerivation_apply (σ : E ≃ₐ[k] E) (θ : Derivation k E E) (x : E) : conjDerivation σ θ x = σ (θ (σ.symm x)) := rfl

theorem conjDerivation_add (σ : E ≃ₐ[k] E) (θ η : Derivation k E E) : conjDerivation σ (θ + η) = conjDerivation σ θ + conjDerivation σ η := by
  ext x; simp [conjDerivation_apply]

theorem conjDerivation_smul (σ : E ≃ₐ[k] E) (e : E) (θ : Derivation k E E) : conjDerivation σ (e • θ) = σ e • conjDerivation σ θ := by
  ext x; simp [conjDerivation_apply]

theorem conjDerivation_zero (σ : E ≃ₐ[k] E) : conjDerivation σ 0 = 0 := by
  ext x; simp [conjDerivation_apply]

theorem conjDerivation_mem_extendedFoliation (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[k] E)
    (hσK : ∀ a ∈ K, σ a = a) (θ : Derivation k E E) (hθ : θ ∈ extendedFoliation K F) : conjDerivation σ θ ∈ extendedFoliation K F := by
  have hσsK : ∀ a ∈ K, σ.symm a = a := fun a ha => by
    conv_lhs => rw [← hσK a ha]
    exact σ.symm_apply_apply a
  change θ ∈ Submodule.span E _ at hθ
  change conjDerivation σ θ ∈ Submodule.span E _
  induction hθ using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨D, hD, hηD⟩ := hη
    refine Submodule.subset_span ⟨D, hD, fun a => ?_⟩
    rw [conjDerivation_apply, hσsK _ a.2, hηD, hσK _ (D a).2]
  | zero => rw [conjDerivation_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [conjDerivation_add]; exact Submodule.add_mem _ ha hb
  | smul e a _ ha => rw [conjDerivation_smul]; exact Submodule.smul_mem _ _ ha

theorem map_mem_spanIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (P : Set E) {x : E} (hx : x ∈ spanIn C P) :
    σ x ∈ spanIn (C.map σ.toAlgHom) (σ '' P) := by
  change x ∈ Submodule.span C P at hx
  change σ x ∈ Submodule.span (C.map σ.toAlgHom) (σ '' P)
  induction hx using Submodule.span_induction with
  | mem p hp => exact Submodule.subset_span ⟨p, hp, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : σ (c • a) = (⟨σ c, Subalgebra.mem_map.2 ⟨c, c.2, rfl⟩⟩ : C.map σ.toAlgHom) • σ a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [e]; exact Submodule.smul_mem _ _ ha

theorem symm_mem_spanIn_of_mem_spanIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (P : Set E) {y : E}
    (hy : y ∈ spanIn (C.map σ.toAlgHom) (σ '' P)) : σ.symm y ∈ spanIn C P := by
  change y ∈ Submodule.span (C.map σ.toAlgHom) (σ '' P) at hy
  change σ.symm y ∈ Submodule.span C P
  induction hy using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨q, hq, rfl⟩ := hp
    rw [AlgEquiv.symm_apply_apply]; exact Submodule.subset_span hq
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    obtain ⟨c0, hc0, hc⟩ := Subalgebra.mem_map.1 c.2
    have e : σ.symm (c • a) = (⟨c0, hc0⟩ : C) • σ.symm a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, ← hc]
      simp
    rw [e]; exact Submodule.smul_mem _ _ ha

theorem conjDerivation_mem_foliationLogDerivationExtensions (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[k] E)
    (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E) (θ : Derivation k E E)
    (hθ : θ ∈ foliationLogDerivationExtensions K F C P) : conjDerivation σ θ ∈ foliationLogDerivationExtensions K F (C.map σ.toAlgHom) (σ '' P) := by
  obtain ⟨hF, hC, hP⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ
  rw [mem_foliationLogDerivationExtensions_iff]
  have hsymm : ∀ y ∈ C.map σ.toAlgHom, σ.symm y ∈ C := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Subalgebra.mem_map.1 hy
    show σ.symm (σ c) ∈ C
    rw [AlgEquiv.symm_apply_apply]; exact hc
  refine ⟨conjDerivation_mem_extendedFoliation K F σ hσK θ hF, fun y hy => ?_, fun y hy hyP => ?_⟩
  · rw [conjDerivation_apply]
    exact Subalgebra.mem_map.2 ⟨_, hC _ (hsymm y hy), rfl⟩
  · rw [conjDerivation_apply]
    have h1 := hP _ (hsymm y hy) (symm_mem_spanIn_of_mem_spanIn_map σ C P hyP)
    exact map_mem_spanIn_map σ C P h1

theorem conjDerivation_mem_foliationLogDerivationExtensions_of_fixes (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[k] E)
    (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E) (hσP : ∀ p ∈ P, σ p = p) (θ : Derivation k E E)
    (hθ : θ ∈ foliationLogDerivationExtensions K F C P) : conjDerivation σ θ ∈ foliationLogDerivationExtensions K F (C.map σ.toAlgHom) P := by
  have hP : σ '' P = P := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩; rw [hσP p hp]; exact hp
    · intro hz; exact ⟨z, hz, hσP z hz⟩
  have := conjDerivation_mem_foliationLogDerivationExtensions K F σ hσK C P θ hθ
  rwa [hP] at this

end Foliation.AllRanks.Global.InvariantIdeals
