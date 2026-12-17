import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MonicDivisors
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure GaloisData (S : IntermediateFieldData K) (σ : S.subgroup ≃+* S.subgroup) : Prop where
  iso : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖
  lfix : ∀ z : S.subgroup, (z : K) ∈ S.L → σ z = z
  pmap : ∀ z : S.subgroup, (z : K) ∈ S.P → (σ z : K) ∈ S.P ∧ (σ.symm z : K) ∈ S.P
  pfix : ∀ z : S.subgroup, (z : K) ∈ S.P → z ≠ 0 → ‖(σ z : K) - z‖ < ‖(z : K)‖
  kmap : ∀ z : S.subgroup, (z : K) ∈ S.invariantField → (σ z : K) ∈ S.invariantField ∧ (σ.symm z : K) ∈ S.invariantField
  kres : ∀ z : S.subgroup, (z : K) ∈ S.invariantField → ‖(z : K)‖ ≤ 1 → ‖(σ z : K) - z‖ < 1

theorem GaloisData.symm {S : IntermediateFieldData K} {σ : S.subgroup ≃+* S.subgroup} (h : GaloisData S σ) : GaloisData S σ.symm where
  iso := isIso_symm h.iso
  lfix z hz := by rw [RingEquiv.symm_apply_eq, h.lfix z hz]
  pmap z hz := ⟨(h.pmap z hz).2, by rw [RingEquiv.symm_symm]; exact (h.pmap z hz).1⟩
  pfix z hz hz0 := by
    set w := σ.symm z
    have hw : (w : K) ∈ S.P := (h.pmap z hz).2
    have hw0 : w ≠ 0 := by simpa [w] using hz0
    have e : σ w = z := RingEquiv.apply_symm_apply σ z
    have := h.pfix w hw hw0
    rw [e] at this
    have hn : ‖(w : K)‖ = ‖(z : K)‖ := by rw [← e, h.iso]
    rw [norm_sub_rev, ← hn]; exact this
  kmap z hz := ⟨(h.kmap z hz).2, by rw [RingEquiv.symm_symm]; exact (h.kmap z hz).1⟩
  kres z hz hz1 := by
    set w := σ.symm z
    have hw : (w : K) ∈ S.invariantField := (h.kmap z hz).2
    have e : σ w = z := RingEquiv.apply_symm_apply σ z
    have hw1 : ‖(w : K)‖ ≤ 1 := by rw [← h.iso w, e]; exact hz1
    have := h.kres w hw hw1
    rw [e, norm_sub_rev] at this; exact this

theorem GaloisData.mul {S : IntermediateFieldData K} {σ τ : S.subgroup ≃+* S.subgroup} (hσ : GaloisData S σ) (hτ : GaloisData S τ) : GaloisData S (σ * τ) where
  iso z := by change ‖(σ (τ z) : K)‖ = _; rw [hσ.iso, hτ.iso]
  lfix z hz := by change σ (τ z) = z; rw [hτ.lfix z hz, hσ.lfix z hz]
  pmap z hz := ⟨(hσ.pmap _ (hτ.pmap z hz).1).1, by
    change (τ.symm (σ.symm z) : K) ∈ S.P; exact (hτ.pmap _ (hσ.pmap z hz).2).2⟩
  pfix z hz hz0 := by
    change ‖(σ (τ z) : K) - z‖ < _
    have hτz : (τ z : K) ∈ S.P := (hτ.pmap z hz).1
    have hτ0 : τ z ≠ 0 := by simpa using hz0
    have h1 := hσ.pfix _ hτz hτ0
    rw [hτ.iso] at h1
    have h2 := hτ.pfix z hz hz0
    have : (σ (τ z) : K) - z = ((σ (τ z) : K) - τ z) + ((τ z : K) - z) := by ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
  kmap z hz := ⟨(hσ.kmap _ (hτ.kmap z hz).1).1, by
    change (τ.symm (σ.symm z) : K) ∈ S.invariantField; exact (hτ.kmap _ (hσ.kmap z hz).2).2⟩
  kres z hz hz1 := by
    change ‖(σ (τ z) : K) - z‖ < 1
    have h1 := hσ.kres _ (hτ.kmap z hz).1 (by rw [hτ.iso]; exact hz1)
    have h2 := hτ.kres z hz hz1
    have : (σ (τ z) : K) - z = ((σ (τ z) : K) - τ z) + ((τ z : K) - z) := by ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem GaloisData.one (S : IntermediateFieldData K) : GaloisData S (1 : S.subgroup ≃+* S.subgroup) where
  iso _ := rfl
  lfix _ _ := rfl
  pmap _ hz := ⟨hz, hz⟩
  pfix z _ hz0 := by
    change ‖(z : K) - z‖ < _
    rw [sub_self, norm_zero]; exact norm_pos_iff.2 (by simpa using hz0)
  kmap _ hz := ⟨hz, hz⟩
  kres z _ _ := by change ‖(z : K) - z‖ < 1; simp

def galoisSubgroup (S : IntermediateFieldData K) : Subgroup (S.subgroup ≃+* S.subgroup) where
  carrier := {σ | GaloisData S σ}
  mul_mem' := GaloisData.mul
  one_mem' := GaloisData.one S
  inv_mem' := GaloisData.symm

theorem IntermediateFieldData.generated_le_extension (S : IntermediateFieldData K) : S.P ≤ S.fieldEquiv := le_sup_left
theorem IntermediateFieldData.lower_le_extension (S : IntermediateFieldData K) : S.L ≤ S.fieldEquiv := le_sup_right
theorem IntermediateFieldData.extension_le_ambient (S : IntermediateFieldData K) : S.fieldEquiv ≤ S.subgroup := fun _ hy => S.invariantField_le_ambient (S.extension_le_invariantField hy)

theorem AdmissibleGroup.automorphism_mem {S : IntermediateFieldData K} {γ : S.fieldEquiv ≃+* S.fieldEquiv} (hγ : AdmissibleGroup S γ)
    (hst : ∀ i, ‖(hγ.extension (S.minpolyPrimitiveElementInvariant.coeff i) : K) - S.minpolyPrimitiveElementInvariant.coeff i‖ < 1)
    (hL : ∀ y : S.fieldEquiv, (y : K) ∈ S.L → γ y = y)
    (hP : ∀ y : S.fieldEquiv, (y : K) ∈ S.P → (γ y : K) ∈ S.P ∧ (γ.symm y : K) ∈ S.P ∧
      (y ≠ 0 → ‖(γ y : K) - y‖ < ‖(y : K)‖)) :
    ∃ σ ∈ galoisSubgroup S, ∀ (z : S.subgroup) (hz : (z : K) ∈ S.fieldEquiv), (σ z : K) = γ ⟨z, hz⟩ := by
  obtain ⟨σ, hiso, hagree, hk, hkr⟩ := hγ.exists_automorphism hst
  refine ⟨σ, ⟨hiso, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, fun z hz hz0 => ?_, hk, hkr⟩, hagree⟩
  · have hzF : (z : K) ∈ S.fieldEquiv := S.lower_le_extension hz
    apply Subtype.ext
    rw [hagree z hzF, hL ⟨z, hzF⟩ hz]
  · have hzF : (z : K) ∈ S.fieldEquiv := S.generated_le_extension hz
    rw [hagree z hzF]; exact (hP ⟨z, hzF⟩ hz).1
  · have hzF : (z : K) ∈ S.fieldEquiv := S.generated_le_extension hz
    set w : S.fieldEquiv := γ.symm ⟨z, hzF⟩ with hwdef
    have hw : σ ⟨w, S.extension_le_ambient w.2⟩ = z := by
      apply Subtype.ext; rw [hagree _ w.2]
      have : (⟨(w : K), w.2⟩ : S.fieldEquiv) = w := rfl
      rw [this, hwdef, RingEquiv.apply_symm_apply]
    rw [← hw, RingEquiv.symm_apply_apply]; exact (hP ⟨z, hzF⟩ hz).2.1
  · have hzF : (z : K) ∈ S.fieldEquiv := S.generated_le_extension hz
    rw [hagree z hzF]
    refine (hP ⟨z, hzF⟩ hz).2.2 fun h0 => hz0 ?_
    have h1 : (z : K) = 0 := by
      have := congrArg (fun y : S.fieldEquiv => (y : K)) h0
      simpa using this
    exact Subtype.ext (by rw [h1]; simp)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
