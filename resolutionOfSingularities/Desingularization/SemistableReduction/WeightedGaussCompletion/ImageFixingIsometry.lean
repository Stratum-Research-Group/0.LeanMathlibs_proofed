import Desingularization.SemistableReduction.WeightedGaussCompletion.ReducedConjugateCofactor
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure IsImageFixingIsometry (S : SimpleRootSetup K) (σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) : Prop where
  iso : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖
  lfix : ∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.L → σ z = z
  pmap : ∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.P → (σ z : K) ∈ S.P ∧ (σ.symm z : K) ∈ S.P
  pfix : ∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.P → z ≠ 0 → ‖(σ z : K) - z‖ < ‖(z : K)‖
  kmap : ∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.baseClosureAdjoinRoot → (σ z : K) ∈ S.baseClosureAdjoinRoot ∧ (σ.symm z : K) ∈ S.baseClosureAdjoinRoot
  kres : ∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.baseClosureAdjoinRoot → ‖(z : K)‖ ≤ 1 → ‖(σ z : K) - z‖ < 1

theorem IsImageFixingIsometry.symm {S : SimpleRootSetup K} {σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (h : IsImageFixingIsometry S σ) : IsImageFixingIsometry S σ.symm where
  iso := norm_symm_apply_eq h.iso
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
    have hw : (w : K) ∈ S.baseClosureAdjoinRoot := (h.kmap z hz).2
    have e : σ w = z := RingEquiv.apply_symm_apply σ z
    have hw1 : ‖(w : K)‖ ≤ 1 := by rw [← h.iso w, e]; exact hz1
    have := h.kres w hw hw1
    rw [e, norm_sub_rev] at this; exact this

theorem IsImageFixingIsometry.mul {S : SimpleRootSetup K} {σ τ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (hσ : IsImageFixingIsometry S σ) (hτ : IsImageFixingIsometry S τ) : IsImageFixingIsometry S (σ * τ) where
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
    change (τ.symm (σ.symm z) : K) ∈ S.baseClosureAdjoinRoot; exact (hτ.kmap _ (hσ.kmap z hz).2).2⟩
  kres z hz hz1 := by
    change ‖(σ (τ z) : K) - z‖ < 1
    have h1 := hσ.kres _ (hτ.kmap z hz).1 (by rw [hτ.iso]; exact hz1)
    have h2 := hτ.kres z hz hz1
    have : (σ (τ z) : K) - z = ((σ (τ z) : K) - τ z) + ((τ z : K) - z) := by ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem IsImageFixingIsometry.one (S : SimpleRootSetup K) : IsImageFixingIsometry S (1 : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) where
  iso _ := rfl
  lfix _ _ := rfl
  pmap _ hz := ⟨hz, hz⟩
  pfix z _ hz0 := by
    change ‖(z : K) - z‖ < _
    rw [sub_self, norm_zero]; exact norm_pos_iff.2 (by simpa using hz0)
  kmap _ hz := ⟨hz, hz⟩
  kres z _ _ := by change ‖(z : K) - z‖ < 1; simp

def imageFixingIsometrySubgroup (S : SimpleRootSetup K) : Subgroup (S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) where
  carrier := {σ | IsImageFixingIsometry S σ}
  mul_mem' := IsImageFixingIsometry.mul
  one_mem' := IsImageFixingIsometry.one S
  inv_mem' := IsImageFixingIsometry.symm

theorem SimpleRootSetup.perfectSubfield_le_compositum (S : SimpleRootSetup K) : S.P ≤ S.compositum := le_sup_left
theorem SimpleRootSetup.imageSubfield_le_compositum (S : SimpleRootSetup K) : S.L ≤ S.compositum := le_sup_right
theorem SimpleRootSetup.compositum_le_compositumClosureAdjoinRoot (S : SimpleRootSetup K) : S.compositum ≤ S.compositumClosureAdjoinRoot := fun _ hy => S.compositumClosure_le_compositumClosureAdjoinRoot (S.compositum_le_compositumClosure hy)

theorem IsResiduallyTrivialIsometry.exists_mem_imageFixingIsometrySubgroup_extending {S : SimpleRootSetup K} {γ : S.compositum ≃+* S.compositum} (hγ : IsResiduallyTrivialIsometry S γ)
    (hst : ∀ i, ‖(hγ.extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1)
    (hL : ∀ y : S.compositum, (y : K) ∈ S.L → γ y = y)
    (hP : ∀ y : S.compositum, (y : K) ∈ S.P → (γ y : K) ∈ S.P ∧ (γ.symm y : K) ∈ S.P ∧
      (y ≠ 0 → ‖(γ y : K) - y‖ < ‖(y : K)‖)) :
    ∃ σ ∈ imageFixingIsometrySubgroup S, ∀ (z : S.compositumClosureAdjoinRoot) (hz : (z : K) ∈ S.compositum), (σ z : K) = γ ⟨z, hz⟩ := by
  obtain ⟨σ, hiso, hagree, hk, hkr⟩ := hγ.exists_isometric_extension hst
  refine ⟨σ, ⟨hiso, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, fun z hz hz0 => ?_, hk, hkr⟩, hagree⟩
  · have hzF : (z : K) ∈ S.compositum := S.imageSubfield_le_compositum hz
    apply Subtype.ext
    rw [hagree z hzF, hL ⟨z, hzF⟩ hz]
  · have hzF : (z : K) ∈ S.compositum := S.perfectSubfield_le_compositum hz
    rw [hagree z hzF]; exact (hP ⟨z, hzF⟩ hz).1
  · have hzF : (z : K) ∈ S.compositum := S.perfectSubfield_le_compositum hz
    set w : S.compositum := γ.symm ⟨z, hzF⟩ with hwdef
    have hw : σ ⟨w, S.compositum_le_compositumClosureAdjoinRoot w.2⟩ = z := by
      apply Subtype.ext; rw [hagree _ w.2]
      have : (⟨(w : K), w.2⟩ : S.compositum) = w := rfl
      rw [this, hwdef, RingEquiv.apply_symm_apply]
    rw [← hw, RingEquiv.symm_apply_apply]; exact (hP ⟨z, hzF⟩ hz).2.1
  · have hzF : (z : K) ∈ S.compositum := S.perfectSubfield_le_compositum hz
    rw [hagree z hzF]
    refine (hP ⟨z, hzF⟩ hz).2.2 fun h0 => hz0 ?_
    have h1 : (z : K) = 0 := by
      have := congrArg (fun y : S.compositum => (y : K)) h0
      simpa using this
    exact Subtype.ext (by rw [h1]; simp)

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
