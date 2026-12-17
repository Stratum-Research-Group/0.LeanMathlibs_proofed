import Foliation.AllRanks.Global.InvariantIdeals.FlatBaseChangeTools

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_linearEquations_extendedFoliation [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hKC : K ≤ fractionFieldIn C)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) (hxC : ∀ i, x i ∈ C) :
    ∃ (L : ℕ) (g : Fin L → ι → E), (∀ l i, g l i ∈ C) ∧ (∀ θ ∈ extendedFoliation K F, ∀ l, ∑ i, g l i * θ (x i) = 0) ∧
      ∀ u : ι → E, (∀ i, u i ∈ C) → (∀ l, ∑ i, g l i * u i = 0) →
        ∃ δ ∈ extendedFoliation K F, δ ∈ derivationsPreserving (fractionFieldIn C) ∧ ∀ i, δ (x i) = u i := by
  classical
  set L' := fractionFieldIn C with hL'
  have hxL : ∀ i, x i ∈ L' := fun i => mem_fractionFieldIn_of_mem C (hxC i)
  let W : Submodule L' (ι → L') :=
    { carrier := {u | ∃ δ ∈ extendedFoliation K F, δ ∈ derivationsPreserving L' ∧ ∀ i, δ (x i) = (u i : E)}
      add_mem' := by
        rintro u v ⟨δ, hδ, hδP, hδu⟩ ⟨η, hη, hηP, hηv⟩
        refine ⟨δ + η, (extendedFoliation K F).add_mem hδ hη, fun a ha => ?_, fun i => ?_⟩
        · rw [Derivation.add_apply]; exact L'.add_mem (hδP a ha) (hηP a ha)
        · rw [Derivation.add_apply, hδu, hηv]; rfl
      zero_mem' := ⟨0, (extendedFoliation K F).zero_mem, fun a _ => by rw [Derivation.zero_apply]; exact L'.zero_mem,
        fun i => by simp⟩
      smul_mem' := by
        rintro c u ⟨δ, hδ, hδP, hδu⟩
        refine ⟨(c : E) • δ, (extendedFoliation K F).smul_mem _ hδ, fun a ha => ?_, fun i => ?_⟩
        · rw [Derivation.smul_apply, smul_eq_mul]; exact L'.mul_mem c.2 (hδP a ha)
        · rw [Derivation.smul_apply, smul_eq_mul, hδu]; rfl }
  let Q := (ι → L') ⧸ W
  let b := Module.finBasis L' Q
  let φ : (ι → L') →ₗ[L'] (Fin (Module.finrank L' Q) → L') := b.equivFun.toLinearMap ∘ₗ W.mkQ
  have hker : ∀ u, φ u = 0 ↔ u ∈ W := by
    intro u
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let γ : Fin (Module.finrank L' Q) → ι → L' := fun l i => φ (fun j => if i = j then 1 else 0) l
  have hφ : ∀ u l, ((φ u l : L') : E) = ∑ i, (u i : E) * (γ l i : E) := by
    intro u l
    rw [LinearMap.pi_apply_eq_sum_univ φ u]
    simp [γ, Finset.sum_apply]
  obtain ⟨d, hdC, hd0, hdγ⟩ := exists_common_denominator C ((Finset.univ : Finset (Fin (Module.finrank L' Q) × ι)).image
    (fun p => ((γ p.1 p.2 : L') : E))) (by
      intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact (γ p.1 p.2).2)
  have hg : ∀ l i, d * ((γ l i : L') : E) ∈ C := fun l i =>
    hdγ _ (Finset.mem_image.2 ⟨(l, i), Finset.mem_univ _, rfl⟩)
  refine ⟨Module.finrank L' Q, fun l i => d * ((γ l i : L') : E), hg, ?_, ?_⟩
  · intro θ hθ l
    have key : ∑ i, ((γ l i : L') : E) * θ (x i) = 0 := by
      change θ ∈ Submodule.span E _ at hθ
      induction hθ using Submodule.span_induction with
      | mem η hη =>
        obtain ⟨D, hD, hηD⟩ := hη
        have hηK : η ∈ derivationsPreserving K := fun a ha => by
          rw [show a = ((⟨a, ha⟩ : K) : E) from rfl, hηD]; exact (D ⟨a, ha⟩).2
        have hηL : η ∈ derivationsPreserving L' := derivationsPreserving_mono K K L' hK le_rfl hKC η hηK
        let uη : ι → L' := fun i => ⟨η (x i), hηL _ (hxL i)⟩
        have hW : uη ∈ W := ⟨η, Submodule.subset_span ⟨D, hD, hηD⟩, hηL, fun i => rfl⟩
        have h0 : ((φ uη l : L') : E) = 0 := by rw [(hker uη).2 hW]; rfl
        rw [hφ] at h0
        rw [← h0]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_comm]
      | zero => simp
      | add a c _ _ ha hc => simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, ha, hc, add_zero]
      | smul e a _ ha =>
        have : ∑ i, ((γ l i : L') : E) * (e • a) (x i) = e * ∑ i, ((γ l i : L') : E) * a (x i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Derivation.smul_apply, smul_eq_mul]; ring
        rw [this, ha, mul_zero]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, key, mul_zero]
  · intro u hu hgu
    have hsum : ∀ l, ∑ i, ((γ l i : L') : E) * u i = 0 := by
      intro l
      have h := hgu l
      simp only [mul_assoc] at h
      rw [← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left hd0
    let uL : ι → L' := fun i => ⟨u i, mem_fractionFieldIn_of_mem C (hu i)⟩
    have hz : φ uL = 0 := by
      funext l
      apply Subtype.ext
      show ((φ uL l : L') : E) = ((0 : L') : E)
      rw [hφ]
      rw [show ((0 : L') : E) = 0 from rfl, ← hsum l]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm]
    obtain ⟨δ, hδ, hδP, hδu⟩ := (hker uL).1 hz
    exact ⟨δ, hδ, hδP, fun i => hδu i⟩

end Foliation.AllRanks.Global.InvariantIdeals
