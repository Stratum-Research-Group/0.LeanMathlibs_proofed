import Mathlib
import Foliation.AllRanks.Local.TerminalCase.SaturationAlongBoundary

universe u

namespace Foliation.AllRanks.Local.Slicing

open Matrix

theorem eq_zero_of_sum_mul_algebraMap_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ} {X : Type*} (f : Fin m → X → K)
    (hind : ∀ e : Fin m → K, (∀ x, ∑ j, e j * f j x = 0) → e = 0) (g : Fin m → L)
    (hg : ∀ x, ∑ j, g j * algebraMap K L (f j x) = 0) : g = 0 := by
  classical
  obtain ⟨y, hy⟩ := TerminalCase.exists_isUnit_minor f hind
  set A : Matrix (Fin m) (Fin m) K := Matrix.of fun l j => f j (y l) with hAdef
  set AL := (algebraMap K L).mapMatrix A with hALdef
  have hA : IsUnit AL := hy.map _
  have hdet : IsUnit AL.det := (Matrix.isUnit_iff_isUnit_det AL).mp hA
  have hmv : Matrix.mulVec AL g = 0 := by
    funext l
    simp only [Matrix.mulVec, dotProduct, hALdef, RingHom.mapMatrix_apply, Matrix.map_apply, hAdef,
      Matrix.of_apply, Pi.zero_apply]
    rw [← hg (y l)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have := congrArg (fun v => Matrix.mulVec AL⁻¹ v) hmv
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using this

theorem finrank_span_eq_of_maxLinearIndependent {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (S : Set M) (m : ℕ)
    (hup : ∀ f : Fin (m + 1) → M, (∀ i, f i ∈ S) → ¬ LinearIndependent K f)
    (hlow : ∃ f : Fin m → M, (∀ i, f i ∈ S) ∧ LinearIndependent K f) :
    FiniteDimensional K (Submodule.span K S) ∧ Module.finrank K (Submodule.span K S) = m := by
  classical
  obtain ⟨b, hbS, hspan, hbli⟩ := exists_linearIndependent K S
  have hno : ∀ t : Finset M, (t : Set M) ⊆ b → t.card ≠ m + 1 := by
    intro t htb htc
    let e := t.equivFin
    let f : Fin (m + 1) → M := fun i => (e.symm (Fin.cast htc.symm i) : M)
    refine hup f (fun i => hbS (htb (e.symm _).2)) ?_
    have h1 : LinearIndependent K (fun x : (t : Set M) => (x : M)) :=
      hbli.comp (Set.inclusion htb) (Set.inclusion_injective htb)
    have h2 : Function.Injective (fun i : Fin (m + 1) => (⟨f i, (e.symm (Fin.cast htc.symm i)).2⟩ : (t : Set M))) := by
      intro i j hij
      have : e.symm (Fin.cast htc.symm i) = e.symm (Fin.cast htc.symm j) := Subtype.ext (congrArg Subtype.val hij)
      exact Fin.cast_injective _ (e.symm.injective this)
    exact h1.comp _ h2
  have hbfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, htb, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
    exact hno t htb htc
  have hcard : hbfin.toFinset.card ≤ m := by
    by_contra hgt
    push Not at hgt
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ hbfin.toFinset.card by omega)
    exact hno t (fun x hx => (Set.Finite.mem_toFinset hbfin).mp (hts hx)) htc
  haveI : FiniteDimensional K (Submodule.span K b) := FiniteDimensional.span_of_finite K hbfin
  rw [← hspan]
  refine ⟨inferInstance, ?_⟩
  apply le_antisymm
  · calc Module.finrank K (Submodule.span K b) ≤ hbfin.toFinset.card := by
          have := finrank_span_finset_le_card (R := K) hbfin.toFinset
          rwa [Set.Finite.coe_toFinset] at this
      _ ≤ m := hcard
  · obtain ⟨f, hfS, hfli⟩ := hlow
    have hmem : ∀ i, f i ∈ Submodule.span K b := fun i => by rw [hspan]; exact Submodule.subset_span (hfS i)
    let f' : Fin m → Submodule.span K b := fun i => ⟨f i, hmem i⟩
    have hli' : LinearIndependent K f' := LinearIndependent.of_comp (Submodule.span K b).subtype hfli
    simpa using hli'.fintype_card_le_finrank

end Foliation.AllRanks.Local.Slicing
