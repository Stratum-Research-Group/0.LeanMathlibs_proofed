import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  apply le_antisymm
  · intro x hx
    have hsub : ((Submodule.span R S : Submodule R K) : Set K) ⊆ (Submodule.span R' S : Submodule R' K) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        have := Submodule.smul_mem (Submodule.span R' S) (⟨(r : K), hle r.2⟩ : R') ha
        simpa [Subalgebra.smul_def] using this
    have := (Submodule.span_le (p := Submodule.span R' S)).mpr hsub
    exact this hx
  · exact Submodule.span_mono (Submodule.subset_span)

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S := fun _ h => Submodule.subset_span h

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem monomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    LocalToricChart.monomial e (a - b) = LocalToricChart.monomial e a / LocalToricChart.monomial e b := by
  unfold LocalToricChart.monomial
  rw [← Units.val_div_eq_div_val, ← Finset.prod_div_distrib]
  congr 2
  funext i
  rw [Pi.sub_apply, zpow_sub, div_eq_mul_inv]

theorem spanIn_eq_spanIn_image_of_unit_mul {R : Subalgebra k K} {T : Set K} (f : K → K)
    (h : ∀ t ∈ T, ∃ u, IsUnitIn R u ∧ t = u * f t) : spanIn R T = spanIn R (f '' T) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro t ht
    obtain ⟨u, hu, ht'⟩ := h t ht
    have := Submodule.smul_mem (Submodule.span R (f '' T)) (⟨u, hu.1⟩ : R)
      (Submodule.subset_span ⟨t, ht, rfl⟩)
    rw [Subalgebra.smul_def] at this
    rw [SetLike.mem_coe, ht']
    exact this
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, ht'⟩ := h t ht
    have e : f t = u⁻¹ * t := (eq_inv_mul_iff_mul_eq₀ hu.2.1).2 ht'.symm
    have := Submodule.smul_mem (Submodule.span R T) (⟨u⁻¹, hu.2.2⟩ : R) (Submodule.subset_span ht)
    rw [Subalgebra.smul_def] at this
    rw [SetLike.mem_coe, e]
    exact this

def consSeq {α : Type*} (a₀ : α) (f : ℕ → α) : ℕ → α
  | 0 => a₀
  | (i + 1) => f i

@[simp] theorem consSeq_zero {α : Type*} (a₀ : α) (f : ℕ → α) : consSeq a₀ f 0 = a₀ := rfl
@[simp] theorem consSeq_succ {α : Type*} (a₀ : α) (f : ℕ → α) (i : ℕ) : consSeq a₀ f (i + 1) = f i := rfl

theorem list_getD_mem_of_forall_mem {α : Type*} {l : List α} {T : Set α} {d : α} (hl : ∀ x ∈ l, x ∈ T) (hd : d ∈ T) (i : ℕ) :
    l.getD i d ∈ T := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hd

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence
