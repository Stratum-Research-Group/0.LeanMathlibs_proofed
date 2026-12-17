import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AlgebraicallyIndependentPolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_mul_spanIn_eq_spanIn_mul {R : Subalgebra k K} (S₁ S₂ : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S₁, ∃ b ∈ spanIn R S₂, f = a * b} =
      spanIn R {f | ∃ a ∈ S₁, ∃ b ∈ S₂, f = a * b} := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h : a * b ∈ Submodule.span R S₁ * Submodule.span R S₂ := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · refine fun x hx => Submodule.span_mono ?_ hx
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, Submodule.subset_span ha, b, Submodule.subset_span hb, rfl⟩

theorem spanIn_union_image_mul_spanIn {R : Subalgebra k K} (S T : Set K) (c : K) :
    spanIn R (S ∪ (fun f => f * c) '' spanIn R T) = spanIn R (S ∪ (fun f => f * c) '' T) := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ (h | ⟨y, hy, rfl⟩)
    · exact Submodule.subset_span (Or.inl h)
    · have h : y * c ∈ Submodule.span R T * Submodule.span R {c} :=
        Submodule.mul_mem_mul hy (Submodule.subset_span rfl)
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [Set.mem_singleton_iff.1 hb]
      exact Or.inr ⟨a, ha, rfl⟩
  · refine fun x hx => Submodule.span_mono ?_ hx
    rintro _ (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, Submodule.subset_span hy, rfl⟩

theorem isHomogeneous_mul {j : ℕ} {G : TorusGrading k K j} {f g : K} (hf : IsHomogeneous G f) (hg : IsHomogeneous G g) : IsHomogeneous G (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, G.mul a b f g ha hb⟩

theorem isHomogeneous_pow {j : ℕ} {G : TorusGrading k K j} {f : K} (hf : IsHomogeneous G f) (n : ℕ) : IsHomogeneous G (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨0, G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih hf

theorem isHomogeneous_prod {j : ℕ} {G : TorusGrading k K j} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨0, G.one⟩
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact isHomogeneous_mul (hf i) ih
end

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

theorem isHomogeneous_polynomialChart (hG : GradingProperties k) [FaithfulSMul k L] {j : ℕ} {G : TorusGrading k L j} (h0 : ∀ f : K, algebraMap K L f ∈ G.pc 0)
    (P : Subalgebra k K) {n : ℕ} (w : Fin n → L) (hw : ∀ i, IsHomogeneous G (w i)) : G.IsHomogeneous (polynomialChart P w) := by
  refine hG.adjoin ?_ (by rintro _ ⟨i, rfl⟩; exact hw i)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hx
  exact Submodule.mem_iSup_of_mem 0 ⟨h0 f, ⟨f, hf, rfl⟩⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
