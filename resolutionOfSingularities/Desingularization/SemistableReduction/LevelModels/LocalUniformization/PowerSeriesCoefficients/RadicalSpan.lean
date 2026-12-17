import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationDominance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {I : Set K} : span R I ⊆ span S I := by
  intro x hx
  change x ∈ Submodule.span R I at hx
  change x ∈ Submodule.span S I
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S I).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S I).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [e]
    exact (Submodule.span S I).smul_mem _ hx

theorem span_subset_of_subset {S : Subalgebra vk.integer K} {I : Set K} (h : I ⊆ S) : span S I ⊆ S := by
  intro x hx
  change x ∈ Submodule.span S I at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact S.mul_mem r.2 hx

theorem mem_radical_iff {S : Subalgebra vk.integer K} {I : Set K} (z : K) (hz : z ∈ S) :
    z ∈ radical S I ↔ (⟨z, hz⟩ : S) ∈ Ideal.radical ((Submodule.span S I).comap (Algebra.linearMap S K) : Ideal S) := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, Submodule.mem_comap.mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hz, n, Submodule.mem_comap.mp hn⟩

theorem span_radical_subset {S : Subalgebra vk.integer K} {I : Set K} : span S (radical S I) ⊆ radical S I := by
  intro x hx
  change x ∈ Submodule.span S (radical S I) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (mem_radical_iff 0 S.zero_mem).mpr (Ideal.radical _).zero_mem
  | add x y _ _ hx hy =>
    exact (mem_radical_iff (x + y) (S.add_mem hx.1 hy.1)).mpr
      ((Ideal.radical _).add_mem ((mem_radical_iff x hx.1).mp hx) ((mem_radical_iff y hy.1).mp hy))
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact (mem_radical_iff _ (S.mul_mem r.2 hx.1)).mpr
      ((Ideal.radical _).mul_mem_left r ((mem_radical_iff x hx.1).mp hx))

theorem subset_radical {S : Subalgebra vk.integer K} {I : Set K} (h : I ⊆ S) : I ⊆ radical S I := fun x hx =>
  ⟨h hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩

theorem radical_subset_radical_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {I I' : Set K} (hI : span S I ⊆ span S I') :
    radical R I ⊆ radical S I' := by
  rintro x ⟨hx, n, hn⟩
  exact ⟨h hx, n, hI (span_subset_span_of_le h hn)⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
