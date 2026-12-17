import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorChartComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorChartPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R₁ R : Subalgebra k K} (h : R₁ ≤ R) (S : Set K) : spanIn R (spanIn R₁ S) = spanIn R S := by
  apply Set.Subset.antisymm
  · show (Submodule.span R (spanIn R₁ S) : Set K) ⊆ Submodule.span R S
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span R₁ S := hx
    clear hx
    show x ∈ Submodule.span R S
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y w _ _ hy hw => exact Submodule.add_mem _ hy hw
    | smul a y _ hy =>
      have : a • y = (⟨a, h a.2⟩ : R) • y := rfl
      rw [this]; exact Submodule.smul_mem _ _ hy
  · show (Submodule.span R S : Set K) ⊆ Submodule.span R (spanIn R₁ S)
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_singleton_eq_of_mem {R : Subalgebra k K} {a b : K} (h1 : a ∈ spanIn R {b}) (h2 : b ∈ spanIn R {a}) :
    spanIn R {a} = spanIn R {b} := by
  show (Submodule.span R {a} : Set K) = Submodule.span R {b}
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h2

theorem mem_spanIn_self {R : Subalgebra k K} (a : K) : a ∈ spanIn R {a} := Submodule.subset_span rfl

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isLocalSubalgebra_comapBase {R : Subalgebra k K'} (h : IsLocalSubalgebra R) : IsLocalSubalgebra (comapBase (K := K) R) := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (RadiusTorsor.isUnitIn_comapBase_iff.2 h1)
  · right; apply RadiusTorsor.isUnitIn_comapBase_iff.2; rw [map_sub, map_one]; exact h1

end

end RadiusTorsorChartPoint
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
