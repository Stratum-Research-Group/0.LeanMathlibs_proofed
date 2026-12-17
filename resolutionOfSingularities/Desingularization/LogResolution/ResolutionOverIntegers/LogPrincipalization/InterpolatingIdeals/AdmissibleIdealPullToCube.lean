import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOfOpenIsOpenToric
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace IdealOfSpan
variable {k : Type u} [CommRing k]

section
variable {K : Type u} [Field K] [Algebra k K]

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R := (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (x : R) : (x : K) ∈ radicalIn R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    show ((x ^ n : R) : K) ∈ Submodule.span R T
    have hn' : (x : K) ^ n ∈ Submodule.span R T := hn
    simpa using hn'
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have : ((x ^ n : R) : K) ∈ Submodule.span R T := hn
    show (x : K) ^ n ∈ Submodule.span R T
    simpa using this

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T := by
  intro x hx
  have hS : S ⊆ R := fun y hy => (h hy).1
  have memR : ∀ y, y ∈ Submodule.span R S → y ∈ R := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hS hy) R.zero_mem
      (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun r y _ hy => ?_) hy
    rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy
  have hxR : x ∈ R := memR x hx
  suffices hh : ∀ y (hy : y ∈ Submodule.span R S), ∀ hyR : y ∈ R, (⟨y, hyR⟩ : R) ∈ (idealOfSpan R T).radical by
    exact (mem_radicalIn_iff ⟨x, hxR⟩).2 (hh x hx hxR)
  intro y hy
  refine Submodule.span_induction (p := fun y _ => ∀ hyR : y ∈ R, (⟨y, hyR⟩ : R) ∈ (idealOfSpan R T).radical)
    (fun y hy hyR => (mem_radicalIn_iff ⟨y, hyR⟩).1 (h hy)) (fun _ => (idealOfSpan R T).radical.zero_mem)
    (fun a b ha hb iha ihb hab => ?_) (fun r a ha ih hra => ?_) hy
  · have haR : a ∈ R := memR a ha
    have hbR : b ∈ R := memR b hb
    have := (idealOfSpan R T).radical.add_mem (iha haR) (ihb hbR)
    exact this
  · have haR : a ∈ R := memR a ha
    have := (idealOfSpan R T).radical.mul_mem_left r (ih haR)
    convert this using 1
end

theorem algebraMap_mem_spanIn_image {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] {R : Subalgebra k K} {R' : Subalgebra k K'} (hRR : R ≤ comapBase (K := K) R') {S : Set K}
    {x : K} (hx : x ∈ spanIn R S) : algebraMap K K' x ∈ spanIn R' (algebraMap K K' '' S) := by
  refine Submodule.span_induction (p := fun y _ => algebraMap K K' y ∈ spanIn R' (algebraMap K K' '' S))
    (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩)
    (by rw [map_zero]; exact (Submodule.span R' (algebraMap K K' '' S)).zero_mem)
    (fun a b _ _ ha hb => by rw [map_add]; exact (Submodule.span R' _).add_mem ha hb)
    (fun r y _ hy => ?_) hx
  have hr : algebraMap K K' (r : K) ∈ R' := hRR r.2
  rw [show (r • y : K) = (r : K) * y from rfl, map_mul]
  have := (Submodule.span R' (algebraMap K K' '' S)).smul_mem (⟨_, hr⟩ : R') hy
  exact this
end IdealOfSpan

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
