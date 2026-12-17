import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open Polynomial
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isIntegral_mul_of_coeff_mul_mem {D E : Subalgebra k L} (hDE : D ≤ E) {x s : L} (hsD : s ∈ D) (p : E[X]) (hpm : p.Monic)
    (hp : p.eval₂ (algebraMap E L) x = 0) (hc : ∀ i < p.natDegree, s * ((p.coeff i : E) : L) ∈ D) :
    IsIntegral D (s * x) := by
  let sE : E := ⟨s, hDE hsD⟩
  have hqm : (p.scaleRoots sE).Monic := (monic_scaleRoots_iff sE).2 hpm
  have hqc : ∀ i, (((p.scaleRoots sE).coeff i : E) : L) ∈ D := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hm, pow_succ]
      show ((p.coeff i : E) : L) * (s ^ m * s) ∈ D
      rw [show ((p.coeff i : E) : L) * (s ^ m * s) = s ^ m * (s * ((p.coeff i : E) : L)) by ring]
      exact D.mul_mem (D.pow_mem hsD m) (hc i h)
    · subst h; rw [hpm.coeff_natDegree, tsub_self, pow_zero, one_mul]; exact D.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact D.zero_mem
  have hl : p.scaleRoots sE ∈ lifts (Subalgebra.inclusion hDE).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hqc i⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hl hqm
  refine ⟨q', hq'm, ?_⟩
  have h0 : (p.scaleRoots sE).eval₂ (algebraMap E L) (algebraMap E L sE * x) = 0 :=
    scaleRoots_eval₂_eq_zero _ hp
  rw [← hq'map, eval₂_map] at h0
  exact h0

theorem exists_mul_mem_normalization_of_exists_mul_mem {D E : Subalgebra k L} (hDE : D ≤ E) (P : L → Prop) (hP1 : P 1)
    (hPm : ∀ a b, P a → P b → P (a * b)) (hPD : ∀ a, P a → a ∈ D) (hE : ∀ y ∈ E, ∃ d, P d ∧ d * y ∈ D) :
    ∀ x ∈ normalization E, ∃ d, P d ∧ d * x ∈ normalization D := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, hpm, hp⟩ := hx
    have hc : ∀ i, ∃ d, P d ∧ d * ((p.coeff i : E) : L) ∈ D := fun i => hE _ (p.coeff i).2
    choose d hdP hdD using hc
    have hsP : ∀ n, P (∏ i ∈ Finset.range n, d i) := by
      intro n; induction n with
      | zero => simpa using hP1
      | succ n ih => rw [Finset.prod_range_succ]; exact hPm _ _ ih (hdP n)
    have hsc : ∀ i < p.natDegree, (∏ j ∈ Finset.range p.natDegree, d j) * ((p.coeff i : E) : L) ∈ D := by
      intro i hi
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi), mul_assoc]
      exact D.mul_mem (D.prod_mem fun j _ => hPD _ (hdP j)) (hdD i)
    exact ⟨_, hsP _, Algebra.subset_adjoin (isIntegral_mul_of_coeff_mul_mem hDE (hPD _ (hsP _)) p hpm hp hsc)⟩
  | algebraMap r => exact ⟨1, hP1, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, hx⟩ := hx
    obtain ⟨d₂, h₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hPm _ _ h₁ h₂, ?_⟩
    have : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (le_normalization _ (hPD _ h₂)) hx)
      (Subalgebra.mul_mem _ (le_normalization _ (hPD _ h₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, hx⟩ := hx
    obtain ⟨d₂, h₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hPm _ _ h₁ h₂, ?_⟩
    have : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

theorem mem_spanIn_singleton_iff {R : Subalgebra k L} {a x : L} : x ∈ spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h : x ∈ Submodule.span R {a})
    exact ⟨r, r.2, hr.symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact (Submodule.mem_span_singleton.2 ⟨⟨r, hr⟩, rfl⟩ : r * a ∈ Submodule.span R {a})

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
