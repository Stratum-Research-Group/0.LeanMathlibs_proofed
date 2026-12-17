import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace PrimeFactorization

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def IsPrimeElementIn (R : Subalgebra k K) (y : K) : Prop :=
  y ∈ R ∧ y ≠ 0 ∧ ∀ a ∈ R, ∀ b ∈ R, (∃ c ∈ R, a * b = c * y) → (∃ c ∈ R, a = c * y) ∨ (∃ c ∈ R, b = c * y)

theorem exists_eq_unit_mul_sublist_prod_of_dvd {R : Subalgebra k K} {ι : Type*} (f : ι → K) (hf : ∀ i, f i ∈ R) :
    ∀ L : List ι, (∀ i ∈ L, IsUnitIn R (f i) ∨ IsPrimeElementIn R (f i)) → ∀ d ∈ R, d ≠ 0 → ∀ r ∈ R,
      r * d = (L.map f).prod → ∃ u, IsUnitIn R u ∧ ∃ L' : List ι, (∀ i ∈ L', i ∈ L) ∧ d = u * (L'.map f).prod := by
  have hmem : ∀ L : List ι, (L.map f).prod ∈ R := fun L =>
    list_prod_mem (fun y hy => by obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy; exact hf i')
  intro L
  induction L with
  | nil =>
    intro _ d hd hd0 r hr h
    simp only [List.map_nil, List.prod_nil] at h
    have e : r = d⁻¹ := (mul_eq_one_iff_eq_inv₀ hd0).1 h
    exact ⟨d, ⟨hd, hd0, e ▸ hr⟩, [], by simp, by simp⟩
  | cons i L ih =>
    intro hL d hd hd0 r hr h
    rw [List.map_cons, List.prod_cons] at h
    have hL' : ∀ i' ∈ L, IsUnitIn R (f i') ∨ IsPrimeElementIn R (f i') := fun i' hi' => hL i' (by simp [hi'])
    have sub : ∀ L' : List ι, (∀ i' ∈ L', i' ∈ L) → ∀ i' ∈ L', i' ∈ i :: L :=
      fun L' h i' hi' => by simp [h i' hi']
    rcases hL i (by simp) with hU | hP
    · have e : (r * (f i)⁻¹) * d = (L.map f).prod := by
        rw [mul_comm r, mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
      obtain ⟨u, hu, L', hL'', hdu⟩ := ih hL' d hd hd0 _ (R.mul_mem hr hU.2.2) e
      exact ⟨u, hu, L', sub L' hL'', hdu⟩
    · obtain ⟨-, hf0, hpr⟩ := hP
      rcases hpr r hr d hd ⟨(L.map f).prod, hmem L, by rw [h, mul_comm]⟩ with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · have e : c * d = (L.map f).prod := by
          apply mul_left_cancel₀ hf0; rw [← h]; ring
        obtain ⟨u, hu, L', hL'', hdu⟩ := ih hL' d hd hd0 c hc e
        exact ⟨u, hu, L', sub L' hL'', hdu⟩
      · have hc0 : c ≠ 0 := by rintro rfl; exact hd0 (zero_mul _)
        have e : r * c = (L.map f).prod := by
          apply mul_left_cancel₀ hf0; rw [← h]; ring
        obtain ⟨u, hu, L', hL'', hcu⟩ := ih hL' c hc hc0 r hr e
        refine ⟨u, hu, i :: L', ?_, ?_⟩
        · intro i' hi'
          rcases List.mem_cons.1 hi' with rfl | h'
          · simp
          · simp [hL'' i' h']
        · rw [hcu, List.map_cons, List.prod_cons]; ring

end

end PrimeFactorization

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
