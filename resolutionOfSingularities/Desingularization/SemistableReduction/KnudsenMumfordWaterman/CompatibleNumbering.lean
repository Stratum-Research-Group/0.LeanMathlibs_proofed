import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem mem_nonzeroLatticePoints_of_mem_points {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} {s : WeightedPointConfig n r} (hs : s.IsAdapted X) (i : Fin n) :
    ∀ a ∈ s.A i, a ∈ X.nonzeroLatticePoints i := by
  intro a ha
  refine ⟨(hs.mem i a ha).1, (hs.mem i a ha).2.1, fun h0 => ?_⟩
  have h := (hs.mem i a ha).2.2
  rw [h0, map_zero] at h
  have : (1 : ℚ) ≤ s.c := by exact_mod_cast hs.cpos
  linarith

theorem existsCompatibleNumbering : ExistsCompatibleNumbering := by
  classical
  intro n r X s hX hs
  obtain ⟨H, home, hinj, hcomp, _⟩ := hX.home
  have hpts := mem_nonzeroLatticePoints_of_mem_points hs
  let Hs : Finset H := Finset.univ.biUnion (fun i => (s.A i).image (home i))
  have hmem : ∀ i, ∀ a ∈ s.A i, home i a ∈ Hs := fun i a ha =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩
  let f : H → ℕ := fun h => if hh : h ∈ Hs then (Hs.equivFin ⟨h, hh⟩ : ℕ) + 1 else 0
  refine ⟨Hs.card, fun i a => f (home i a), ?_, ?_, ?_⟩
  · intro i a ha
    have hh := hmem i a ha
    simp only [f, dif_pos hh]
    exact ⟨by omega, Nat.succ_le_of_lt (Hs.equivFin ⟨_, hh⟩).isLt⟩
  · intro i a ha b hb hab
    have ha' := hmem i a ha
    have hb' := hmem i b hb
    simp only [f, dif_pos ha', dif_pos hb'] at hab
    have := Hs.equivFin.injective (a₁ := ⟨_, ha'⟩) (a₂ := ⟨_, hb'⟩) (Fin.ext (by omega))
    exact hinj i (hpts i a ha) (hpts i b hb) (congrArg Subtype.val this)
  · intro j i hji a ha
    show f (home i (X.g j i a)) = f (home j a)
    rw [hcomp j i hji a (hpts j a ha)]

end Desingularization.SemistableReduction.RationalConeComplexes
