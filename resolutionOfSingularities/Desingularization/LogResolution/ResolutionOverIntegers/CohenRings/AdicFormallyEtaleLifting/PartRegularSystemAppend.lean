import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemOfSpan

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem isPartRegularSystemOfParameters_append_comm {R : Type*} [CommRing R] [IsLocalRing R] {n k : ℕ} (a : Fin n → R)
    (b : Fin k → R) (h : IsPartRegularSystemOfParameters (Fin.append a b)) : IsPartRegularSystemOfParameters (Fin.append b a) := by
  refine ⟨fun i => ?_, fun c hc i => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h.1 (Fin.natAdd n j)
    · simpa using h.1 (Fin.castAdd k j)
  · have key := h.2 (Fin.append (fun j => c (Fin.natAdd k j)) (fun j => c (Fin.castAdd n j)))
      (by
        rw [Fin.sum_univ_add]
        rw [Fin.sum_univ_add] at hc
        simp only [Fin.append_left, Fin.append_right] at hc ⊢
        rw [add_comm]
        exact hc)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using key (Fin.natAdd n j)
    · simpa using key (Fin.castAdd k j)

theorem regularQuotientOfRegularQuotientAppend : RegularQuotientOfRegularQuotientAppend.{u} := by
  intro B _ _ r h X f hX hf hreg hdim
  have ham : ∀ i, Fin.append X f i ∈ maximalIdeal B := fun i =>
    Fin.addCases (fun j => by simpa using hX j) (fun j => by simpa using hf j) i
  have hXf : IsPartRegularSystemOfParameters (Fin.append X f) := partRegularSystemOfRegularQuotient B (r + h) _ ham hreg hdim
  have hfX : IsPartRegularSystemOfParameters (Fin.append f X) := isPartRegularSystemOfParameters_append_comm X f hXf
  obtain ⟨hregf, hdimf⟩ := regularQuotientOfPartRegularSystem B h f (isPartRegularSystemOfParameters_of_append_left f X hfX)
  exact ⟨hregf, hdimf, partRegularSystemQuotientOfAppend B h r f X hfX⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
