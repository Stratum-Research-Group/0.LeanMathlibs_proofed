import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.UniversallySeenFunctions
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci

theorem bumpFunctionsExist (G : ValuationSpaceTower) : G.BumpFunctionsExist := by
  intro w N hN hw
  have key : ∀ w' : (Nᶜ : Set (G.L 0)), ∃ φ : G.QFunction 0, 0 < φ.log w ∧ φ.log w'.1 < 0 := by
    rintro ⟨w', hw'⟩
    have hne : ¬ ∀ J : G.LogFunctionIndex 0, G.lg J w' = G.lg J w := fun h => hw' (hw h)
    obtain ⟨J, hJ⟩ := not_forall.1 hne
    rcases lt_or_gt_of_ne hJ with h | h
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_const_isUniversallySeenFraction (G := G) 0 r
      exact ⟨divFraction (ofIdeal J) c, by rw [log_divFraction, log_ofIdeal, hc]; linarith,
        by rw [log_divFraction, log_ofIdeal, hc]; linarith⟩
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_const_isUniversallySeenFraction (G := G) 0 r
      exact ⟨divFraction c (ofIdeal J), by rw [log_divFraction, log_ofIdeal, hc]; linarith,
        by rw [log_divFraction, log_ofIdeal, hc]; linarith⟩
  choose φ h1 h2 using key
  obtain ⟨S, hS⟩ := hN.isClosed_compl.isCompact.elim_finite_subcover
    (fun w' => {x | (φ w').log x < 0}) (fun w' => isOpen_lt (continuous_log _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, h2 _⟩)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨ofIdeal (G.pi 0), fun w' _ => by rw [log_ofIdeal, G.lg_pi]; norm_num, fun w' _ => ?_⟩
    by_contra h
    simpa using hS h
  · obtain ⟨ψ, -, hψ⟩ := exists_finset_min φ S hne
    refine ⟨divFraction (ofIdeal (G.one 0)) ψ, fun w' h => ?_, fun w' h => ?_⟩
    · rw [log_eq_of_mem_levelClass _ h, log_divFraction, log_ofIdeal, G.lg_one]
      obtain ⟨l, -, e⟩ := (hψ w).2
      have hl := h1 l
      linarith
    · by_contra h'
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS h')
      rw [log_divFraction, log_ofIdeal, G.lg_one] at h
      have hle := (hψ w').1 l hl
      have e' : (φ l).log w' < 0 := e
      linarith
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
