import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeenByAllStructures

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
open Set Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes

theorem bumpFunctionsExist (G : ValuationSpaceTower) : G.BumpFunctionsExist := by
  intro w N hN hw
  have key : ∀ w' : (Nᶜ : Set (G.L 0)), ∃ φ : G.QFunction 0, 0 < φ.logAbs w ∧ φ.logAbs w'.1 < 0 := by
    rintro ⟨w', hw'⟩
    have hne : ¬ ∀ J : G.LogFunctionIndex 0, G.lg J w' = G.lg J w := fun h => hw' (hw h)
    obtain ⟨J, hJ⟩ := not_forall.1 hne
    rcases lt_or_gt_of_ne hJ with h | h
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_logAbs_eq_const (G := G) 0 r
      refine ⟨quotientDiv (quotientOfIdeal J) c, ?_, ?_⟩
      · rw [logAbs_quotientDiv, logAbs_quotientOfIdeal, hc]
        linarith
      · rw [logAbs_quotientDiv, logAbs_quotientOfIdeal, hc]
        linarith
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_logAbs_eq_const (G := G) 0 r
      refine ⟨quotientDiv c (quotientOfIdeal J), ?_, ?_⟩
      · rw [logAbs_quotientDiv, logAbs_quotientOfIdeal, hc]
        linarith
      · rw [logAbs_quotientDiv, logAbs_quotientOfIdeal, hc]
        linarith
  choose φ h1 h2 using key
  obtain ⟨S, hS⟩ := hN.isClosed_compl.isCompact.elim_finite_subcover
    (fun w' => {x | (φ w').logAbs x < 0}) (fun w' => isOpen_lt (continuous_logAbs _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, h2 _⟩)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨quotientOfIdeal (G.pi 0), fun w' _ => ?_, fun w' _ => ?_⟩
    · rw [logAbs_quotientOfIdeal, G.lg_pi]
      norm_num
    · by_contra h
      simpa using hS h
  · obtain ⟨ψ, -, hψ⟩ := exists_logAbs_eq_finset_min φ S hne
    refine ⟨quotientDiv (quotientOfIdeal (G.one 0)) ψ, fun w' h => ?_, fun w' h => ?_⟩
    · rw [logAbs_eq_of_mem_levelClass _ h, logAbs_quotientDiv, logAbs_quotientOfIdeal, G.lg_one]
      obtain ⟨l, -, e⟩ := (hψ w).2
      have hl := h1 l
      linarith
    · by_contra h'
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS h')
      rw [logAbs_quotientDiv, logAbs_quotientOfIdeal, G.lg_one] at h
      have hm := (hψ w').1 l hl
      have e' : (φ l).logAbs w' < 0 := e
      linarith

end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
