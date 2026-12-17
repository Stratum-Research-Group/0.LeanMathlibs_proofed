import Desingularization.CubePatching.SeenByAllFunctions

namespace Desingularization.Patching.UniformizationData
open Set Desingularization.Patching.UniformizationData.SeenByAllFunctions

theorem hasBumpFunctions (G : UniformizationData) : G.ExistsBumpFunction := by
  intro w N hN hw
  have key : ∀ w' : (Nᶜ : Set (G.L 0)), ∃ φ : G.QFunction 0, 0 < φ.logAbs w ∧ φ.logAbs w'.1 < 0 := by
    rintro ⟨w', hw'⟩
    have hne : ¬ ∀ J : G.LogFunctionIndex 0, G.lg J w' = G.lg J w := fun h => hw' (hw h)
    obtain ⟨J, hJ⟩ := not_forall.1 hne
    rcases lt_or_gt_of_ne hJ with h | h
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_const_isSeenByAllFunction (G := G) 0 r
      refine ⟨divQFun (qFunOfIdeal J) c, ?_, ?_⟩
      · rw [logAbs_divQFun, logAbs_qFunOfIdeal, hc]
        linarith
      · rw [logAbs_divQFun, logAbs_qFunOfIdeal, hc]
        linarith
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
      obtain ⟨c, -, hc⟩ := exists_const_isSeenByAllFunction (G := G) 0 r
      refine ⟨divQFun c (qFunOfIdeal J), ?_, ?_⟩
      · rw [logAbs_divQFun, logAbs_qFunOfIdeal, hc]
        linarith
      · rw [logAbs_divQFun, logAbs_qFunOfIdeal, hc]
        linarith
  choose φ h1 h2 using key
  obtain ⟨S, hS⟩ := hN.isClosed_compl.isCompact.elim_finite_subcover
    (fun w' => {x | (φ w').logAbs x < 0}) (fun w' => isOpen_lt (continuous_logAbs _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, h2 _⟩)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨qFunOfIdeal (G.pi 0), fun w' _ => by rw [logAbs_qFunOfIdeal, G.lg_pi]; norm_num, fun w' _ => ?_⟩
    by_contra h
    simpa using hS h
  · obtain ⟨ψ, -, hψ⟩ := exists_min_isSeenByAllFunction φ S hne
    refine ⟨divQFun (qFunOfIdeal (G.one 0)) ψ, fun w' h => ?_, fun w' h => ?_⟩
    · rw [logAbs_eq_of_mem_levelClass _ h, logAbs_divQFun, logAbs_qFunOfIdeal, G.lg_one]
      obtain ⟨l, -, e⟩ := (hψ w).2
      have hl := h1 l
      linarith
    · by_contra h'
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS h')
      rw [logAbs_divQFun, logAbs_qFunOfIdeal, G.lg_one] at h
      have hm := (hψ w').1 l hl
      have e' : (φ l).logAbs w' < 0 := e
      linarith

end Desingularization.Patching.UniformizationData
