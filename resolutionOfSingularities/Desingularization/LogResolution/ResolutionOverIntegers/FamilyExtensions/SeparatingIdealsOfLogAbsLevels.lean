import Desingularization.CubePatching.CollarCutoff
namespace Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions
variable {G : Desingularization.Patching.UniformizationData}

theorem exists_qIdeal_separating_logAbs_levels {i} (ψ : G.QFunction i) (J : G.LogFunctionIndex i) {f₁ f₂ : ℝ} (h : f₁ < f₂) :
    ∃ I : G.LogFunctionIndex i, ∀ (s : G.Str i), (∀ u ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s ψ, ψ.logAbs u < f₁ → u ∈ G.See s I) ∧
      ∀ u ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s ψ, u ∈ G.See s I → f₂ < ψ.logAbs u → u ∈ G.See s J := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  obtain ⟨M, hM⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_bound_logAbs (Desingularization.Patching.UniformizationData.SeenByAllFunctions.qFunOfIdeal J)
  obtain ⟨M', hM'⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_bound_logAbs ψ
  simp only [Desingularization.Patching.UniformizationData.SeenByAllFunctions.logAbs_qFunOfIdeal] at hM
  obtain ⟨c, hc⟩ := exists_rat_gt (max (M / (f₂ - r)) 0)
  have c0 : (0:ℝ) < c := (le_max_right _ _).trans_lt hc
  have c1 : M < c * (f₂ - r) := by
    rw [← div_lt_iff₀ (by linarith)]; exact (le_max_left _ _).trans_lt hc
  obtain ⟨k, hk1, hk2⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_const_isSeenByAllFunction (G := G) i r
  let φ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.powQFun (Desingularization.Patching.UniformizationData.SeenByAllFunctions.divQFun ψ k) ⟨c, by exact_mod_cast c0⟩
  have e : ∀ u, G.lg φ.num u - G.lg φ.den u = c * (ψ.logAbs u - r) := fun u => by
    have := Desingularization.Patching.UniformizationData.SeenByAllFunctions.logAbs_powQFun (Desingularization.Patching.UniformizationData.SeenByAllFunctions.divQFun ψ k) ⟨c, by exact_mod_cast c0⟩ u
    rw [Desingularization.Patching.UniformizationData.SeenByAllFunctions.logAbs_divQFun, hk2] at this; exact this
  refine ⟨G.sup (G.mul J φ.num) φ.den, fun s => ⟨fun u hu h' => ?_, fun u hψu hu h' => ?_⟩⟩
  · have hden : u ∈ G.See s φ.den := by
      show u ∈ G.See s (G.pow (G.mul ψ.den k.num) _)
      rw [G.see_pow, G.see_mul]
      exact ⟨hu.2, hk1.1 s (G.see_sub _ _ hu.2)⟩
    refine G.see_loc s ψ.num ψ.den φ.den _ (-M') f₁ u hu.1 hu.2 (hM' u).1 h' ?_ hden
    intro u' _ h3
    have h3' : ψ.logAbs u' < f₁ := h3
    rw [G.lg_sup, G.lg_mul, max_eq_right]
    have := e u'
    have := G.lg_nonpos J u'
    nlinarith
  · have hu1 := G.see_sub s _ hu
    have : u ∈ G.See s (G.mul J φ.num) := by
      refine G.see_loc s ψ.num ψ.den _ _ f₂ M' u hψu.1 hψu.2 h' (hM' u).2 ?_ hu
      intro u' h3 _
      have h3' : f₂ < ψ.logAbs u' := h3
      rw [G.lg_sup, max_eq_left]
      rw [G.lg_mul]
      have := e u'
      have := (hM u').1
      nlinarith
    rw [G.see_mul] at this
    exact this.1

end Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
