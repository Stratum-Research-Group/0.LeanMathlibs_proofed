import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumBaseChangePoint
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_monomials_levelStratum_of_mem_monomials (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {m : L.FormField}
    (hm : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R)) : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (levelStratum L R) := by
  obtain ⟨hmR, hm0, hrad⟩ := hm
  have hpR : L.uniformizerForm ∈ L.restrictSubalgebra R := by
    have := hrad (Submodule.subset_span rfl : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {L.uniformizerForm})
    exact this.1
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span rfl : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {L.uniformizerForm})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨restrictSubalgebra_le_levelStratum L R hmR, hm0, fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨?_, n, ?_⟩
  · rw [Subalgebra.smul_def]
    exact (levelStratum L R).mul_mem b.2 (restrictSubalgebra_le_levelStratum L R hpR)
  · have e : (b • L.uniformizerForm) ^ n = (b ^ n * ⟨a, restrictSubalgebra_le_levelStratum L R a.2⟩ : levelStratum L R) • m := by
      have ha' : (a : L.FormField) * m = L.uniformizerForm ^ n := ha
      show ((b : L.FormField) * L.uniformizerForm) ^ n = ((b : L.FormField) ^ n * (a : L.FormField)) * m
      rw [mul_pow, ← ha', mul_assoc]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem mul_mem_span_nonunits_monomials_of_mem_levelStratumIdeal (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {a : L.restrictSubalgebra R}
    (ha : a ∈ levelStratumIdeal L R) : ∀ c ∈ levelStratum L R, c * (a : L.FormField) ∈
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (levelStratum L R) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (levelStratum L R)) := by
  induction ha using Submodule.span_induction with
  | mem m hm =>
    intro c hc
    have : c * (m : L.FormField) = (⟨c, hc⟩ : levelStratum L R) • (m : L.FormField) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨mem_nonunitsIn_levelStratum_of_mem_levelStratumIdeal L hLevelStratumIdealIsPrime (Ideal.subset_span hm), mem_monomials_levelStratum_of_mem_monomials L R hm.1⟩)
  | zero =>
    intro c hc
    rw [ZeroMemClass.coe_zero, mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro c hc
    rw [AddMemClass.coe_add, mul_add]
    exact Submodule.add_mem _ (hx c hc) (hy c hc)
  | smul r x _ hx =>
    intro c hc
    have e : c * ((r • x : L.restrictSubalgebra R) : L.FormField) = (c * r) * x := by
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    rw [e]
    exact hx _ ((levelStratum L R).mul_mem hc (restrictSubalgebra_le_levelStratum L R r.2))

theorem nonunitsIn_levelStratum_subset_radical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) ⊆
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical (levelStratum L R) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (levelStratum L R)) := by
  intro y hy
  obtain ⟨a, s, ha, hs, rfl⟩ := exists_eq_div_of_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime hy
  refine ⟨hy.1, 1, ?_⟩
  rw [pow_one, div_eq_mul_inv, mul_comm]
  exact mul_mem_span_nonunits_monomials_of_mem_levelStratumIdeal L hLevelStratumIdealIsPrime ha _ (inv_mem_levelStratum L R hs)

theorem stratumDescends_of_hasLogCoordinates (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates L.uniformizerIdeal (levelStratum L R)) : StratumDescends L R := by
  obtain ⟨hspec, hunits⟩ := units_stratum_restrictSubalgebra L R hLevelStratumIdealIsPrime
  have heq := stratum_eq_baseChangePoint_levelStratum hLv L hV hP hLevelStratumIdealIsPrime hOM hI
  obtain ⟨-, hdn, hvert, -⟩ := extendedMaxIdeal_levelStratum_isMaximal hLv L hV hLevelStratumIdealIsPrime
  exact ⟨levelStratum L R, hspec, ⟨hG, nonunitsIn_levelStratum_subset_radical L hLevelStratumIdealIsPrime⟩, hunits, heq, by rw [heq]; exact hdn,
    by rw [heq]; exact hvert⟩

end
end Desingularization.SemistableReduction.LevelIdeals
