import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumBaseChangeLocalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_monomials_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {m : L.formField}
    (hm : m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R)) : m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
  obtain ⟨hmR, hm0, hrad⟩ := hm
  have hpR : L.formUniformizer ∈ L.comapSubalgebra R := by
    have := hrad (Submodule.subset_span rfl : L.formUniformizer ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {L.formUniformizer}); exact this.1
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span rfl : L.formUniformizer ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {L.formUniformizer})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R hmR, hm0, fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨?_, n, ?_⟩
  · rw [Subalgebra.smul_def]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R).mul_mem b.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R hpR)
  · have e : (b • L.formUniformizer) ^ n = (b ^ n * ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R a.2⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) • m := by
      have ha' : (a : L.formField) * m = L.formUniformizer ^ n := ha
      show ((b : L.formField) * L.formUniformizer) ^ n = ((b : L.formField) ^ n * (a : L.formField)) * m
      rw [mul_pow, ← ha', mul_assoc]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem mul_mem_spanIn_nonUnits_inter_monomials (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {a : L.comapSubalgebra R}
    (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) : ∀ c ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R, c * (a : L.formField) ∈
      Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) (Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) := by
  induction ha using Submodule.span_induction with
  | mem m hm =>
    intro c hc
    have : c * (m : L.formField) = (⟨c, hc⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) • (m : L.formField) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime (Ideal.subset_span hm), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_monomials_levelStratumLocalization L R hm.1⟩)
  | zero => intro c hc; rw [ZeroMemClass.coe_zero, mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro c hc; rw [AddMemClass.coe_add, mul_add]; exact Submodule.add_mem _ (hx c hc) (hy c hc)
  | smul r x _ hx =>
    intro c hc
    have e : c * ((r • x : L.comapSubalgebra R) : L.formField) = (c * r) * x := by
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    rw [e]; exact hx _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R).mul_mem hc (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R r.2))

theorem nonUnits_subset_radical_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) :
    Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) ⊆
      Desingularization.LogRegularModels.radical (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) (Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) := by
  intro y hy
  obtain ⟨a, s, ha, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime hy
  refine ⟨hy.1, 1, ?_⟩
  rw [pow_one, div_eq_mul_inv, mul_comm]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_spanIn_nonUnits_inter_monomials L hLevelStratumIdealPrime ha _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_levelStratumLocalization L R hs)

theorem stratumDescends_of_isLogRegular (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    (hG : Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescends L R := by
  obtain ⟨hspec, hunits⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_stratum_iff L R hLevelStratumIdealPrime
  have heq := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum_eq_baseChangeLocalization L hV hP hLevelStratumIdealPrime hOM hI
  obtain ⟨-, hdn, hvert, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedMaximalIdeal_levelStratumLocalization_isMaximal L hV hLevelStratumIdealPrime
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R, hspec, ⟨hG, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonUnits_subset_radical_levelStratumLocalization L hLevelStratumIdealPrime⟩, hunits, heq, by rw [heq]; exact hdn,
    by rw [heq]; exact hvert⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
