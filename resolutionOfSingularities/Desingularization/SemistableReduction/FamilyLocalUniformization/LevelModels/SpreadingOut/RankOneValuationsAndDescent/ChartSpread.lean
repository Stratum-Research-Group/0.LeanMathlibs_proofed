import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranscendentalUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationUniformizerPower
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem one_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : (1 : L.formField) ∈ L.subfieldIntegers := ⟨1, L.E.one_mem, by simp, by simp⟩

theorem mul_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {x y : L.formField} (hx : x ∈ L.subfieldIntegers) (hy : y ∈ L.subfieldIntegers) : x * y ∈ L.subfieldIntegers := by
  obtain ⟨a, ha, ha1, ea⟩ := hx
  obtain ⟨b, hb, hb1, eb⟩ := hy
  exact ⟨a * b, L.E.mul_mem ha hb, by rw [map_mul]; exact mul_le_one' ha1 hb1, by rw [map_mul, map_mul, ea, eb]⟩

theorem mem_comapSubalgebra_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) {y : L.formField} (hy : y ∈ L.subfieldIntegers) : y ∈ L.comapSubalgebra A := by
  obtain ⟨a, -, ha1, ea⟩ := hy
  show L.incl y ∈ A
  rw [ea]
  exact A.algebraMap_mem (⟨a, ha1⟩ : g.vE.integer)

theorem formUniformizer_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ∈ L.subfieldIntegers := ⟨L.ϖ, L.mem, L.lt.le, L.embedding_formUniformizer_eq_uniformizer⟩

structure IsChartSpread (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (A' : Subalgebra kk L.formField) : Prop where
  fg : A'.FG
  fr : ∀ x : L.formField, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b
  loc : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

def levelUnitsSubmonoid (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A' : Subalgebra kk L.formField) : Submonoid A' where
  carrier := {u | u ≠ 0 ∧ (u : L.formField) ∈ L.subfieldIntegers ∧ (u : L.formField)⁻¹ ∈ L.subfieldIntegers}
  one_mem' := ⟨one_ne_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.one_mem_subfieldIntegers L, by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.one_mem_subfieldIntegers L⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_ne_zero ha.1 hb.1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mul_mem_subfieldIntegers L ha.2.1 hb.2.1, by
    show ((a : L.formField) * (b : L.formField))⁻¹ ∈ _
    rw [mul_inv]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mul_mem_subfieldIntegers L ha.2.2 hb.2.2⟩

theorem IsChartSpread.isLocalizationSubalgebra {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra A' (L.comapSubalgebra A) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A') where
  le := fun a ha => (h.loc a).2 ⟨a, ha, 1, A'.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.one_mem_subfieldIntegers L, by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.one_mem_subfieldIntegers L, by simp⟩
  ne := fun u hu => hu.1
  inv := fun u hu => (h.loc _).2 ⟨1, A'.one_mem, u, u.2, hu.2.1, hu.2.2, by simp⟩
  surj := fun x hx => by
    obtain ⟨a, ha, u, hu, h1, h2, rfl⟩ := (h.loc x).1 hx
    by_cases hu0 : u = 0
    · exact ⟨0, 1, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A').one_mem, by simp [hu0]⟩
    · exact ⟨⟨a, ha⟩, ⟨u, hu⟩, ⟨fun e => hu0 (congrArg Subtype.val e), h1, h2⟩, div_mul_cancel₀ a hu0⟩

theorem valuation_eq_of_embedding_eq_algebraMap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (v : Valuation L.formField ℝ≥0) (hO : ∀ y ∈ L.subfieldIntegers, v y ≤ 1) (hp : v L.formUniformizer = g.vE L.ϖ) :
    ∀ (y : L.formField) (x : g.Eb), x ∈ L.E → L.incl y = algebraMap g.Eb K x → v y = g.vE x := by
  have hϖ : g.vE L.ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 L.ne
  have hunit : ∀ (y : L.formField) (x : g.Eb), x ∈ L.E → g.vE x = 1 → L.incl y = algebraMap g.Eb K x → v y = 1 := by
    intro y x hx h1 e
    have hy : y ∈ L.subfieldIntegers := ⟨x, hx, h1.le, e⟩
    have hy' : y⁻¹ ∈ L.subfieldIntegers := ⟨x⁻¹, L.E.inv_mem hx, by rw [map_inv₀, h1, inv_one], by rw [map_inv₀, e, map_inv₀]⟩
    have a := hO y hy
    have b := hO _ hy'
    rw [map_inv₀] at b
    have hx0 : x ≠ 0 := fun e0 => by rw [e0, map_zero] at h1; exact zero_ne_one h1
    have hy0 : v y ≠ 0 := (Valuation.ne_zero_iff _).2 fun e0 => hx0 (by
      rw [e0, map_zero] at e; exact ((map_eq_zero (algebraMap g.Eb K)).1 e.symm))
    exact le_antisymm a ((inv_le_one₀ (pos_iff_ne_zero.2 hy0)).1 b)
  have hle : ∀ (y : L.formField) (x : g.Eb), x ∈ L.E → x ≠ 0 → g.vE x ≤ 1 → L.incl y = algebraMap g.Eb K x → v y = g.vE x := by
    intro y x hx h0 h1 e
    obtain ⟨k, hk⟩ := L.toDiscretelyValuedSubfield.exists_valuation_eq_uniformizer_pow x hx h0 h1
    have := hunit (y * (L.formUniformizer ^ k)⁻¹) (x * (L.ϖ ^ k)⁻¹) (L.E.mul_mem hx (L.E.inv_mem (pow_mem L.mem k)))
      (by rw [map_mul, map_inv₀, map_pow, hk, mul_inv_cancel₀ (pow_ne_zero _ hϖ)])
      (by rw [map_mul, map_inv₀, map_pow, e, L.embedding_formUniformizer_eq_uniformizer, map_mul, map_inv₀, map_pow])
    rw [map_mul, map_inv₀, map_pow, hp] at this
    rw [hk]; exact (mul_inv_eq_one₀ (pow_ne_zero _ hϖ)).1 this
  intro y x hx e
  by_cases h0 : x = 0
  · have : y = 0 := by
      rw [h0, map_zero] at e; exact (map_eq_zero L.incl).1 e
    rw [this, h0, map_zero, map_zero]
  rcases le_total (g.vE x) 1 with h1 | h1
  · exact hle y x hx h0 h1 e
  · have := hle y⁻¹ x⁻¹ (L.E.inv_mem hx) (inv_ne_zero h0) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1)
      (by rw [map_inv₀, e, map_inv₀])
    rw [map_inv₀, map_inv₀] at this
    exact inv_injective this

theorem valuation_le_one_of_mem_baseChangeSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (D : Subalgebra kk L.formField) (w : Valuation K ℝ≥0)
    (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) (hD : ∀ x ∈ D, w (L.incl x) ≤ 1) : ∀ a ∈ L.baseChangeSubalgebra D, w a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hD y hy
  | algebraMap r => exact (hw r).trans_le r.2
  | add x y _ _ a b => exact (w.map_add x y).trans (max_le a b)
  | mul x y _ _ a b => rw [map_mul]; exact mul_le_one' a b

theorem aeval_embedding_comp_map (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {d : ℕ} (W : Fin d → L.formField) (Q : MvPolynomial (Fin d) kk) :
    MvPolynomial.aeval (L.incl ∘ W) (MvPolynomial.map (algebraMap kk g.Eb) Q) = L.incl (MvPolynomial.aeval W Q) := by
  letI := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.algebraOfBaseField g K
  haveI : IsScalarTower kk g.Eb K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : L.formField →ₐ[kk] K := { L.incl with commutes' := L.compat }
  rw [MvPolynomial.aeval_map_algebraMap]
  exact (MvPolynomial.comp_aeval_apply (f := W) ι Q).symm

theorem exists_trdeg_eq_natCast_of_fg {F : Type u} [Field F] [Algebra kk F] {C : Subalgebra kk F} (hfg : C.FG)
    (hfr : ∀ x : F, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) : ∃ N : ℕ, Algebra.trdeg kk F = N := by
  obtain ⟨s, hs⟩ := hfg
  haveI : Algebra.IsAlgebraic (Algebra.adjoin kk (s : Set F)) F := ⟨fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    rw [← hs] at ha hb
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin kk (s : Set F))).mul
      (IsAlgebraic.inv_iff.2 (isAlgebraic_algebraMap (⟨b, hb⟩ : Algebra.adjoin kk (s : Set F))))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := kk) (s : Set F)
  have hfin : (t : Set F).Finite := s.finite_toSet.subset hts
  haveI := hfin.fintype
  exact ⟨Fintype.card t, by rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_fintype]⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
