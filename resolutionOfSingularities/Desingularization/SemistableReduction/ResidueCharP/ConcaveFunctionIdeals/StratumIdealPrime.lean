import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescentSubmodule
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SpanBaseChange
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mul_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {a z : K} (ha : a ∈ R) (hz : z ∈ stratumDescentSubmodule L R) :
    a * z ∈ stratumDescentSubmodule L R := by
  have : a * z = (⟨a, ha⟩ : R) • z := rfl
  rw [this]; exact (stratumDescentSubmodule L R).smul_mem _ hz

theorem inclusion_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {x : L.restrictSubalgebra R} (hx : x ∈ levelStratumIdeal L R) :
    L.incl x ∈ stratumDescentSubmodule L R :=
  Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩)

theorem algebraMap_mem_stratumDescentSubmodule_of_valuation_lt_one (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {c : g.Eb} (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ stratumDescentSubmodule L R :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem mem_levelStratumIdeal_of_inclusion_mem_descentSubmodule (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    {x : L.restrictSubalgebra R} (hx : L.incl x ∈ stratumDescentSubmodule L R) : x ∈ levelStratumIdeal L R := by
  let I' : Set L.FormField := Subtype.val '' (levelStratumIdeal L R : Set (L.restrictSubalgebra R))
  have hIS : I' ⊆ L.restrictSubalgebra R := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have h0 : (0 : L.FormField) ∈ I' := ⟨0, (levelStratumIdeal L R).zero_mem, rfl⟩
  have hadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I' := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, (levelStratumIdeal L R).add_mem ha hb, rfl⟩
  have hmul : ∀ s ∈ L.restrictSubalgebra R, ∀ i ∈ I', s * i ∈ I' := by
    rintro s hs _ ⟨a, ha, rfl⟩; exact ⟨⟨s, hs⟩ * a, (levelStratumIdeal L R).mul_mem_left _ ha, rfl⟩
  have hpi : L.uniformizerForm ∈ I' := ⟨_, uniformizerForm_mem_levelStratumIdeal L hV, rfl⟩
  have hset : L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c} = stratumDescentGenerators L R := by
    simp only [stratumDescentGenerators, I', Set.image_image]
  have h := mem_of_mem_span_image_inclusion hLv L R hV hP hI I' hIS h0 hadd hmul hpi x.2 (by rw [hset]; exact hx)
  obtain ⟨y, hy, hyx⟩ := h
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

theorem baseChangeSubalgebra_restrictSubalgebra_le_of_isPointDefined (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hP : IsPointDefinedOverForm L R) : L.baseChangeSubalgebra (L.restrictSubalgebra R) ≤ R := by
  intro w hw
  rw [hP]
  exact Algebra.subset_adjoin (Set.mem_union_left _ hw)

theorem exists_sub_inclusion_mem_stratumDescentSubmodule (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) {x : K} (hx : x ∈ R) :
    ∃ x' ∈ L.restrictSubalgebra R, x - L.incl x' ∈ stratumDescentSubmodule L R := by
  obtain ⟨y, hy, hxy⟩ := (hLv.key kk g K L R hV hP 1).1 x hx
  obtain ⟨s, hs, n, c, t, hc, ht, hye⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra_of_residueField_eq L (L.restrictSubalgebra R) hy
  refine ⟨s, hs, ?_⟩
  have h1 : x - L.incl s = (x - y) + ∑ i, L.incl (t i) * algebraMap g.Eb K (c i) := by
    rw [hye, Finset.sum_congr rfl fun i _ => mul_comm (L.incl (t i)) (algebraMap g.Eb K (c i))]; ring
  rw [h1]
  refine (stratumDescentSubmodule L R).add_mem ?_ (Submodule.sum_mem _ fun i _ => mul_mem_stratumDescentSubmodule L (ht i) (algebraMap_mem_stratumDescentSubmodule_of_valuation_lt_one L (hc i)))
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} ⊆ (stratumDescentSubmodule L R : Set K) := by
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact (stratumDescentSubmodule L R).smul_mem a (algebraMap_mem_stratumDescentSubmodule_of_valuation_lt_one L (by rw [pow_one]; exact L.lt))
  exact hsub hxy

theorem one_not_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (1 : K) ∉ stratumDescentSubmodule L R := by
  intro h
  exact (stratumDescentSubmodule_subset_nonunitsIn L hV hLevelStratumIdealIsPrime hI h).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem mem_or_mem_of_mul_mem_stratumDescentSubmodule (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R)
    {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hab : a * b ∈ stratumDescentSubmodule L R) : a ∈ stratumDescentSubmodule L R ∨ b ∈ stratumDescentSubmodule L R := by
  obtain ⟨a', ha', hna⟩ := exists_sub_inclusion_mem_stratumDescentSubmodule hLv L hV hP ha
  obtain ⟨b', hb', hnb⟩ := exists_sub_inclusion_mem_stratumDescentSubmodule hLv L hV hP hb
  have hab' : L.incl ((⟨a', ha'⟩ : L.restrictSubalgebra R) * ⟨b', hb'⟩ : L.restrictSubalgebra R) ∈ stratumDescentSubmodule L R := by
    have e : L.incl ((⟨a', ha'⟩ : L.restrictSubalgebra R) * ⟨b', hb'⟩ : L.restrictSubalgebra R) =
        a * b - (a * (b - L.incl b') + (a - L.incl a') * L.incl b') := by
      simp only [Subalgebra.coe_mul, map_mul]; ring
    rw [e]
    refine (stratumDescentSubmodule L R).sub_mem hab ((stratumDescentSubmodule L R).add_mem (mul_mem_stratumDescentSubmodule L ha hnb) ?_)
    rw [mul_comm]; exact mul_mem_stratumDescentSubmodule L hb' hna
  rcases hLevelStratumIdealIsPrime.mem_or_mem (mem_levelStratumIdeal_of_inclusion_mem_descentSubmodule hLv L hI hV hP hab') with h | h
  · left
    have e : a = (a - L.incl a') + L.incl a' := by ring
    rw [e]; exact (stratumDescentSubmodule L R).add_mem hna (inclusion_mem_stratumDescentSubmodule L h)
  · right
    have e : b = (b - L.incl b') + L.incl b' := by ring
    rw [e]; exact (stratumDescentSubmodule L R).add_mem hnb (inclusion_mem_stratumDescentSubmodule L h)

theorem stratumIdeal_isPrime (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R)
    (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (stratumIdeal R).IsPrime := by
  refine ⟨fun h => one_not_mem_stratumDescentSubmodule L hV hLevelStratumIdealIsPrime hI ?_, fun {a b} hab => ?_⟩
  · have := (mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM 1).1 ((Ideal.eq_top_iff_one _).1 h)
    simpa using this
  · rw [mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM] at hab ⊢
    rw [mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM]
    exact mem_or_mem_of_mul_mem_stratumDescentSubmodule hLv L hI hV hP hLevelStratumIdealIsPrime a.2 b.2 (by simpa using hab)

theorem mem_stratumDescentSubmodule_of_mem_span_localizationAt (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R)
    (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {z : K}
    (hz : z ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (stratumIdeal R)) (stratumDescentSubmodule L R : Set K)) (hzR : z ∈ R) : z ∈ stratumDescentSubmodule L R := by
  have hpr := stratumIdeal_isPrime hLv L hV hP hLevelStratumIdealIsPrime hOM hI
  have key : ∃ s ∈ R, s ∉ stratumDescentSubmodule L R ∧ s * z ∈ stratumDescentSubmodule L R := by
    clear hzR
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨1, R.one_mem, one_not_mem_stratumDescentSubmodule L hV hLevelStratumIdealIsPrime hI, by rw [one_mul]; exact hx⟩
    | zero => exact ⟨1, R.one_mem, one_not_mem_stratumDescentSubmodule L hV hLevelStratumIdealIsPrime hI, by rw [mul_zero]; exact (stratumDescentSubmodule L R).zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨s₁, hs₁, hn₁, h₁⟩ := hx
      obtain ⟨s₂, hs₂, hn₂, h₂⟩ := hy
      refine ⟨s₁ * s₂, R.mul_mem hs₁ hs₂, fun h => (mem_or_mem_of_mul_mem_stratumDescentSubmodule hLv L hI hV hP hLevelStratumIdealIsPrime hs₁ hs₂ h).elim hn₁ hn₂, ?_⟩
      have e : s₁ * s₂ * (x + y) = s₂ * (s₁ * x) + s₁ * (s₂ * y) := by ring
      rw [e]; exact (stratumDescentSubmodule L R).add_mem (mul_mem_stratumDescentSubmodule L hs₂ h₁) (mul_mem_stratumDescentSubmodule L hs₁ h₂)
    | smul a x _ hx =>
      obtain ⟨s, hs, hn, h⟩ := hx
      obtain ⟨b, t, ht, he⟩ := exists_eq_div_of_mem_localizationAt_of_rankOneBase R (stratumIdeal R) hpr a.2
      have htN : (t : K) ∉ stratumDescentSubmodule L R := fun h' => ht ((mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM t).2 h')
      have ht0 : (t : K) ≠ 0 := fun h0 => htN (by rw [h0]; exact (stratumDescentSubmodule L R).zero_mem)
      refine ⟨t * s, R.mul_mem t.2 hs, fun h' => (mem_or_mem_of_mul_mem_stratumDescentSubmodule hLv L hI hV hP hLevelStratumIdealIsPrime t.2 hs h').elim htN hn, ?_⟩
      have e : (t : K) * s * (a • x) = b * (s * x) := by
        rw [Subalgebra.smul_def, he, smul_eq_mul]; field_simp
      rw [e]; exact mul_mem_stratumDescentSubmodule L b.2 h
  obtain ⟨s, hs, hn, h⟩ := key
  exact (mem_or_mem_of_mul_mem_stratumDescentSubmodule hLv L hI hV hP hLevelStratumIdealIsPrime hs hzR h).resolve_left hn

end
end Desingularization.SemistableReduction.LevelIdeals
