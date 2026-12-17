import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumSpan
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mul_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {a z : K} (ha : a ∈ R) (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R) :
    a * z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  have : a * z = (⟨a, ha⟩ : R) • z := rfl
  rw [this]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).smul_mem _ hz

theorem embedding_mem_stratumSpan_of_mem_levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {x : L.comapSubalgebra R} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) :
    L.incl x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R :=
  Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩)

theorem algebraMap_mem_stratumSpan_of_valuation_lt_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {c : g.Eb} (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem mem_levelStratumIdeal_of_embedding_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    {x : L.comapSubalgebra R} (hx : L.incl x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R) : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R := by
  let I' : Set L.formField := Subtype.val '' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R : Set (L.comapSubalgebra R))
  have hIS : I' ⊆ L.comapSubalgebra R := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have h0 : (0 : L.formField) ∈ I' := ⟨0, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).zero_mem, rfl⟩
  have hadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I' := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).add_mem ha hb, rfl⟩
  have hmul : ∀ s ∈ L.comapSubalgebra R, ∀ i ∈ I', s * i ∈ I' := by
    rintro s hs _ ⟨a, ha, rfl⟩; exact ⟨⟨s, hs⟩ * a, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).mul_mem_left _ ha, rfl⟩
  have hpi : L.formUniformizer ∈ I' := ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_levelStratumIdeal L hV, rfl⟩
  have hset : L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c} = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R := by
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators, I', Set.image_image]
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_embedding_mem_span_image_union_small L R hV hP I' hIS h0 hadd hmul hpi x.2 (by rw [hset]; exact hx)
  obtain ⟨y, hy, hyx⟩ := h
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

theorem baseChangeSubalgebra_comapSubalgebra_le (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) : L.baseChangeSubalgebra (L.comapSubalgebra R) ≤ R := by
  intro w hw
  rw [hP]
  exact Algebra.subset_adjoin (Set.mem_union_left _ hw)

theorem exists_sub_embedding_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) {x : K} (hx : x ∈ R) :
    ∃ x' ∈ L.comapSubalgebra R, x - L.incl x' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  obtain ⟨y, hy, hxy⟩ := (Desingularization.SemistableReduction.LevelSubrings.quotientPowUniformizerBaseChange kk g K L R hV hP 1).1 x hx
  obtain ⟨s, hs, c₀, hc₀, w, hw, hye⟩ := L.exists_eq_embedding_add_mul_of_mem_baseChangeSubalgebra (L.comapSubalgebra R) hy
  refine ⟨s, hs, ?_⟩
  have h1 : x - L.incl s = (x - y) + w * algebraMap g.Eb K c₀ := by rw [hye]; ring
  rw [h1]
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem ?_ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le L hP hw) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_stratumSpan_of_valuation_lt_one L hc₀))
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} ⊆ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R : Set K) := by
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).smul_mem a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_stratumSpan_of_valuation_lt_one L (by rw [pow_one]; exact L.lt))
  exact hsub hxy

theorem one_not_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (1 : K) ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  intro h
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan_subset_nonunitsIn L hV hLevelStratumIdealPrime hI h).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem mem_or_mem_stratumSpan_of_mul_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R)
    {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hab : a * b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R) : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R ∨ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  obtain ⟨a', ha', hna⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sub_embedding_mem_stratumSpan L hV hP ha
  obtain ⟨b', hb', hnb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sub_embedding_mem_stratumSpan L hV hP hb
  have hab' : L.incl ((⟨a', ha'⟩ : L.comapSubalgebra R) * ⟨b', hb'⟩ : L.comapSubalgebra R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
    have e : L.incl ((⟨a', ha'⟩ : L.comapSubalgebra R) * ⟨b', hb'⟩ : L.comapSubalgebra R) =
        a * b - (a * (b - L.incl b') + (a - L.incl a') * L.incl b') := by
      simp only [Subalgebra.coe_mul, map_mul]; ring
    rw [e]
    refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).sub_mem hab ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L ha hnb) ?_)
    rw [mul_comm]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L hb' hna
  rcases hLevelStratumIdealPrime.mem_or_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelStratumIdeal_of_embedding_mem_stratumSpan L hV hP hab') with h | h
  · left
    have e : a = (a - L.incl a') + L.incl a' := by ring
    rw [e]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem hna (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_stratumSpan_of_mem_levelStratumIdeal L h)
  · right
    have e : b = (b - L.incl b') + L.incl b' := by ring
    rw [e]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem hnb (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_stratumSpan_of_mem_levelStratumIdeal L h)

theorem stratumIdeal_isPrime (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R)
    (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R).IsPrime := by
  refine ⟨fun h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_not_mem_stratumSpan L hV hLevelStratumIdealPrime hI ?_, fun {a b} hab => ?_⟩
  · have := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM 1).1 ((Ideal.eq_top_iff_one _).1 h)
    simpa using this
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM] at hab ⊢
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_or_mem_stratumSpan_of_mul_mem L hV hP hLevelStratumIdealPrime a.2 b.2 (by simpa using hab)

theorem mem_stratumSpan_of_mem_span_localizationAt (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R)
    (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {z : K}
    (hz : z ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R : Set K)) (hzR : z ∈ R) : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  have hpr := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal_isPrime L hV hP hLevelStratumIdealPrime hOM hI
  have key : ∃ s ∈ R, s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R ∧ s * z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
    clear hzR
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨1, R.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_not_mem_stratumSpan L hV hLevelStratumIdealPrime hI, by rw [one_mul]; exact hx⟩
    | zero => exact ⟨1, R.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_not_mem_stratumSpan L hV hLevelStratumIdealPrime hI, by rw [mul_zero]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨s₁, hs₁, hn₁, h₁⟩ := hx
      obtain ⟨s₂, hs₂, hn₂, h₂⟩ := hy
      refine ⟨s₁ * s₂, R.mul_mem hs₁ hs₂, fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_or_mem_stratumSpan_of_mul_mem L hV hP hLevelStratumIdealPrime hs₁ hs₂ h).elim hn₁ hn₂, ?_⟩
      have e : s₁ * s₂ * (x + y) = s₂ * (s₁ * x) + s₁ * (s₂ * y) := by ring
      rw [e]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L hs₂ h₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L hs₁ h₂)
    | smul a x _ hx =>
      obtain ⟨s, hs, hn, h⟩ := hx
      obtain ⟨b, t, ht, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R) hpr a.2
      have htN : (t : K) ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := fun h' => ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM t).2 h')
      have ht0 : (t : K) ≠ 0 := fun h0 => htN (by rw [h0]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).zero_mem)
      refine ⟨t * s, R.mul_mem t.2 hs, fun h' => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_or_mem_stratumSpan_of_mul_mem L hV hP hLevelStratumIdealPrime t.2 hs h').elim htN hn, ?_⟩
      have e : (t : K) * s * (a • x) = b * (s * x) := by
        rw [Subalgebra.smul_def, he, smul_eq_mul]; field_simp
      rw [e]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L b.2 h
  obtain ⟨s, hs, hn, h⟩ := key
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_or_mem_stratumSpan_of_mul_mem L hV hP hLevelStratumIdealPrime hs hzR h).resolve_left hn

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
