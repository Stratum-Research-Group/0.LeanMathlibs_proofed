import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelStratumLocalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem stratumSpanGenerators_subset_baseChangeSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R ⊆ L.baseChangeSubalgebra (L.comapSubalgebra R) := by
  rintro z (⟨x, -, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact L.embedding_mem_baseChangeSubalgebra _ x.2
  · exact L.algebraMap_mem_baseChangeSubalgebra _ hc.le

theorem mem_baseChangeSubalgebra_of_mem_span_generators (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {w : K}
    (hw : w ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R)) : w ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators_subset_baseChangeSubalgebra L R hx
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx

theorem mul_mem_extendedMaximalIdeal_of_mem_span_generators (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {w : K}
    (hw : w ∈ Submodule.span (L.baseChangeSubalgebra (L.comapSubalgebra R)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R)) :
    ∀ c ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R), ∀ h : c * w ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R),
      (⟨c * w, h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) ∈ L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    intro c hc h
    rcases hx with ⟨p, hp, rfl⟩ | ⟨d, hd, rfl⟩
    · have hn := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime hp
      have : (⟨c * L.incl p, h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = ⟨c, hc⟩ * ⟨L.incl p, L.embedding_mem_baseChangeSubalgebra _ hn.1⟩ := rfl
      rw [this]; exact Ideal.mul_mem_left _ _ (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits _ hn)
    · have : (⟨c * algebraMap g.Eb K d, h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = ⟨c, hc⟩ * ⟨_, L.algebraMap_mem_baseChangeSubalgebra _ hd.le⟩ := rfl
      rw [this]; exact Ideal.mul_mem_left _ _ (L.algebraMap_mem_extendedMaximalIdeal _ hd)
  | zero =>
    intro c hc h
    have : (⟨c * 0, h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = 0 := Subtype.ext (mul_zero c)
    rw [this]; exact Ideal.zero_mem _
  | add x y hx' hy' hx hy =>
    intro c hc h
    have h1 : c * x ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := Subalgebra.mul_mem _ hc (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_baseChangeSubalgebra_of_mem_span_generators L R hx'))
    have h2 : c * y ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := Subalgebra.mul_mem _ hc (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_baseChangeSubalgebra_of_mem_span_generators L R hy'))
    have : (⟨c * (x + y), h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = ⟨c * x, h1⟩ + ⟨c * y, h2⟩ := Subtype.ext (mul_add c x y)
    rw [this]; exact Ideal.add_mem _ (hx c hc h1) (hy c hc h2)
  | smul a x hx' hx =>
    intro c hc h
    have hca : c * a ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := Subalgebra.mul_mem _ hc (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R a.2)
    have h1 : c * a * x ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := Subalgebra.mul_mem _ hca (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_baseChangeSubalgebra_of_mem_span_generators L R hx'))
    have : (⟨c * (a • x), h⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = ⟨c * a * x, h1⟩ := by
      apply Subtype.ext; show c * (a • x) = c * a * x; rw [Subalgebra.smul_def, mul_assoc, smul_eq_mul]
    rw [this]; exact hx (c * a) hca h1

theorem inv_mem_stratum_of_not_mem_extendedMaximalIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (b : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) (hb : b ∉ L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) :
    (b : K)⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
  obtain ⟨s, hs, hbs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_not_mem_levelStratumIdeal_mul_mem_baseChange L hLevelStratumIdealPrime b.2
  have hs0 : L.incl s ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem hs)
  have hzR : (b : K) * L.incl s ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le L hP hbs
  by_cases hz : (b : K) * L.incl s ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R
  · exfalso
    have hsp := Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_span_baseChangeSubalgebra_of_mem_span L R hV hP (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators_subset_baseChangeSubalgebra L R) (Or.inr ⟨L.ϖ, L.lt, rfl⟩) hbs hz
    have hc : L.incl (s : L.formField)⁻¹ ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := L.embedding_mem_baseChangeSubalgebra _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_levelStratumLocalization L R hs)
    have e : L.incl (s : L.formField)⁻¹ * ((b : K) * L.incl s) = b := by
      rw [map_inv₀]; field_simp
    have hmem := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_extendedMaximalIdeal_of_mem_span_generators L hLevelStratumIdealPrime hsp _ hc (by rw [e]; exact b.2)
    have : (⟨L.incl (s : L.formField)⁻¹ * ((b : K) * L.incl s), by rw [e]; exact b.2⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = b :=
      Subtype.ext e
    rw [this] at hmem; exact hb hmem
  · have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_stratum_of_not_mem_stratumSpan L hV hOM hzR hz
    have e : (b : K)⁻¹ = L.incl s * ((b : K) * L.incl s)⁻¹ := by
      by_cases hb0 : (b : K) = 0
      · rw [hb0]; simp
      · field_simp
    rw [e]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R).mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.self_le_stratum R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le L hP (L.embedding_mem_baseChangeSubalgebra _ s.2))) h1

theorem baseChangeLocalization_le_stratum (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) : L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_levelStratumLocalization_le_stratum L hV hP hLevelStratumIdealPrime hOM hx
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_stratum_of_not_mem_extendedMaximalIdeal L hV hP hLevelStratumIdealPrime hOM b hb

theorem extendedMaximalIdeal_comapSubalgebra_isMaximal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (L.extendedMaximalIdeal (L.comapSubalgebra R)).IsMaximal := by
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalIdeal_maximal kk g K L (L.comapSubalgebra R) (Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hV) ?_).1
  intro a ha b hb
  obtain ⟨M, hM⟩ := hI
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R ha
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R hb
  rw [← hM] at h1 h2
  have h3 : L.incl (a + b) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by rw [map_add, ← hM]; exact M.add_mem h1 h2
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn L R h3

theorem stratum_le_baseChangeLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
  have kdn : ∀ y : K, y ∈ L.baseChangeLocalization (L.comapSubalgebra R) → y ∈ R := fun y hy => by rw [hP]; exact hy
  have kup : ∀ y : K, y ∈ R → y ∈ L.baseChangeLocalization (L.comapSubalgebra R) := fun y hy => by rw [← hP]; exact hy
  have hupA : ∀ {w : K}, w ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) → w ∈ L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := fun hw =>
    Algebra.subset_adjoin (Set.mem_union_left _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R hw))
  have hnot : ∀ (w : K) (hw : w ∈ L.baseChangeSubalgebra (L.comapSubalgebra R)), w ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R →
      (⟨w, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_localization L R hw⟩ : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) ∉ L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := fun w hw hwN hn =>
    hwN (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumSpan_of_mem_extendedMaximalIdeal L hV hP hLevelStratumIdealPrime hOM hI hn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le L hP hw))
  have hR : R ≤ L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
    intro x hx
    have hx' : x ∈ L.baseChangeLocalization (L.comapSubalgebra R) := by rw [← hP]; exact hx
    revert hx'
    refine fun hx' => (Algebra.adjoin_le (S := L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) ?_) hx'
    rintro y (hy | ⟨w, hw, rfl⟩)
    · exact hupA hy
    · have hwR : (w : K)⁻¹ ∈ R := by
        exact kdn _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨w, hw, rfl⟩))
      have hw0 : (w : K) ≠ 0 := fun h0 => hw (by
        have : w = 0 := Subtype.ext h0
        rw [this]; exact Ideal.zero_mem _)
      have hwN : (w : K) ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan_subset_nonunitsIn L hV hLevelStratumIdealPrime hI h).2
        ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le L hP w.2, hw0, hwR⟩
      exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hnot w w.2 hwN, rfl⟩)
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact hR hx
  · have htN : (t : K) ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := fun h => ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM t).2 h)
    have ht0 : (t : K) ≠ 0 := fun h0 => htN (by rw [h0]; exact Submodule.zero_mem _)
    have htR' : (t : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra (L.comapSubalgebra R)) (L.extendedMaximalIdeal (L.comapSubalgebra R)) := by
      exact kup _ t.2
    obtain ⟨z, w, hw, hzw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedMaximalIdeal_comapSubalgebra_isMaximal L hV hI).isPrime htR'
    have hw0 : (w : K) ≠ 0 := fun h0 => hw (by
      have : w = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    have hwR : (w : K)⁻¹ ∈ R := by
      exact kdn _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨w, hw, rfl⟩))
    have hzN : (z : K) ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
      intro h
      have e : (t : K) = (w : K)⁻¹ * z := by rw [hzw]; field_simp
      exact htN (by rw [e]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L hwR h)
    have hz1 : (z : K)⁻¹ ∈ L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hnot z z.2 hzN, rfl⟩)
    have e : (t : K)⁻¹ = w * (z : K)⁻¹ := by rw [hzw, inv_div, div_eq_mul_inv]
    rw [e]; exact (L.baseChangeLocalization _).mul_mem (hupA w.2) hz1

theorem stratum_eq_baseChangeLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R = L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) :=
  le_antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum_le_baseChangeLocalization L hV hP hLevelStratumIdealPrime hOM hI) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeLocalization_le_stratum L hV hP hLevelStratumIdealPrime hOM)

theorem extendedMaximalIdeal_levelStratumLocalization_isMaximal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) :
    (L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)).IsMaximal ∧ L.comapSubalgebra (L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) ∧
      Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L (L.baseChangeLocalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalIdeal_maximal kk g K L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) (fun _ h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R (Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L R h))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_levelStratumIdeal L hV)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
