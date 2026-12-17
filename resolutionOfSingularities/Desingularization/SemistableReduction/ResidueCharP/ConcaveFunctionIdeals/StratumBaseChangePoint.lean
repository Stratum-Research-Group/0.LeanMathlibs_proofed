import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratum
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem stratumDescentGenerators_subset_baseChangeSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : stratumDescentGenerators L R ⊆ L.baseChangeSubalgebra (L.restrictSubalgebra R) := by
  rintro z (⟨x, -, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact inclusion_mem_extendSubalgebra L _ x.2
  · exact algebraMap_mem_extendSubalgebra L _ hc.le

theorem mem_baseChangeSubalgebra_of_mem_span_descentGenerators (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {w : K}
    (hw : w ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) (stratumDescentGenerators L R)) : w ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact stratumDescentGenerators_subset_baseChangeSubalgebra L R hx
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx

theorem mul_mem_extendedMaxIdeal_of_mem_span_stratumDescentGenerators (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {w : K}
    (hw : w ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) (stratumDescentGenerators L R)) :
    ∀ c ∈ L.baseChangeSubalgebra (levelStratum L R), ∀ h : c * w ∈ L.baseChangeSubalgebra (levelStratum L R),
      (⟨c * w, h⟩ : L.baseChangeSubalgebra (levelStratum L R)) ∈ L.extendedMaxIdeal (levelStratum L R) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    intro c hc h
    rcases hx with ⟨p, hp, rfl⟩ | ⟨d, hd, rfl⟩
    · have hn := mem_nonunitsIn_levelStratum_of_mem_levelStratumIdeal L hLevelStratumIdealIsPrime hp
      have : (⟨c * L.incl p, h⟩ : L.baseChangeSubalgebra (levelStratum L R)) = ⟨c, hc⟩ * ⟨L.incl p, inclusion_mem_extendSubalgebra L _ hn.1⟩ := rfl
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨_, hn, rfl⟩))
    · have : (⟨c * algebraMap g.Eb K d, h⟩ : L.baseChangeSubalgebra (levelStratum L R)) = ⟨c, hc⟩ * ⟨_, algebraMap_mem_extendSubalgebra L _ hd.le⟩ := rfl
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨d, hd, rfl⟩))
  | zero =>
    intro c hc h
    have : (⟨c * 0, h⟩ : L.baseChangeSubalgebra (levelStratum L R)) = 0 := Subtype.ext (mul_zero c)
    rw [this]; exact Ideal.zero_mem _
  | add x y hx' hy' hx hy =>
    intro c hc h
    have h1 : c * x ∈ L.baseChangeSubalgebra (levelStratum L R) := Subalgebra.mul_mem _ hc (baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R (mem_baseChangeSubalgebra_of_mem_span_descentGenerators L R hx'))
    have h2 : c * y ∈ L.baseChangeSubalgebra (levelStratum L R) := Subalgebra.mul_mem _ hc (baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R (mem_baseChangeSubalgebra_of_mem_span_descentGenerators L R hy'))
    have : (⟨c * (x + y), h⟩ : L.baseChangeSubalgebra (levelStratum L R)) = ⟨c * x, h1⟩ + ⟨c * y, h2⟩ := Subtype.ext (mul_add c x y)
    rw [this]; exact Ideal.add_mem _ (hx c hc h1) (hy c hc h2)
  | smul a x hx' hx =>
    intro c hc h
    have hca : c * a ∈ L.baseChangeSubalgebra (levelStratum L R) := Subalgebra.mul_mem _ hc (baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R a.2)
    have h1 : c * a * x ∈ L.baseChangeSubalgebra (levelStratum L R) := Subalgebra.mul_mem _ hca (baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R (mem_baseChangeSubalgebra_of_mem_span_descentGenerators L R hx'))
    have : (⟨c * (a • x), h⟩ : L.baseChangeSubalgebra (levelStratum L R)) = ⟨c * a * x, h1⟩ := by
      apply Subtype.ext; show c * (a • x) = c * a * x; rw [Subalgebra.smul_def, mul_assoc, smul_eq_mul]
    rw [this]; exact hx (c * a) hca h1

theorem inv_mem_stratum_of_not_mem_extendedMaxIdeal (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) (b : L.baseChangeSubalgebra (levelStratum L R)) (hb : b ∉ L.extendedMaxIdeal (levelStratum L R)) :
    (b : K)⁻¹ ∈ stratum g R := by
  obtain ⟨s, hs, hbs⟩ := exists_not_mem_levelStratumIdeal_mul_mem_baseChangeSubalgebra L hLevelStratumIdealIsPrime b.2
  have hs0 : L.incl s ≠ 0 := (map_ne_zero _).2 (subalgebra_coe_ne_zero_of_not_mem_ideal hs)
  have hzR : (b : K) * L.incl s ∈ R := baseChangeSubalgebra_restrictSubalgebra_le_of_isPointDefined L hP hbs
  by_cases hz : (b : K) * L.incl s ∈ stratumDescentSubmodule L R
  · exfalso
    have hsp := FunctionFieldForm.mem_span_baseChangeSubalgebra_of_mem_span hLv.key L R hV hP (stratumDescentGenerators L R) (stratumDescentGenerators_subset_baseChangeSubalgebra L R) (Or.inr ⟨L.ϖ, L.lt, rfl⟩) hbs hz
    have hc : L.incl (s : L.FormField)⁻¹ ∈ L.baseChangeSubalgebra (levelStratum L R) := inclusion_mem_extendSubalgebra L _ (inv_mem_levelStratum L R hs)
    have e : L.incl (s : L.FormField)⁻¹ * ((b : K) * L.incl s) = b := by
      rw [map_inv₀]; field_simp
    have hmem := mul_mem_extendedMaxIdeal_of_mem_span_stratumDescentGenerators L hLevelStratumIdealIsPrime hsp _ hc (by rw [e]; exact b.2)
    have : (⟨L.incl (s : L.FormField)⁻¹ * ((b : K) * L.incl s), by rw [e]; exact b.2⟩ : L.baseChangeSubalgebra (levelStratum L R)) = b :=
      Subtype.ext e
    rw [this] at hmem; exact hb hmem
  · have h1 := inv_mem_stratum_of_not_mem_stratumDescentSubmodule L hV hOM hzR hz
    have e : (b : K)⁻¹ = L.incl s * ((b : K) * L.incl s)⁻¹ := by
      by_cases hb0 : (b : K) = 0
      · rw [hb0]; simp
      · field_simp
    rw [e]; exact (stratum g R).mul_mem (self_le_stratum R (baseChangeSubalgebra_restrictSubalgebra_le_of_isPointDefined L hP (inclusion_mem_extendSubalgebra L _ s.2))) h1

theorem baseChangePoint_levelStratum_le_stratum (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) : L.baseChangePoint (levelStratum L R) ≤ stratum g R := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact baseChangeSubalgebra_levelStratum_le_stratum hLv L hI hV hP hLevelStratumIdealIsPrime hOM hx
  · exact inv_mem_stratum_of_not_mem_extendedMaxIdeal hLv L hV hP hLevelStratumIdealIsPrime hOM b hb

theorem extendedMaxIdeal_restrictSubalgebra_isMaximal (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (L.extendedMaxIdeal (L.restrictSubalgebra R)).IsMaximal := by
  refine (hLv.nid kk g K L (L.restrictSubalgebra R) (uniformizerForm_mem_nonunitsIn L hV) ?_).1
  intro a ha b hb
  obtain ⟨M, hM⟩ := hI
  have h1 := inclusion_mem_nonunitsIn_of_mem_restrictSubalgebra L R ha
  have h2 := inclusion_mem_nonunitsIn_of_mem_restrictSubalgebra L R hb
  rw [← hM] at h1 h2
  have h3 : L.incl (a + b) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by rw [map_add, ← hM]; exact M.add_mem h1 h2
  exact mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem L R h3

theorem stratum_le_baseChangePoint_levelStratum (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    stratum g R ≤ L.baseChangePoint (levelStratum L R) := by
  have kdn : ∀ y : K, y ∈ L.baseChangePoint (L.restrictSubalgebra R) → y ∈ R := fun y hy => by rw [hP]; exact hy
  have kup : ∀ y : K, y ∈ R → y ∈ L.baseChangePoint (L.restrictSubalgebra R) := fun y hy => by rw [← hP]; exact hy
  have hupA : ∀ {w : K}, w ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) → w ∈ L.baseChangePoint (levelStratum L R) := fun hw =>
    Algebra.subset_adjoin (Set.mem_union_left _ (baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R hw))
  have hnot : ∀ (w : K) (hw : w ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R)), w ∉ stratumDescentSubmodule L R →
      (⟨w, baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum L R hw⟩ : L.baseChangeSubalgebra (levelStratum L R)) ∉ L.extendedMaxIdeal (levelStratum L R) := fun w hw hwN hn =>
    hwN (mem_stratumDescentSubmodule_of_mem_extendedMaxIdeal hLv L hV hP hLevelStratumIdealIsPrime hOM hI hn (baseChangeSubalgebra_restrictSubalgebra_le_of_isPointDefined L hP hw))
  have hR : R ≤ L.baseChangePoint (levelStratum L R) := by
    intro x hx
    have hx' : x ∈ L.baseChangePoint (L.restrictSubalgebra R) := by rw [← hP]; exact hx
    revert hx'
    refine fun hx' => (Algebra.adjoin_le (S := L.baseChangePoint (levelStratum L R)) ?_) hx'
    rintro y (hy | ⟨w, hw, rfl⟩)
    · exact hupA hy
    · have hwR : (w : K)⁻¹ ∈ R := by
        exact kdn _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨w, hw, rfl⟩))
      have hw0 : (w : K) ≠ 0 := fun h0 => hw (by
        have : w = 0 := Subtype.ext h0
        rw [this]; exact Ideal.zero_mem _)
      have hwN : (w : K) ∉ stratumDescentSubmodule L R := fun h => (stratumDescentSubmodule_subset_nonunitsIn L hV hLevelStratumIdealIsPrime hI h).2
        ⟨baseChangeSubalgebra_restrictSubalgebra_le_of_isPointDefined L hP w.2, hw0, hwR⟩
      exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hnot w w.2 hwN, rfl⟩)
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact hR hx
  · have htN : (t : K) ∉ stratumDescentSubmodule L R := fun h => ht ((mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM t).2 h)
    have ht0 : (t : K) ≠ 0 := fun h0 => htN (by rw [h0]; exact Submodule.zero_mem _)
    have htR' : (t : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra (L.restrictSubalgebra R)) (L.extendedMaxIdeal (L.restrictSubalgebra R)) := by
      exact kup _ t.2
    obtain ⟨z, w, hw, hzw⟩ := exists_eq_div_of_mem_localizationAt_of_rankOneBase _ _ (extendedMaxIdeal_restrictSubalgebra_isMaximal hLv L hV hI).isPrime htR'
    have hw0 : (w : K) ≠ 0 := fun h0 => hw (by
      have : w = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    have hwR : (w : K)⁻¹ ∈ R := by
      exact kdn _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨w, hw, rfl⟩))
    have hzN : (z : K) ∉ stratumDescentSubmodule L R := by
      intro h
      have e : (t : K) = (w : K)⁻¹ * z := by rw [hzw]; field_simp
      exact htN (by rw [e]; exact mul_mem_stratumDescentSubmodule L hwR h)
    have hz1 : (z : K)⁻¹ ∈ L.baseChangePoint (levelStratum L R) :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hnot z z.2 hzN, rfl⟩)
    have e : (t : K)⁻¹ = w * (z : K)⁻¹ := by rw [hzw, inv_div, div_eq_mul_inv]
    rw [e]; exact (L.baseChangePoint _).mul_mem (hupA w.2) hz1

theorem stratum_eq_baseChangePoint_levelStratum (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    stratum g R = L.baseChangePoint (levelStratum L R) :=
  le_antisymm (stratum_le_baseChangePoint_levelStratum hLv L hV hP hLevelStratumIdealIsPrime hOM hI) (baseChangePoint_levelStratum_le_stratum hLv L hI hV hP hLevelStratumIdealIsPrime hOM)

theorem extendedMaxIdeal_levelStratum_isMaximal (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) :
    (L.extendedMaxIdeal (levelStratum L R)).IsMaximal ∧ L.restrictSubalgebra (L.baseChangePoint (levelStratum L R)) = levelStratum L R ∧ IsVertical g (L.baseChangePoint (levelStratum L R)) ∧
      IsPointDefinedOverForm L (L.baseChangePoint (levelStratum L R)) :=
  hLv.nid kk g K L (levelStratum L R) (mem_nonunitsIn_levelStratum_of_mem_levelStratumIdeal L hLevelStratumIdealIsPrime (uniformizerForm_mem_levelStratumIdeal L hV)) (add_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime)

end
end Desingularization.SemistableReduction.LevelIdeals
