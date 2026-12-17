import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem inclusion_algebraMap (L : FunctionFieldFormOver g B K) (c : L.valuation.integer) :
    L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.vE.integer K (⟨((c : L.E) : g.Eb), c.2⟩ : g.vE.integer) :=
  L.compat (c : L.E)

theorem baseChangeSubalgebra_adjoin_eq_adjoin_image_inclusion (L : FunctionFieldFormOver g B K) (s : Set L.FormField) :
    L.baseChangeSubalgebra (Algebra.adjoin L.valuation.integer s) = Algebra.adjoin g.vE.integer (L.incl '' s) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
    | algebraMap c => rw [inclusion_algebraMap]; exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [SetLike.mem_coe, map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [SetLike.mem_coe, map_mul]; exact mul_mem hy hz
  · exact Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)

theorem inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) {x : L.FormField} (hx : x ∈ A') : L.incl x ∈ L.baseChangeSubalgebra A' :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

theorem groundConstantForm_mem (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) : L.groundConstantForm ∈ A' :=
  A'.algebraMap_mem (⟨L.groundConstant, g.π_lt.le⟩ : L.valuation.integer)

theorem exists_valuation_mul_uniformizer_pow_le_one (g : RankOneBase kk) (c : g.Eb) : ∃ M : ℕ, g.vE (c * g.π ^ M) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have hne : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have h0 : 0 < (g.vE c)⁻¹ := by positivity
  obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one h0 g.π_lt
  refine ⟨M, ?_⟩
  rw [map_mul, map_pow]
  calc g.vE c * g.vE g.π ^ M ≤ g.vE c * (g.vE c)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hne

theorem exists_denominator_mul_mem_baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) (hF : HasFractionField A') (x : K) :
    ∃ d ∈ A', d ≠ 0 ∧ x * L.incl d ∈ L.baseChangeSubalgebra A' := by
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  refine Finset.sum_induction (fun i => algebraMap g.Eb K (c i) * L.incl (f i))
    (fun x => ∃ d ∈ A', d ≠ 0 ∧ x * L.incl d ∈ L.baseChangeSubalgebra A') ?_ ⟨1, A'.one_mem, one_ne_zero, by simp⟩ ?_
  · rintro x y ⟨d, hd, hd0, hx⟩ ⟨e, he, he0, hy⟩
    refine ⟨d * e, A'.mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    have : (x + y) * L.incl (d * e) = (x * L.incl d) * L.incl e + (y * L.incl e) * L.incl d := by rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem hx (inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra L A' he)) (mul_mem hy (inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra L A' hd))
  · intro i _
    obtain ⟨a, ha, b, hb, hb0, hf⟩ := hF (f i)
    obtain ⟨M, hM⟩ := exists_valuation_mul_uniformizer_pow_le_one g (c i)
    refine ⟨L.groundConstantForm ^ M * b, A'.mul_mem (A'.pow_mem (groundConstantForm_mem L A') M) hb, mul_ne_zero (pow_ne_zero _ ?_) hb0, ?_⟩
    · intro h
      have h2 : L.incl L.groundConstantForm = algebraMap g.Eb K g.π := L.compat L.groundConstant
      rw [h, map_zero] at h2
      exact g.π_ne ((map_eq_zero _).1 h2.symm)
    · have h2 : L.incl L.groundConstantForm = algebraMap g.Eb K g.π := L.compat L.groundConstant
      have hb0' : L.incl b ≠ 0 := fun h => hb0 ((map_eq_zero _).1 h)
      have : algebraMap g.Eb K (c i) * L.incl (f i) * L.incl (L.groundConstantForm ^ M * b) =
          algebraMap g.vE.integer K (⟨c i * g.π ^ M, hM⟩ : g.vE.integer) * L.incl a := by
        have h3 : algebraMap g.vE.integer K (⟨c i * g.π ^ M, hM⟩ : g.vE.integer) = algebraMap g.Eb K (c i * g.π ^ M) := rfl
        rw [h3, hf, map_mul, map_pow, h2, map_div₀, map_mul, map_pow]
        field_simp
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra L A' ha)

theorem hasFractionField_baseChangeSubalgebra (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) (hF : HasFractionField A') : HasFractionField (L.baseChangeSubalgebra A') := by
  intro x
  obtain ⟨d, hd, hd0, hx⟩ := exists_denominator_mul_mem_baseChangeSubalgebra L A' hF x
  have hd0' : L.incl d ≠ 0 := fun h => hd0 ((map_eq_zero _).1 h)
  exact ⟨_, hx, _, inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra L A' hd, hd0', by field_simp⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

theorem exists_ne_zero_mul_mem_of_finset (A : Subalgebra vk.integer K) (hF : Desingularization.SemistableReduction.LevelSubrings.FractionFieldEq A) (t : Finset K) :
    ∃ c ∈ A, c ≠ 0 ∧ ∀ y ∈ t, c * y ∈ A := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, one_ne_zero, by simp⟩
  | insert y t _ ih =>
    obtain ⟨c, hc, hc0, h⟩ := ih
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF y
    refine ⟨c * b, A.mul_mem hc hb, mul_ne_zero hc0 hb0, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · have : c * b * (a / b) = c * a := by field_simp
      rw [this]; exact A.mul_mem hc ha
    · have : c * b * z = b * (c * z) := by ring
      rw [this]; exact A.mul_mem hb (h z hz)

theorem exists_conductor_of_normalization_fg (A : Subalgebra vk.integer K) (hF : Desingularization.SemistableReduction.LevelSubrings.FractionFieldEq A) (hN : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG) :
    ∃ c ∈ A, c ≠ 0 ∧ ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A, c * y ∈ A := by
  obtain ⟨t, ht⟩ := hN
  have hint : ∀ y ∈ (t : Set K), IsIntegral A y := fun y hy =>
    (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk K A y).1 (ht ▸ Algebra.subset_adjoin hy)
  obtain ⟨t', ht'⟩ := fg_adjoin_of_finite t.finite_toSet hint
  obtain ⟨c, hc, hc0, h⟩ := exists_ne_zero_mul_mem_of_finset A hF t'
  refine ⟨c, hc, hc0, fun y hy => ?_⟩
  have hy1 : y ∈ Algebra.adjoin A (t : Set K) := by
    rw [← ht] at hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (algebraMap vk.integer A r)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have hy2 : y ∈ Submodule.span A (t' : Set K) := by rw [ht']; exact hy1
  clear hy1 hy
  induction hy2 using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul a z _ hz =>
    have : c * (a • z) = (a : K) * (c * z) := by rw [Algebra.smul_def]; show c * ((a : K) * z) = _; ring
    rw [this]; exact A.mul_mem a.2 hz

theorem subalgebra_le_normalization (A : Subalgebra vk.integer K) : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun x hx =>
  (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk K A x).2 (isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A)))

theorem normalization_fg_of_common_denominator (A : Subalgebra vk.integer K) (hA : A.FG) (hN : IsNoetherianRing A) (d : K) (hd0 : d ≠ 0)
    (h : ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A, d * y ∈ A) : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG := by
  classical
  let N' : Submodule A K :=
    { carrier := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := fun a x hx => by
        show a • x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A
        rw [Algebra.smul_def]; exact mul_mem (subalgebra_le_normalization A a.2) hx }
  have hle : N' ≤ Submodule.span A {d⁻¹} := fun y hy => by
    have : y = (⟨d * y, h y hy⟩ : A) • d⁻¹ := by
      rw [Algebra.smul_def]; show y = d * y * d⁻¹; field_simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hfg : N'.FG := Submodule.FG.of_le (Submodule.fg_span_singleton _) hle
  obtain ⟨t, ht⟩ := hfg
  obtain ⟨s, hs⟩ := hA
  refine ⟨s ∪ t, le_antisymm (Algebra.adjoin_le ?_) ?_⟩
  · intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact subalgebra_le_normalization A (hs ▸ Algebra.subset_adjoin hx)
    · have : x ∈ N' := ht ▸ Submodule.subset_span hx
      exact this
  · intro y hy
    have hy' : y ∈ Submodule.span A (t : Set K) := by rw [ht]; exact hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem z hz => exact Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Or.inr hz)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a z _ hz =>
      rw [Algebra.smul_def]
      refine mul_mem ?_ hz
      have ha : (a : K) ∈ Algebra.adjoin vk.integer (s : Set K) := hs ▸ a.2
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) ha
end

theorem fgNormalizationOfForm_of_adjoinHasFormOverSubfield (h1 : AdjoinHasFormOverSubfield.{u}) : FGNormalizationOfForm.{u} := by
  intro kk _ g B K _ _ L A' hR hA hF
  obtain ⟨s, hs⟩ := id hA
  have hup : L.baseChangeSubalgebra A' = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by rw [← hs, baseChangeSubalgebra_adjoin_eq_adjoin_image_inclusion]
  have hdn : L.restrictSubalgebra (L.baseChangeSubalgebra A') = A' := by rw [hup, (h1 kk g B K L s).2, hs]
  have hAfg : (L.baseChangeSubalgebra A').FG := by
    classical
    exact ⟨s.image L.incl, by rw [hup, Finset.coe_image]⟩
  have hAF : HasFractionField (L.baseChangeSubalgebra A') := hasFractionField_baseChangeSubalgebra L A' hF
  obtain ⟨c, hc, hc0, hcN⟩ := exists_conductor_of_normalization_fg (L.baseChangeSubalgebra A') hAF (hR K (L.baseChangeSubalgebra A') hAfg hAF)
  obtain ⟨d, hd, hd0, hdc⟩ := exists_denominator_mul_mem_baseChangeSubalgebra L A' hF c⁻¹
  refine normalization_fg_of_common_denominator A' hA ((isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg A' hA) d hd0 fun y hy => ?_
  rw [← hdn]
  show L.incl (d * y) ∈ L.baseChangeSubalgebra A'
  have hyi : IsIntegral A' y := (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral _ _ _ A' y).1 hy
  let φ : A' →+* L.baseChangeSubalgebra A' := (L.incl.comp A'.val.toRingHom).codRestrict (L.baseChangeSubalgebra A').toSubring (fun x => inclusion_mem_baseChangeSubalgebra_of_mem_subalgebra L A' x.2)
  have hφ : (algebraMap (L.baseChangeSubalgebra A') K).comp φ = L.incl.comp (algebraMap A' L.FormField) := RingHom.ext fun _ => rfl
  have hyi' : IsIntegral (L.baseChangeSubalgebra A') (L.incl y) := IsIntegral.map_of_comp_eq φ L.incl hφ hyi
  have h2 := hcN _ ((Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral _ _ _ (L.baseChangeSubalgebra A') _).2 hyi')
  have : L.incl (d * y) = (c⁻¹ * L.incl d) * (c * L.incl y) := by rw [map_mul]; field_simp
  rw [this]
  exact mul_mem hdc h2

theorem fgNormalizationOfForm : FGNormalizationOfForm.{u} := fgNormalizationOfForm_of_adjoinHasFormOverSubfield FormsOverSubfield.adjoinHasFormOverSubfield

end Desingularization.SemistableReduction.LevelIdeals
