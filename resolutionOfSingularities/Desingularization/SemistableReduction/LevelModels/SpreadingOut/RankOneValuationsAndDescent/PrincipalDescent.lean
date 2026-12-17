import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_of_mul_eq_of_mem_nonunitsIn_localizationAt {A : Subalgebra g.vE.integer K} {p : Ideal A} {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) {a b : A} (hb : b ∉ p) (hxb : x * b = a) : a ∈ p := by
  by_contra ha
  have ha0 : (a : K) ≠ 0 := fun h0 => ha (by rw [show a = 0 from Subtype.ext h0]; exact p.zero_mem)
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  have hxe : x = a / b := (eq_div_iff hb0).2 hxb
  refine hx.2 ⟨hx.1, by rw [hxe]; exact div_ne_zero ha0 hb0, ?_⟩
  rw [hxe, inv_div, div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2)) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

theorem add_mem_nonunitsIn_localizationAt_of_isPrime {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) {x y : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :
    x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  obtain ⟨a, b, hb, hxb⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp hx.1
  obtain ⟨a', b', hb', hyb⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp hy.1
  have ha := mem_of_mul_eq_of_mem_nonunitsIn_localizationAt hx hb hxb
  have ha' := mem_of_mul_eq_of_mem_nonunitsIn_localizationAt hy hb' hyb
  refine ⟨Subalgebra.add_mem _ hx.1 hy.1, fun ⟨_, h0, hi⟩ => ?_⟩
  obtain ⟨d, c, hc, hdc⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp hi
  have hinv : (x + y)⁻¹ * (x + y) = 1 := inv_mul_cancel₀ h0
  have hK : (c : K) * (b * b') = d * (a * b' + a' * b) := by
    rw [← hdc, ← hxb, ← hyb]
    linear_combination (-(c : K) * b * b') * hinv
  have hA : c * (b * b') = d * (a * b' + a' * b) := Subtype.ext (by push_cast; exact hK)
  have hmem : c * (b * b') ∈ p :=
    hA ▸ p.mul_mem_left _ (p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_right _ ha'))
  rcases hp.mem_or_mem hmem with h | h
  · exact hc h
  rcases hp.mem_or_mem h with h | h
  · exact hb h
  · exact hb' h

theorem mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn (R : Subalgebra g.vE.integer K) {a b : K} (ha : a ∈ R) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    a * b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : b⁻¹ = a * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul h0), one_mul]
  rw [this]
  exact R.mul_mem ha hi

theorem FunctionFieldForm.formUniformizer_mem_nonUnits_of_isVertical (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) :
    L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  have hpisR : L.formUniformizer ∈ L.comapSubalgebra R := by
    show L.incl L.formUniformizer ∈ R
    rw [L.embedding_formUniformizer_eq_uniformizer]
    exact R.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer)
  refine ⟨hpisR, fun ⟨_, h0, hi⟩ => hV.2 ⟨hV.1, (map_ne_zero _).2 g.π_ne, ?_⟩⟩
  have hπ0 : 0 < g.vE g.π := by
    rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]
    exact g.π_ne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hπ0 L.lt
  have hz1 : g.vE (L.ϖ ^ k / g.π) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hk.le zero_le
  have hR : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
    have : L.incl L.formUniformizer⁻¹ ∈ R := hi
    rwa [map_inv₀, L.embedding_formUniformizer_eq_uniformizer] at this
  have heq : (algebraMap g.Eb K g.π)⁻¹ =
      algebraMap g.Eb K (L.ϖ ^ k / g.π) * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ k := by
    have hϖ0 : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have hπ0' : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
    rw [map_div₀, map_pow, inv_pow]
    field_simp
  rw [heq]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hz1⟩ : g.vE.integer)) (R.pow_mem hR k)
end

theorem principalDescent : PrincipalDescent.{u} := by
  intro kk _ g K _ _ L R hV hP hadd s f hsf
  have hO : L.subfieldIntegers ⊆ L.comapSubalgebra R := by
    rintro y ⟨z, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]
    exact R.algebraMap_mem (⟨z, hle⟩ : g.vE.integer)
  obtain ⟨hmax, -, -, -⟩ :=
    extendedMaximalIdealIsMaximal_of_linearDisjointSymm existsFreeBasisStartingWithOne linearDisjoint_symm kk g K L (L.comapSubalgebra R) hO (L.formUniformizer_mem_nonUnits_of_isVertical R hV) hadd
  have hRl : R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra (L.comapSubalgebra R)) (L.extendedMaximalIdeal (L.comapSubalgebra R)) := hP
  have hr : ∀ t ∈ s, ∃ q ∈ R, L.incl t = q * f := fun t ht => by
    have h1 : L.incl t ∈ L.spanImage R (s : Set L.formField) :=
      Submodule.subset_span (⟨t, ht, rfl⟩ : L.incl t ∈ L.incl '' (s : Set L.formField))
    rw [hsf] at h1
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (show L.incl t ∈ Submodule.span R {f} from h1)
    exact ⟨q, q.2, hq.symm⟩
  choose! r hrR hrf using hr
  by_cases hf : f = 0
  · refine ⟨0, ?_⟩
    have hs0 : ∀ t ∈ (s : Set L.formField), t = 0 := fun t ht => by
      have := hrf t ht
      rw [hf, mul_zero] at this
      exact L.incl.injective (by rw [this, map_zero])
    show (Submodule.span (L.comapSubalgebra R) (s : Set L.formField) : Set L.formField) = Submodule.span (L.comapSubalgebra R) {(0 : L.formField)}
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.span_eq_bot.2 hs0]
  · have hex : ∃ t ∈ s, r t ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
      by_contra hno
      push_neg at hno
      have key : ∀ z ∈ Submodule.span R (L.incl '' (s : Set L.formField)),
          ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R, z = q * f := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨t, ht, rfl⟩ := hz
          exact ⟨r t, hno t ht, hrf t ht⟩
        | zero => exact ⟨0, ⟨R.zero_mem, fun ⟨_, h0, _⟩ => h0 rfl⟩, by simp⟩
        | add z z' _ _ hz hz' =>
          obtain ⟨q, hq, rfl⟩ := hz
          obtain ⟨q', hq', rfl⟩ := hz'
          refine ⟨q + q', ?_, by ring⟩
          rw [hRl] at hq hq' ⊢
          exact add_mem_nonunitsIn_localizationAt_of_isPrime hmax.isPrime hq hq'
        | smul a z _ hz =>
          obtain ⟨q, hq, rfl⟩ := hz
          exact ⟨a * q, mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn R a.2 hq, by show (a : K) * (q * f) = _; ring⟩
      have hfm : f ∈ Submodule.span R (L.incl '' (s : Set L.formField)) := by
        have : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} := Submodule.subset_span rfl
        rw [← hsf] at this
        exact this
      obtain ⟨q, hq, hqf⟩ := key f hfm
      have hq1 : q = 1 := by
        have : (1 - q) * f = 0 := by rw [sub_mul, one_mul, ← hqf, sub_self]
        rcases mul_eq_zero.1 this with h | h
        · exact (sub_eq_zero.1 h).symm
        · exact absurd h hf
      rw [hq1] at hq
      exact hq.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    obtain ⟨t, ht, htu⟩ := hex
    obtain ⟨ht0, htinv⟩ : r t ≠ 0 ∧ (r t)⁻¹ ∈ R := by
      by_contra hc
      exact htu ⟨hrR t ht, fun ⟨_, h0, hi⟩ => hc ⟨h0, hi⟩⟩
    have hinclt : L.incl t ≠ 0 := by
      rw [hrf t ht]
      exact mul_ne_zero ht0 hf
    have ht0' : t ≠ 0 := fun h => hinclt (by rw [h, map_zero])
    refine ⟨t, ?_⟩
    show (Submodule.span (L.comapSubalgebra R) (s : Set L.formField) : Set L.formField) = Submodule.span (L.comapSubalgebra R) {t}
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 fun t' ht' => ?_
      have hq : t' / t ∈ L.comapSubalgebra R := by
        show L.incl (t' / t) ∈ R
        rw [map_div₀, hrf t' ht', hrf t ht, mul_div_mul_right _ _ hf, div_eq_mul_inv]
        exact R.mul_mem (hrR t' ht') htinv
      exact Submodule.mem_span_singleton.2
        ⟨⟨t' / t, hq⟩, by show t' / t * t = t'; exact div_mul_cancel₀ t' ht0'⟩
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ht))

end Desingularization.SemistableReduction.LevelSubrings
