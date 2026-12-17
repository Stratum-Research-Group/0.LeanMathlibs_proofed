import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationNonunits
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_localizationAt_of_mem_rankOneBase {A : Subalgebra g.vE.integer K} (p : Ideal A) {x : K} (hx : x ∈ A) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt_rankOneBase {A : Subalgebra g.vE.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem algebraMap_valuedField_mem_subalgebra_of_valuation_le_one (A : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ A :=
  A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem algebraMap_mem_of_valuation_lt_one_of_isVertical {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime)
    (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) {c : g.Eb} (hc : g.vE c < 1) :
    (⟨algebraMap g.Eb K c, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A hc.le⟩ : A) ∈ p := by
  have hπp : (⟨algebraMap g.Eb K g.π, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A g.π_lt.le⟩ : A) ∈ p := by
    by_contra hn
    apply hV.2
    refine ⟨hV.1, (map_ne_zero _).2 g.π_ne, inv_mem_localizationAt_rankOneBase hn⟩
  have hπpos : 0 < g.vE g.π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 g.π_ne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπpos hc
  have hw : g.vE (c ^ N / g.π) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one hπpos).2 hN.le
  have : (⟨algebraMap g.Eb K c, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A hc.le⟩ : A) ^ N =
      ⟨algebraMap g.Eb K g.π, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A g.π_lt.le⟩ * ⟨algebraMap g.Eb K (c ^ N / g.π), algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A hw⟩ := by
    apply Subtype.ext
    show algebraMap g.Eb K c ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K (c ^ N / g.π)
    rw [← map_pow, ← map_mul]
    congr 1
    have := g.π_ne
    field_simp
  exact hp.mem_of_pow_mem N (this ▸ p.mul_mem_right _ hπp)

def IsFractionWithNumeratorIn {A : Subalgebra g.vE.integer K} (p : Ideal A) (z : K) : Prop := ∃ a b : A, b ∉ p ∧ a ∈ p ∧ z * b = a

theorem isFractionWithNumeratorIn_zero {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) : IsFractionWithNumeratorIn p 0 :=
  ⟨0, 1, (Ideal.ne_top_iff_one p).1 hp.ne_top, p.zero_mem, by simp⟩

theorem isFractionWithNumeratorIn_add {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) {z w : K} (hz : IsFractionWithNumeratorIn p z)
    (hw : IsFractionWithNumeratorIn p w) : IsFractionWithNumeratorIn p (z + w) := by
  obtain ⟨a, b, hb, ha, h⟩ := hz
  obtain ⟨a', b', hb', ha', h'⟩ := hw
  refine ⟨a * b' + a' * b, b * b', fun hm => (hp.mem_or_mem hm).elim hb hb',
    p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_right _ ha'), ?_⟩
  push_cast; rw [← h, ← h']; ring

theorem isFractionWithNumeratorIn_mul {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) {z x : K} (hz : IsFractionWithNumeratorIn p z)
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : IsFractionWithNumeratorIn p (x * z) := by
  obtain ⟨a, b, hb, ha, h⟩ := hz
  obtain ⟨a', b', hb', h'⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp hx
  refine ⟨a' * a, b' * b, fun hm => (hp.mem_or_mem hm).elim hb' hb, p.mul_mem_left _ ha, ?_⟩
  push_cast; rw [← h, ← h']; ring

theorem isFractionWithNumeratorIn_sum {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) {N : ℕ} (f : Fin N → K)
    (hf : ∀ i, IsFractionWithNumeratorIn p (f i)) : IsFractionWithNumeratorIn p (∑ i, f i) :=
  Finset.sum_induction f (IsFractionWithNumeratorIn p) (fun _ _ ha hb => isFractionWithNumeratorIn_add hp ha hb) (isFractionWithNumeratorIn_zero hp) fun i _ => hf i

variable (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem FunctionFieldForm.isPrime_comap_restrictSubalgebraHom (hp : p.IsPrime) : (p.comap (L.restrictSubalgebraHom A)).IsPrime := by
  have := hp; exact Ideal.comap_isPrime _ _

theorem FunctionFieldForm.inclusion_mem_localizationAt_of_mem_localizationAt_restrict (hp : p.IsPrime) {s : L.FormField} (hs : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))) :
    L.incl s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
  have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) ≤ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_localizationAt_of_mem_rankOneBase p hx
    · show L.incl (b : L.FormField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
      rw [map_inv₀]
      exact inv_mem_localizationAt_rankOneBase (b := L.restrictSubalgebraHom A b) hb
  exact this hs

theorem FunctionFieldForm.isFractionWithNumeratorIn_of_mem_extendedMaxIdeal (hp : p.IsPrime) (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (z : L.baseChangeSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))))
    (hz : z ∈ L.extendedMaxIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)))) : IsFractionWithNumeratorIn p z := by
  obtain ⟨n, c, t, h1, h2, h3, hzr⟩ := L.hasMaximalRepresentation_of_mem_extendedMaxIdeal _ z hz
  rw [hzr]
  refine isFractionWithNumeratorIn_sum hp _ fun i => ?_
  rcases h3 i with hn | hlt
  · obtain ⟨a, b, hb, ha, h⟩ := exists_mul_mem_of_mem_nonunitsIn_localizationAt (L.isPrime_comap_restrictSubalgebraHom hp) hn
    have ht : IsFractionWithNumeratorIn p (L.incl (t i)) :=
      ⟨L.restrictSubalgebraHom A a, L.restrictSubalgebraHom A b, hb, ha, by show L.incl (t i) * L.incl b = L.incl a; rw [← map_mul, h]⟩
    exact isFractionWithNumeratorIn_mul hp ht (mem_localizationAt_of_mem_rankOneBase p (algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A (h1 i)))
  · have hc : IsFractionWithNumeratorIn p (algebraMap g.Eb K (c i)) :=
      ⟨⟨algebraMap g.Eb K (c i), algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A (h1 i)⟩, 1, (Ideal.ne_top_iff_one p).1 hp.ne_top,
        algebraMap_mem_of_valuation_lt_one_of_isVertical hp hV hlt, by simp⟩
    rw [mul_comm]
    exact isFractionWithNumeratorIn_mul hp hc (L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp (h2 i))
end

end Desingularization.SemistableReduction.LevelIdeals
