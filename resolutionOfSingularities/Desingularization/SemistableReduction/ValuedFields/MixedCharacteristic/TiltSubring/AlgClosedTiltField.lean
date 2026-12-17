import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.TiltSubfieldCompleteness
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.AlgClosedOfComparison
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {Ωb : Type u} [Field Ωb] [CharP Ωb p] [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

abbrev integersModP (p : ℕ) (w : Valuation Ω ℝ≥0) : Type u := w.integer ⧸ Ideal.span {(p : w.integer)}

theorem mk_eq_iff (a b : w.integer) :
    (Ideal.Quotient.mk (Ideal.span {(p : w.integer)}) a = Ideal.Quotient.mk _ b) ↔ w ((a : Ω) - b) ≤ w (p : Ω) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, (Valuation.integer.integers w).dvd_iff_le]
  rw [map_natCast]
  rfl

noncomputable def sharpModP (T : IsTilt p w wb sh) : wb.integer →+* integersModP p w where
  toFun z := Ideal.Quotient.mk _ ⟨sh z, T.sharp_le_one z.2⟩
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (map_one sh))
  map_mul' x y := by
    rw [← map_mul (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (map_mul sh _ _))
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext T.sharp_zero)
  map_add' x y := by
    rw [← map_add (Ideal.Quotient.mk _), mk_eq_iff]
    exact T.add_le x y x.2 y.2

theorem sharpMod_apply (T : IsTilt p w wb sh) (z : wb.integer) :
    sharpModP T z = Ideal.Quotient.mk _ ⟨sh z, T.sharp_le_one z.2⟩ := rfl

def inclusionSubring (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (F : IntermediateField k Ω) :
    (subringValuation T hp F).integer →+* wb.integer where
  toFun z := ⟨((z : tiltSubring T hp F) : Ωb), z.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def inclusionField (k : Type u) [Field k] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : (w.comap (algebraMap k Ω)).integer →+* w.integer where
  toFun c := ⟨algebraMap k Ω (c : k), c.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

noncomputable def absoluteGaloisGroup (p : ℕ) (k : Type u) [Field k] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    (w.comap (algebraMap k Ω)).integer →+* integersModP p w :=
  (Ideal.Quotient.mk _).comp (inclusionField k w)

theorem roots_bot [IsAlgClosed k] : ∀ a ∈ (⊥ : IntermediateField k Ω), ∃ b ∈ (⊥ : IntermediateField k Ω), b ^ p = a := by
  intro a ha
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
  exact ⟨algebraMap k Ω d, IntermediateField.algebraMap_mem _ d, by rw [← map_pow, hd]⟩

theorem tiltMap_mem (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0)
    (z : (subringValuation T hp (⊥ : IntermediateField k Ω)).integer) :
    (sharpModP T).comp (inclusionSubring T hp ⊥) z ∈ (absoluteGaloisGroup p k w).range := by
  obtain ⟨c, hc, h⟩ := (MemTiltSubring.sharp z.1.2) (w (p : Ω)) (pos_iff_ne_zero.2 hp0)
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hc
  have hc1 : w (algebraMap k Ω c) ≤ 1 := by
    have e : algebraMap k Ω c = sh z.1.1 - (sh z.1.1 - algebraMap k Ω c) := by ring
    rw [e]
    exact (w.map_sub _ _).trans (max_le (T.sharp_le_one z.2) (h.le.trans hp.le))
  refine ⟨⟨c, hc1⟩, ?_⟩
  refine ((mk_eq_iff _ _).2 ?_).symm
  exact h.le

theorem tiltField_isAlgClosed [IsAlgClosed k] (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) :
    IsAlgClosed (tiltSubring T hp (⊥ : IntermediateField k Ω)) := by
  obtain ⟨ϖ, hϖ, hϖp⟩ := exists_sharp_eq T (roots_bot (p := p) (k := k) (Ω := Ω))
    (show (p : Ω) ∈ (⊥ : IntermediateField k Ω) from natCast_mem _ p)
  have hvϖ : subringValuation T hp ⊥ ⟨ϖ, hϖ⟩ = w (p : Ω) := by rw [subfieldValuation_apply, ← T.isom, hϖp]
  refine TiltAlgClosed.isAlgClosed_of_comparison (Ω := k) (w := w.comap (algebraMap k Ω))
    (OF := (subringValuation T hp (⊥ : IntermediateField k Ω)).integer) (OΩ := (w.comap (algebraMap k Ω)).integer)
    (A := (absoluteGaloisGroup p k w).range) (tiltSubfield_completeSpace T hp hp0) (Valuation.integer.integers _) (Valuation.integer.integers _)
    (((sharpModP T).comp (inclusionSubring T hp ⊥)).codRestrict _ (tiltMap_mem T hp hp0)) (absoluteGaloisGroup p k w).rangeRestrict ?_
    (absoluteGaloisGroup p k w).rangeRestrict_surjective ⟨ϖ, hϖ⟩ (by rw [hvϖ]; exact hp) ?_ ?_ ?_
  · rintro ⟨_, c, rfl⟩
    obtain ⟨z, hz, hzc⟩ := exists_sharp_eq T (roots_bot (p := p) (k := k) (Ω := Ω))
      (IntermediateField.algebraMap_mem (⊥ : IntermediateField k Ω) (c : k))
    have hz1 : wb z ≤ 1 := by rw [← T.isom, hzc]; exact c.2
    refine ⟨⟨⟨z, hz⟩, hz1⟩, Subtype.ext ?_⟩
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hzc)
  · intro x hx
    have h1 : sharpModP T (inclusionSubring T hp ⊥ x) = 0 := congrArg Subtype.val hx
    rw [sharpMod_apply, ← map_zero (Ideal.Quotient.mk _), mk_eq_iff] at h1
    rw [hvϖ]
    have h2 : w (sh x.1.1) ≤ w (p : Ω) := by
      have h3 : w (sh x.1.1 - 0) ≤ w (p : Ω) := h1
      rwa [sub_zero] at h3
    rw [T.isom] at h2
    exact h2
  · intro x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hp0) hx
    refine ⟨n, Subtype.ext ?_⟩
    have : absoluteGaloisGroup p k w (x ^ n) = 0 := by
      rw [← map_zero (Ideal.Quotient.mk _)]
      refine (mk_eq_iff _ _).2 ?_
      have e : w ((inclusionField k w (x ^ n) : Ω) - ((0 : w.integer) : Ω)) = (w.comap (algebraMap k Ω)) (x : k) ^ n := by
        simp [inclusionField]
      rw [e]
      exact hn.le
    simpa using this
  · intro d hd x
    obtain ⟨c, hc, hcx⟩ := valuation_tiltSubfield T x.2
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hc
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    obtain ⟨z, hz, hze⟩ := exists_sharp_eq T (roots_bot (p := p) (k := k) (Ω := Ω))
      (IntermediateField.algebraMap_mem (⊥ : IntermediateField k Ω) e)
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [subfieldValuation_apply, subfieldValuation_apply, ← hcx, ← T.isom, hze, ← map_pow, ← map_pow, he]

theorem tiltField_isAlgClosedNontrivialCountableValued (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (subringValuation T hp (⊥ : IntermediateField k Ω)) := by
  obtain ⟨hac, -, hcount⟩ := hG
  refine ⟨tiltField_isAlgClosed T hp hp0, ?_, ?_⟩
  · obtain ⟨ϖ, hϖ, hϖp⟩ := exists_sharp_eq T (roots_bot (p := p) (k := k) (Ω := Ω))
      (show (p : Ω) ∈ (⊥ : IntermediateField k Ω) from natCast_mem _ p)
    have hvϖ : subringValuation T hp ⊥ ⟨ϖ, hϖ⟩ = w (p : Ω) := by rw [subfieldValuation_apply, ← T.isom, hϖp]
    exact ⟨⟨ϖ, hϖ⟩, by rw [hvϖ]; exact hp0, by rw [hvϖ]; exact hp.ne⟩
  · refine hcount.mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc, h⟩ := valuation_tiltSubfield T z.2
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hc
    exact ⟨c, h⟩

theorem range_tiltField [IsAlgClosed k] (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) :
    Set.range (subringValuation T hp (⊥ : IntermediateField k Ω)) = Set.range (w.comap (algebraMap k Ω)) := by
  rw [range_subfieldValuation T hp roots_bot]
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c, rfl⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure
