import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealMonomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_radical_singleton_iff (R : Subalgebra g.vE.integer K) (f m : K) :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ a ∈ R, f ^ n = a * m := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  simp only [Set.mem_ofPred_eq, mem_span_singleton_iff_exists_mul]

theorem mem_radical_singleton_trans (R : Subalgebra g.vE.integer K) {x y m : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {y})
    (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m}) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} := by
  rw [mem_radical_singleton_iff] at hx hy ⊢
  obtain ⟨hxR, n, a, ha, hxa⟩ := hx
  obtain ⟨-, n', b, hb, hyb⟩ := hy
  refine ⟨hxR, n * n', a ^ n' * b, R.mul_mem (R.pow_mem ha _) hb, ?_⟩
  rw [pow_mul, hxa, mul_pow, hyb, mul_assoc]

theorem algebraMap_mem_radical_const_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {c c' : g.Eb} (hc1 : g.vE c < 1) (hc' : c' ≠ 0) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap g.Eb K c'} := by
  have hpos : 0 < g.vE c' := pos_iff_ne_zero.mpr ((map_ne_zero g.vE).mpr hc')
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hc1
  rw [mem_radical_singleton_iff]
  refine ⟨algebraMap_mem_subalgebra_of_valuation_le_one g R c hc1.le, N, algebraMap g.Eb K (c ^ N / c'), algebraMap_mem_subalgebra_of_valuation_le_one g R _ ?_, ?_⟩
  · rw [map_div₀, map_pow]; exact (div_le_one hpos).mpr hN.le
  · rw [← map_pow, ← map_mul, div_mul_cancel₀ _ hc']

theorem boundaryConstant_ne_zero {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) : F.ϖ ≠ 0 := by
  intro h
  have h1 := F.nrm
  rw [h, map_zero] at h1
  exact absurd h1.symm (Real.exp_pos _).ne'

theorem valuation_boundaryConstant_lt_one {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) : g.vE F.ϖ < 1 := by
  have h1 : ((g.vE F.ϖ : ℝ≥0) : ℝ) < 1 := by rw [F.nrm]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  exact_mod_cast h1

theorem pullback_eq_span_boundaryConstant {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K F.ϖ} := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R0, h0, hd0, hf⟩
    rw [F.const R0 h0] at hf
    obtain ⟨a, ha, rfl⟩ := (mem_span_singleton_iff_exists_mul R0 _ _).mp hf
    exact (mem_span_singleton_iff_exists_mul R _ _).mpr ⟨a, hd0.1 ha, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨RX, hX, hd, ?_⟩
    rw [F.const RX hX]
    exact mem_span_of_mem RX rfl

theorem radical_span_eq_radical (R : Subalgebra g.vE.integer K) (S : Set K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R S := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_eq]

def logCoordOfRadicalEq {R : Subalgebra g.vE.integer K} {πR πR' : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (h : ∃ ϖ : g.Eb, ϖ ≠ 0 ∧ g.vE ϖ < 1 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap g.Eb K ϖ}) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR' := { C with bdry := h }

theorem logCoordOfRadicalEq_isSemistable_iff {R : Subalgebra g.vE.integer K} {πR πR' : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (h : ∃ ϖ : g.Eb, ϖ ≠ 0 ∧ g.vE ϖ < 1 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap g.Eb K ϖ}) :
    (logCoordOfRadicalEq C h).IsSemistable ↔ C.IsSemistable := Iff.rfl

theorem exists_radical_groundConstantIdealOnBase_eq_radical_const (R : Subalgebra g.vE.integer K) :
    ∃ ϖ : g.Eb, ϖ ≠ 0 ∧ g.vE ϖ < 1 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (groundConstantIdealOnBase g K R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap g.Eb K ϖ} :=
  ⟨g.π, g.π_ne, g.π_lt, radical_span_eq_radical R _⟩

theorem exists_radical_pullback_eq_radical_const {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) :
    ∃ ϖ : g.Eb, ϖ ≠ 0 ∧ g.vE ϖ < 1 ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap g.Eb K ϖ} :=
  ⟨F.ϖ, boundaryConstant_ne_zero F, valuation_boundaryConstant_lt_one F, by rw [pullback_eq_span_boundaryConstant F hX hd]; exact radical_span_eq_radical R _⟩

theorem hasLogCoordinates_pullback_iff {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R :=
  ⟨fun ⟨C⟩ => ⟨logCoordOfRadicalEq C (exists_radical_groundConstantIdealOnBase_eq_radical_const R)⟩, fun ⟨C⟩ => ⟨logCoordOfRadicalEq C (exists_radical_pullback_eq_radical_const F hX hd)⟩⟩

theorem isSemistableAt_pullback_iff {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt (groundConstantIdealOnBase g K) R :=
  ⟨fun ⟨C, hC⟩ => ⟨logCoordOfRadicalEq C (exists_radical_groundConstantIdealOnBase_eq_radical_const R), (logCoordOfRadicalEq_isSemistable_iff C _).mpr hC⟩,
   fun ⟨C, hC⟩ => ⟨logCoordOfRadicalEq C (exists_radical_pullback_eq_radical_const F hX hd), (logCoordOfRadicalEq_isSemistable_iff C _).mpr hC⟩⟩

theorem span_singleton_subset_radical_iff (R : Subalgebra g.vE.integer K) (c m : K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {c} ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} ↔ c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} := by
  constructor
  · intro h; exact h (mem_span_of_mem R rfl)
  · intro h f hf
    obtain ⟨a, ha, rfl⟩ := (mem_span_singleton_iff_exists_mul R _ _).mp hf
    rw [mem_radical_singleton_iff] at h ⊢
    obtain ⟨hc, n, b, hb, hcb⟩ := h
    exact ⟨R.mul_mem ha hc, n, a ^ n * b, R.mul_mem (R.pow_mem ha _) hb, by rw [mul_pow, hcb, mul_assoc]⟩

theorem algebraMap_mem_radical_iff_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {c c' : g.Eb} (hc : c ≠ 0) (hc1 : g.vE c < 1) (hc' : c' ≠ 0)
    (hc1' : g.vE c' < 1) (m : K) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} ↔ algebraMap g.Eb K c' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} :=
  ⟨fun h => mem_radical_singleton_trans R (algebraMap_mem_radical_const_of_valuation_lt_one R hc1' hc) h, fun h => mem_radical_singleton_trans R (algebraMap_mem_radical_const_of_valuation_lt_one R hc1 hc') h⟩

theorem monomials_pullback_eq {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R := by
  ext m
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials
  simp only [Set.mem_ofPred_eq]
  rw [pullback_eq_span_boundaryConstant F hX hd]
  unfold groundConstantIdealOnBase
  rw [span_singleton_subset_radical_iff, span_singleton_subset_radical_iff, algebraMap_mem_radical_iff_of_valuation_lt_one R (boundaryConstant_ne_zero F) (valuation_boundaryConstant_lt_one F) g.π_ne g.π_lt]

theorem isMonomialIdeal_pullback_iff {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R RX : Subalgebra g.vE.integer K} (hX : RX ∈ F.X)
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R RX) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) J R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (groundConstantIdealOnBase g K) J R := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal
  rw [monomials_pullback_eq F hX hd]

theorem numVertices_eq_zero_of_not_isVertical {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (h : ¬ IsVertical g R) :
    C.m = 0 := by
  by_contra hm
  apply h
  unfold IsVertical
  rw [C.maxl]
  refine mem_span_of_mem R (Or.inl ⟨(g.π, 0), ?_, g.π_ne, ?_, ?_⟩)
  · intro s
    simpa using g.π_lt.le
  · intro hq
    have h1 := hq ⟨0, Nat.pos_of_ne_zero hm⟩
    simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h1
    have hpos : 0 < g.vE g.π := pos_iff_ne_zero.mpr ((map_ne_zero g.vE).mpr g.π_ne)
    exact absurd g.π_lt (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]

theorem mem_nonunitsIn_localizationAt_iff (A : Subalgebra g.vE.integer K) (q : Ideal A) (hq : q.IsPrime) (x : K) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) ↔ ∃ a s : A, a ∈ q ∧ s ∉ q ∧ x = (a : K) / (s : K) := by
  have hA : ∀ a : A, (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := fun a => Algebra.subset_adjoin (Or.inl a.2)
  have hI : ∀ s : A, s ∉ q → (s : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := fun s hs => Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  have hs0 : ∀ s : A, s ∉ q → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_rankOneBase A q hq hx
    refine ⟨a, s, ?_, hs, rfl⟩
    by_contra ha
    refine hn ⟨hx, div_ne_zero (hs0 a ha) (hs0 s hs), ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem (hA s) (hI a ha)
  · rintro ⟨a, s, ha, hs, rfl⟩
    refine ⟨by rw [div_eq_mul_inv]; exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem (hA a) (hI s hs), ?_⟩
    rintro ⟨-, h0, hi⟩
    refine not_isUnitIn_localizationAt_of_mem_base A q hq a ha ⟨hA a, fun h => h0 (by rw [h, zero_div]), ?_⟩
    have : (a : K)⁻¹ = ((a : K) / (s : K))⁻¹ * (s : K)⁻¹ := by
      rw [inv_div, div_eq_mul_inv, mul_assoc, mul_comm (a : K)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hs0 s hs), one_mul]
    rw [this]
    exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem hi (hI s hs)

theorem exists_submodule_eq_nonunitsIn_of_mem_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) :
    ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨q, hq, rfl⟩ := h
  have hs0 : ∀ s : A, s ∉ q → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  refine ⟨{ carrier := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q), zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    rw [mem_nonunitsIn_localizationAt_iff A q hq] at hx hy ⊢
    obtain ⟨a, s, ha, hs, rfl⟩ := hx
    obtain ⟨b, t, hb, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb),
      fun h => (hq.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]
  · rw [mem_nonunitsIn_localizationAt_iff A q hq]
    exact ⟨0, 1, q.zero_mem, hq.ne_top ∘ (Ideal.eq_top_iff_one q).2, by simp⟩
  · intro r x hx
    rw [mem_nonunitsIn_localizationAt_iff A q hq] at hx ⊢
    obtain ⟨a, s, ha, hs, rfl⟩ := hx
    obtain ⟨c, u, hu, hr⟩ := exists_eq_div_of_mem_localizationAt_of_rankOneBase A q hq r.2
    refine ⟨c * a, u * s, q.mul_mem_left _ ha, fun h => (hq.mem_or_mem h).elim hu hs, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, hr]
    push_cast
    field_simp [hs0 s hs, hs0 u hu]

end
end Desingularization.SemistableReduction.LevelIdeals
