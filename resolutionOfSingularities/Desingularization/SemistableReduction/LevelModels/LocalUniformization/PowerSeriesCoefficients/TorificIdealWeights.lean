import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinImageAndCharacterTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem span_subset_span_of_le {R₁ R₂ : Subalgebra vk.integer K} (h : R₁ ≤ R₂) {T T' : Set K} (hT : T ⊆ span R₂ T') :
    span R₁ T ⊆ span R₂ T' := by
  intro x hx
  have h1 : x ∈ span R₂ (span R₁ T) := Submodule.subset_span hx
  rw [span_span_of_le h] at h1
  have h2 : span R₂ T ⊆ span R₂ (span R₂ T') := fun y hy => Submodule.span_mono hT hy
  rw [span_span_of_le le_rfl] at h2
  exact h2 h1
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r c M : ℕ} {Q : Set (k × (Fin r → ℤ))} {wt : ExponentLattice r c →+ ℤ}
  {g : Fin M → k × ExponentLattice r c}

theorem mem_torificChartMonoid_of_mem_extendedExponentMonoid {x : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid Q c) : x ∈ torificChartMonoid vk Q wt g := by
  classical
  exact ⟨1, one_pos, {x}, fun _ => 1, 1, one_ne_zero, by simp, fun s hs => Or.inl (by rw [Finset.mem_singleton.1 hs]; exact hx),
    by simp, by simp⟩

theorem div_sub_mem_torificChartMonoid {l : Fin M} {m : k × ExponentLattice r c} (hm : m ∈ extendedExponentMonoid Q c) (hw : wt m.2 = (l : ℕ)) :
    (m.1 / (g l).1, m.2 - (g l).2) ∈ torificChartMonoid vk Q wt g := by
  classical
  exact ⟨1, one_pos, {(m.1 / (g l).1, m.2 - (g l).2)}, fun _ => 1, 1, one_ne_zero, by simp,
    fun s hs => Or.inr ⟨l, m, hm, hw, Finset.mem_singleton.1 hs⟩, by simp, by simp⟩

theorem prod_pow_eq_prod_union_pow_ite {α : Type*} [DecidableEq α] (S T : Finset α) (f : α → k) (e : α → ℕ) :
    ∏ s ∈ S, f s ^ e s = ∏ s ∈ S ∪ T, f s ^ (if s ∈ S then e s else 0) := by
  rw [← Finset.prod_subset (Finset.subset_union_left (s₁ := S) (s₂ := T)) (fun s _ hs => by rw [if_neg hs, pow_zero])]
  exact Finset.prod_congr rfl fun s hs => by rw [if_pos hs]

theorem sum_nsmul_eq_sum_union_nsmul_ite {α Λ : Type*} [DecidableEq α] [AddCommMonoid Λ] (S T : Finset α) (f : α → Λ) (e : α → ℕ) :
    ∑ s ∈ S, e s • f s = ∑ s ∈ S ∪ T, (if s ∈ S then e s else 0) • f s := by
  rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S) (s₂ := T)) (fun s _ hs => by rw [if_neg hs, zero_smul])]
  exact Finset.sum_congr rfl fun s hs => by rw [if_pos hs]

theorem mul_add_mem_torificChartMonoid {x y : k × ExponentLattice r c} (hx : x ∈ torificChartMonoid vk Q wt g) (hy : y ∈ torificChartMonoid vk Q wt g) :
    (x.1 * y.1, x.2 + y.2) ∈ torificChartMonoid vk Q wt g := by
  classical
  obtain ⟨n, hn, S, e, u, hu0, hu, hS, h1, h2⟩ := hx
  obtain ⟨m, hm, T, e', u', hu0', hu', hT, h1', h2'⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, S ∪ T, fun s => m * (if s ∈ S then e s else 0) + n * (if s ∈ T then e' s else 0),
    u ^ m * u' ^ n, mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hu0'), ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow]; exact mul_le_one' (pow_le_one' hu m) (pow_le_one' hu' n)
  · intro s hs
    rcases Finset.mem_union.1 hs with h | h
    exacts [hS s h, hT s h]
  · show (x.1 * y.1) ^ (n * m) = _
    have e1 : (x.1 * y.1) ^ (n * m) = (x.1 ^ n) ^ m * (y.1 ^ m) ^ n := by
      rw [mul_pow, pow_mul, mul_comm n m, pow_mul]
    rw [e1, h1, h1', prod_pow_eq_prod_union_pow_ite S T, prod_pow_eq_prod_union_pow_ite T S, Finset.union_comm T S, mul_pow, mul_pow, ← Finset.prod_pow,
      ← Finset.prod_pow]
    simp only [pow_add, ← pow_mul, Finset.prod_mul_distrib]
    simp only [mul_comm m, mul_comm n]
    ring
  · show (n * m) • (x.2 + y.2) = _
    have e2 : (n * m) • (x.2 + y.2) = m • (n • x.2) + n • (m • y.2) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm m n]
    rw [e2, h2, h2', sum_nsmul_eq_sum_union_nsmul_ite S T, sum_nsmul_eq_sum_union_nsmul_ite T S, Finset.union_comm T S, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [add_smul, smul_smul, smul_smul]

theorem pow_nsmul_mem_torificChartMonoid {x : k × ExponentLattice r c} (hx : x ∈ torificChartMonoid vk Q wt g) (m : ℕ) : (x.1 ^ m, m • x.2) ∈ torificChartMonoid vk Q wt g := by
  obtain ⟨n, hn, S, e, u, hu0, hu, hS, h1, h2⟩ := hx
  refine ⟨n, hn, S, fun s => m * e s, u ^ m, pow_ne_zero _ hu0, by rw [map_pow]; exact pow_le_one' hu m, hS, ?_, ?_⟩
  · show (x.1 ^ m) ^ n = _
    rw [← pow_mul, mul_comm, pow_mul, h1, mul_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun s _ => by rw [← pow_mul, mul_comm]
  · show n • m • x.2 = _
    rw [smul_comm, h2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

theorem one_mem_extendedExponentMonoid_of_one_mem (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ Q) (z : ℤ) : ((1 : k), ((0, 0, z) : ExponentLattice r c)) ∈ extendedExponentMonoid Q c :=
  ⟨one_ne_zero, h1, fun _ => le_rfl⟩
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}

theorem span_torificIdeal_eq_prod_span_weightIdeal {R'' : Subalgebra vk.integer K'} (h : R' ≤ R'') :
    Submodule.span R'' (torificIdeal i μ M R') = ∏ l : Fin M, Submodule.span R'' (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ (l : ℕ) R') := by
  rw [Submodule.prod_span]
  apply SetLike.coe_injective
  show span R'' (span R' _) = span R'' _
  rw [span_span_of_le h]
  congr 1
  ext f
  rw [Set.mem_fintype_prod]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem exists_span_weightIdeal_eq_span_singleton (hB : SpecLocalizationProperties vk) {R'' : Subalgebra vk.integer K'} (hL : IsLocalSubalgebra R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (l : Fin M) :
    ∃ a, a ≠ 0 ∧ Submodule.span R'' (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ (l : ℕ) R') = Submodule.span R'' {a} := by
  classical
  rw [span_torificIdeal_eq_prod_span_weightIdeal h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)] at hj
  exact hB.princ_factor hL hj0 hj

variable (D : HomogeneousLogCoordinates i μ M g R')

theorem character_zero : D.χ 0 = 1 := D.char.1
theorem character_add : ∀ x y, D.χ (x + y) = D.χ x * D.χ y := D.char.2.1
theorem character_ne_zero (x : ExponentLattice D.r D.c) : D.χ x ≠ 0 := character_apply_ne_zero (character_zero D) (character_add D) x

theorem term_ne_zero {x : k × ExponentLattice D.r D.c} (hx : x.1 ≠ 0) : term D.χ x ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).2 hx) (character_ne_zero D _)

theorem term_div (m s : k × ExponentLattice D.r D.c) : term D.χ (m.1 / s.1, m.2 - s.2) = term D.χ m / term D.χ s := by
  unfold term
  rw [map_div₀, character_sub (character_zero D) (character_add D), div_mul_div_comm]

theorem term_pow (x : k × ExponentLattice D.r D.c) (n : ℕ) : term D.χ (x.1 ^ n, n • x.2) = term D.χ x ^ n := by
  unfold term
  rw [map_pow, character_nsmul (character_zero D) (character_add D), mul_pow]

theorem hasWeight_term (x : k × ExponentLattice D.r D.c) : HasWeight i μ (D.wt x.2) (term D.χ x) := by
  obtain ⟨g', e⟩ := D.hwt x.2
  exact ⟨algebraMap k K x.1 * g', by unfold term; rw [e, map_mul, AlgHom.commutes, mul_assoc]⟩

theorem term_mem_span_image_of_weight_eq {R'' : Subalgebra vk.integer K'} (h : R' ≤ R'') {l : ℤ} {S : Set (k × ExponentLattice D.r D.c)}
    (hS : ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = l → ∃ s ∈ S, (m.1 / s.1, m.2 - s.2) ∈ extendedExponentMonoid D.vertexMonoid D.c) {m : k × ExponentLattice D.r D.c}
    (hm : m ∈ extendedExponentMonoid D.vertexMonoid D.c) (hw : D.wt m.2 = l) : term D.χ m ∈ span R'' (term D.χ '' S) := by
  obtain ⟨s, hs, hms⟩ := hS m hm hw
  have hs0 : s.1 ≠ 0 := fun h0 => hms.1 (by show m.1 / s.1 = 0; rw [h0, div_zero])
  have e : term D.χ m = term D.χ (m.1 / s.1, m.2 - s.2) * term D.χ s := by rw [term_div, div_mul_cancel₀ _ (term_ne_zero D hs0)]
  rw [e]
  exact Submodule.smul_mem _ (⟨term D.χ (m.1 / s.1, m.2 - s.2), h (D.mem _ hms)⟩ : R'') (Submodule.subset_span ⟨s, hs, rfl⟩)

theorem span_weightIdeal_eq_span_image_term {R'' : Subalgebra vk.integer K'} (h : R' ≤ R'') (l : ℕ) {S : Set (k × ExponentLattice D.r D.c)}
    (hS1 : ∀ s ∈ S, s ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ D.wt s.2 = l)
    (hS2 : ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = l → ∃ s ∈ S, (m.1 / s.1, m.2 - s.2) ∈ extendedExponentMonoid D.vertexMonoid D.c) :
    span R'' (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l R') = span R'' (term D.χ '' S) := by
  apply subset_antisymm
  · apply span_subset_span_of_le le_rfl
    show span R' _ ⊆ _
    apply span_subset_span_of_le h
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span l _ hf ⟨g', by rw [zpow_natCast]⟩
    refine span_subset_span_of_le (fun x hx => ?_) ?_ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact h hy
    · rintro _ ⟨x, hx, hw, rfl⟩; exact term_mem_span_image_of_weight_eq D h hS2 hx hw
  · refine span_subset_span_of_le le_rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    apply Submodule.subset_span
    obtain ⟨g', e⟩ := hasWeight_term D s
    refine ⟨D.mem s (hS1 s hs).1, g', ?_⟩
    rw [e, (hS1 s hs).2, zpow_natCast]

theorem exists_span_image_eq_span_singleton (hB : SpecLocalizationProperties vk) {R'' : Subalgebra vk.integer K'} (hL : IsLocalSubalgebra R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (S : ℤ → Set (k × ExponentLattice D.r D.c))
    (hS1 : ∀ l, ∀ s ∈ S l, s ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ D.wt s.2 = l)
    (hS2 : ∀ l, ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = l → ∃ s ∈ S l, (m.1 / s.1, m.2 - s.2) ∈ extendedExponentMonoid D.vertexMonoid D.c) (l : Fin M) :
    ∃ s ∈ S (l : ℕ), span R'' (term D.χ '' S (l : ℕ)) = span R'' {term D.χ s} := by
  obtain ⟨a, ha, e⟩ := exists_span_weightIdeal_eq_span_singleton hB hL h hj0 hj l
  have e2 : span R'' (term D.χ '' S (l : ℕ)) = span R'' {a} := by
    rw [← span_weightIdeal_eq_span_image_term D h l (hS1 _) (hS2 _)]
    unfold span; rw [e]
  obtain ⟨t, ⟨s, hs, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
  exact ⟨s, hs, e3⟩

theorem term_div_mem_of_span_eq_span_singleton {R'' : Subalgebra vk.integer K'} (h : R' ≤ R'') {S : Set (k × ExponentLattice D.r D.c)} {l : ℤ}
    (hS2 : ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = l → ∃ s ∈ S, (m.1 / s.1, m.2 - s.2) ∈ extendedExponentMonoid D.vertexMonoid D.c) {s₀ : k × ExponentLattice D.r D.c}
    (hs₀ : s₀.1 ≠ 0)
    (e : span R'' (term D.χ '' S) = span R'' {term D.χ s₀}) {m : k × ExponentLattice D.r D.c} (hm : m ∈ extendedExponentMonoid D.vertexMonoid D.c) (hw : D.wt m.2 = l) :
    term D.χ (m.1 / s₀.1, m.2 - s₀.2) ∈ R'' := by
  have := term_mem_span_image_of_weight_eq D h hS2 hm hw
  rw [e, mem_span_singleton] at this
  obtain ⟨r, hr, e'⟩ := this
  rw [term_div, e', mul_div_cancel_right₀ _ (term_ne_zero D hs₀)]
  exact hr

theorem term_mem_of_mem_torificChartMonoid (hB : SpecLocalizationProperties vk) {N R'' : Subalgebra vk.integer K'} (hN : ∀ x, IsIntegral N x → x ∈ N) (hR : R'' ∈ spec N)
    (h : R' ≤ R'') (gl : Fin M → k × ExponentLattice D.r D.c)
    (hg : ∀ l : Fin M, ∀ m ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt m.2 = (l : ℕ) → term D.χ (m.1 / (gl l).1, m.2 - (gl l).2) ∈ R'')
    {x : k × ExponentLattice D.r D.c} (hx : x ∈ torificChartMonoid vk D.vertexMonoid D.wt gl) : term D.χ x ∈ R'' := by
  obtain ⟨n, hn, S, e, u, -, hu, hS, h1, h2⟩ := hx
  have e1 : term D.χ x ^ n = algebraMap k K' u * ∏ s ∈ S, term D.χ s ^ e s := by
    rw [← term_pow]
    unfold term
    rw [h1, h2, apply_sum_nsmul_eq_prod_pow (character_zero D) (character_add D), map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun s _ => by rw [map_pow, mul_pow]
  have : term D.χ x ^ n ∈ R'' := by
    rw [e1]
    refine R''.mul_mem (R''.algebraMap_mem (⟨u, hu⟩ : vk.integer)) (Subalgebra.prod_mem _ fun s hs => R''.pow_mem ?_ _)
    rcases hS s hs with ht | ⟨l, m, hm, hw, rfl⟩
    · exact h (D.mem s ht)
    · exact hg l m hm hw
  exact mem_of_pow_mem_of_mem_spec hB hN hR hn this

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
