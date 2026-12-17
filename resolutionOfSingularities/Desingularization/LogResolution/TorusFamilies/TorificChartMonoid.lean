import Desingularization.LogResolution.TorusFamilies.AdjoinCharacters
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem spanIn_subset_spanIn {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) {T T' : Set K} (hT : T ⊆ Desingularization.LogRegularModels.spanIn R₂ T') :
    Desingularization.LogRegularModels.spanIn R₁ T ⊆ Desingularization.LogRegularModels.spanIn R₂ T' := by
  intro x hx
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R₂ (Desingularization.LogRegularModels.spanIn R₁ T) := Submodule.subset_span hx
  rw [spanIn_spanIn h] at h1
  have h2 : Desingularization.LogRegularModels.spanIn R₂ T ⊆ Desingularization.LogRegularModels.spanIn R₂ (Desingularization.LogRegularModels.spanIn R₂ T') := fun y hy => Submodule.span_mono hT hy
  rw [spanIn_spanIn le_rfl] at h2
  exact h2 h1
end

theorem mem_torificChartMonoid_of_mem_extendedMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c) : x ∈ torificChartMonoid Q wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inl hx)⟩

theorem add_mem_torificChartMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x y : ExponentLattice r c} (hx : x ∈ torificChartMonoid Q wt g) (hy : y ∈ torificChartMonoid Q wt g) : x + y ∈ torificChartMonoid Q wt g := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  have e1 : (n * m) • x = m • n • x := by rw [smul_smul, mul_comm]
  have e2 : (n * m) • y = n • m • y := by rw [smul_smul]
  rw [smul_add, e1, e2]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hx m) (AddSubmonoid.nsmul_mem _ hy n)

theorem nsmul_mem_torificChartMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x : ExponentLattice r c} (hx : x ∈ torificChartMonoid Q wt g) (m : ℕ) : m • x ∈ torificChartMonoid Q wt g := by
  obtain ⟨n, hn, hx⟩ := hx
  exact ⟨n, hn, by rw [smul_comm]; exact AddSubmonoid.nsmul_mem _ hx m⟩

theorem mk_zero_zero_mem_extendedMonoid {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (z : ℤ) : ((0, 0, z) : ExponentLattice r c) ∈ extendedMonoid Q c :=
  ⟨Q.zero_mem, fun _ => le_rfl⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem span_torificIdeal_eq_prod {R'' : Subalgebra k K'} (h : R' ≤ R'') :
    Submodule.span R'' (torificIdeal i μ M R') = ∏ l : Fin M, Submodule.span R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R') := by
  rw [Submodule.prod_span]
  apply SetLike.coe_injective
  show Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogRegularModels.spanIn R' _) = Desingularization.LogRegularModels.spanIn R'' _
  rw [spanIn_spanIn h]
  congr 1
  ext f
  rw [Set.mem_fintype_prod]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem exists_span_weightIdeal_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (l : Fin M) :
    ∃ a, a ≠ 0 ∧ Submodule.span R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R') = Submodule.span R'' {a} := by
  classical
  rw [span_torificIdeal_eq_prod h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)] at hj
  exact hB.princ_factor hL hj0 hj

variable (D : HomogeneousLogCoords i μ M g R')

theorem homogeneousLogCoords_character_zero : D.χ 0 = 1 := D.char.1
theorem homogeneousLogCoords_character_add : ∀ x y, D.χ (x + y) = D.χ x * D.χ y := D.char.2.1
theorem homogeneousLogCoords_character_ne_zero (x : ExponentLattice D.r D.c) : D.χ x ≠ 0 := character_ne_zero (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D) x

theorem character_mem_spanIn_image {R'' : Subalgebra k K'} (h : R' ≤ R'') {l : ℤ} {S : Set (ExponentLattice D.r D.c)}
    (hS : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c)
    (hw : D.wt m = l) : D.χ m ∈ Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  obtain ⟨s, hs, hms⟩ := hS m hm hw
  have e : D.χ m = D.χ (m - s) * D.χ s := by rw [← homogeneousLogCoords_character_add D, sub_add_cancel]
  rw [e]
  exact Submodule.smul_mem _ (⟨D.χ (m - s), h (D.mem _ hms)⟩ : R'') (Submodule.subset_span ⟨s, hs, rfl⟩)

theorem spanIn_weightIdeal_eq {R'' : Subalgebra k K'} (h : R' ≤ R'') (l : ℕ) {S : Set (ExponentLattice D.r D.c)}
    (hS1 : ∀ s ∈ S, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) :
    Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ l R') = Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_spanIn le_rfl
    show Desingularization.LogRegularModels.spanIn R' _ ⊆ _
    apply spanIn_subset_spanIn h
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span l _ hf ⟨g', by rw [zpow_natCast]⟩
    refine spanIn_subset_spanIn (fun x hx => ?_) ?_ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact h hy
    · rintro _ ⟨x, hx, hw, rfl⟩; exact character_mem_spanIn_image D h hS2 hx hw
  · refine spanIn_subset_spanIn le_rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    apply Submodule.subset_span
    obtain ⟨g', e⟩ := D.hwt s
    refine ⟨D.mem s (hS1 s hs).1, g', ?_⟩
    rw [e, (hS1 s hs).2, zpow_natCast]

theorem exists_spanIn_image_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (S : ℤ → Set (ExponentLattice D.r D.c))
    (hS1 : ∀ l, ∀ s ∈ S l, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ l, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S l, m - s ∈ extendedMonoid D.Q D.c) (l : Fin M) :
    ∃ s ∈ S (l : ℕ), Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {D.χ s} := by
  obtain ⟨a, ha, e⟩ := exists_span_weightIdeal_eq_singleton hB hL h hj0 hj l
  have e2 : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {a} := by
    rw [← spanIn_weightIdeal_eq D h l (hS1 _) (hS2 _)]
    unfold Desingularization.LogRegularModels.spanIn; rw [e]
  obtain ⟨t, ⟨s, hs, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
  exact ⟨s, hs, e3⟩

theorem character_sub_mem_of_spanIn_eq_singleton {R'' : Subalgebra k K'} (h : R' ≤ R'') {S : Set (ExponentLattice D.r D.c)} {l : ℤ}
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {s₀ : ExponentLattice D.r D.c}
    (e : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) = Desingularization.LogRegularModels.spanIn R'' {D.χ s₀}) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c) (hw : D.wt m = l) :
    D.χ (m - s₀) ∈ R'' := by
  have := character_mem_spanIn_image D h hS2 hm hw
  rw [e, mem_spanIn_singleton] at this
  obtain ⟨r, hr, e'⟩ := this
  rw [character_sub (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D), e', mul_div_cancel_right₀ _ (homogeneousLogCoords_character_ne_zero D _)]
  exact hr

theorem character_mem_of_mem_torificChartMonoid (hB : LocalizationAxioms k) {N R'' : Subalgebra k K'} (hN : ∀ x, IsIntegral N x → x ∈ N) (hR : R'' ∈ Desingularization.LogRegularModels.spec N)
    (h : R' ≤ R'') (gl : Fin M → ExponentLattice D.r D.c)
    (hg : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'')
    {x : ExponentLattice D.r D.c} (hx : x ∈ torificChartMonoid D.Q D.wt gl) : D.χ x ∈ R'' := by
  obtain ⟨n, hn, hx⟩ := hx
  have : D.χ (n • x) ∈ R'' := character_mem_of_mem_closure (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D) (by
    rintro t (ht | ⟨l, m, hm, hw, rfl⟩)
    · exact h (D.mem t ht)
    · exact hg l m hm hw) hx
  rw [character_nsmul (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D)] at this
  exact mem_of_pow_mem_of_mem_spec hB hN hR hn this

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood
