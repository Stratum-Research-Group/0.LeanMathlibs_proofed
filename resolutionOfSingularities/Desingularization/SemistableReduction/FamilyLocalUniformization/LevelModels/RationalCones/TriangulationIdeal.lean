import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk]

theorem exists_nat_weight_add_nonneg {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ)))
    (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ) : ∃ k : ℕ, ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k := by
  refine ⟨∑ j, ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs, fun j s hs w hw => ?_⟩
  have h1 : (ω j w).natAbs ≤ ∑ w ∈ s, (ω j w).natAbs :=
    Finset.single_le_sum (f := fun w => (ω j w).natAbs) (fun _ _ => Nat.zero_le _) hw
  have h2 : ∑ w ∈ s, (ω j w).natAbs ≤ ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs :=
    Finset.single_le_sum (f := fun s => ∑ w ∈ s, (ω j w).natAbs) (fun _ _ => Nat.zero_le _) hs
  have h3 : ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs ≤ ∑ j, ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs :=
    Finset.single_le_sum (f := fun j => ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h4 : (((ω j w).natAbs : ℕ) : ℤ) ≤ ((∑ j, ∑ s ∈ T j, ∑ w ∈ s, (ω j w).natAbs : ℕ) : ℤ) := by
    exact_mod_cast h1.trans (h2.trans h3)
  have h5 : -(ω j w) ≤ (((ω j w).natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact neg_le_abs _
  omega

theorem algebraMap_uniformizer_mem (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    algebraMap g.Eb K g.π ∈ R :=
  R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)

theorem span_subset_of_subset {K : Type u} [Field K] {k : Type u} [Field k] {vk : Valuation k NNReal} [Algebra k K]
    (R : Subalgebra vk.integer K) (S : Set K) (h : S ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ⊆ R := by
  intro x hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
  induction hx using Submodule.span_induction with
  | mem x h' => exact h h'
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem one_mem_monomials (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨?_, 1, ?_⟩⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R) hf
  · rw [pow_one]
    have hfR : f ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R) hf
    have : f = (⟨f, hfR⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isMonomialIdeal_of_isTriangulationIdeal {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {n : ℕ} {r : Fin n → ℕ} {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {c k : ℕ} {cellAt : Subalgebra g.vE.integer K → Fin n} {ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)}
    {𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal V L₂ L T ω c k cellAt ev 𝔨) :
    ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) 𝔨 R := by
  intro R hR
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rw [(h R hR).2 hv]
    apply Set.Subset.antisymm
    · apply Submodule.span_mono
      intro f hf
      exact ⟨Submodule.subset_span hf, hf.1.1⟩
    · intro x hx
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx ⊢
      exact (Submodule.span_le.mpr (by rintro y ⟨hy, _⟩; exact hy)) hx
  · rw [(h R hR).1 hv]
    apply Set.Subset.antisymm
    · intro x hx
      have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨R.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_monomials g R⟩)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (fun y hy => hy.1)

theorem mem_span_singleton_iff_exists_mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (R : Subalgebra A B) (m y : B) :
    y ∈ (Submodule.span R {m} : Set B) ↔ ∃ a ∈ R, y = a * m := by
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def]; rfl⟩

private theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_uniformizer {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ :=
  (L.base L.ϖ L.mem).choose_spec

theorem algebraMap_mem_subalgebra (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) (e : g.Eb)
    (he : g.vE e ≤ 1) : algebraMap g.Eb K e ∈ R :=
  R.algebraMap_mem (⟨e, he⟩ : g.vE.integer)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.exists_uniformizer_pow_eq_mul {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    ∃ (N : ℕ) (e : g.Eb), g.vE e ≤ 1 ∧ L.ϖ ^ N = g.π * e := by
  have hpos : 0 < g.vE g.π := pos_iff_ne_zero.mpr ((map_ne_zero g.vE).mpr g.π_ne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos L.lt
  refine ⟨N, L.ϖ ^ N / g.π, ?_, ?_⟩
  · rw [map_div₀, map_pow]; exact (div_le_one hpos).mpr hN.le
  · rw [mul_div_cancel₀ _ g.π_ne]

theorem embedding_mem_monomials_iff {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (x : L.formField) : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R ↔ x ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R) := by
  have hPR : algebraMap g.Eb K L.ϖ ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le
  constructor
  · rintro ⟨hR, hne, hsub⟩
    have hx0 : x ≠ 0 := fun h => hne (by rw [h, map_zero])
    obtain ⟨-, n, hn⟩ := hsub (Submodule.subset_span rfl : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)
    obtain ⟨β, hβ, hβeq⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul R _ _).mp hn
    obtain ⟨N, e, he1, he⟩ := L.exists_uniformizer_pow_eq_mul
    have hPN : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
      rw [← map_pow, he, map_mul]
    have hb : L.incl (L.formUniformizer ^ (N * n) / x) = β * algebraMap g.Eb K e ^ n := by
      rw [map_div₀, div_eq_iff hne, map_pow, L.embedding_formUniformizer_eq_algebraMap_uniformizer, pow_mul, hPN, mul_pow, hβeq]; ring
    refine ⟨hR, hx0, fun f hf => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul (L.comapSubalgebra R) _ _).mp hf
    have haR : L.incl a ∈ R := ha
    refine ⟨?_, N * n, ?_⟩
    · show L.incl (a * L.formUniformizer) ∈ R
      rw [map_mul, L.embedding_formUniformizer_eq_algebraMap_uniformizer]; exact R.mul_mem haR hPR
    · refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul (L.comapSubalgebra R) _ _).mpr ⟨a ^ (N * n) * (L.formUniformizer ^ (N * n) / x), ?_, ?_⟩
      · show L.incl (a ^ (N * n) * (L.formUniformizer ^ (N * n) / x)) ∈ R
        rw [map_mul, hb, map_pow]
        exact R.mul_mem (R.pow_mem haR _) (R.mul_mem hβ (R.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R e he1) _))
      · rw [mul_pow, mul_assoc, div_mul_cancel₀ _ hx0]
  · rintro ⟨hxR, hx0, hsub⟩
    have hxR' : L.incl x ∈ R := hxR
    have hne : L.incl x ≠ 0 := (map_ne_zero L.incl).mpr hx0
    obtain ⟨-, n, hn⟩ := hsub (Submodule.subset_span rfl : L.formUniformizer ∈ L.uniformizerIdeal (L.comapSubalgebra R))
    obtain ⟨b, hb, hbeq⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul (L.comapSubalgebra R) _ _).mp hn
    have hbR : L.incl b ∈ R := hb
    obtain ⟨y, -, hy1, hπy⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
    have hπ' : algebraMap g.Eb K g.π = algebraMap g.Eb K L.ϖ * algebraMap g.Eb K y := by rw [← map_mul, ← hπy]
    have hn' : algebraMap g.Eb K L.ϖ ^ n = L.incl b * L.incl x := by
      rw [← L.embedding_formUniformizer_eq_algebraMap_uniformizer, ← map_pow, hbeq, map_mul]
    refine ⟨hxR', hne, fun f hf => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul R _ _).mp hf
    refine ⟨R.mul_mem ha (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R), n, ?_⟩
    refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul R _ _).mpr ⟨a ^ n * L.incl b * algebraMap g.Eb K y ^ n, ?_, ?_⟩
    · exact R.mul_mem (R.mul_mem (R.pow_mem ha _) hbR) (R.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R y hy1) _)
    · rw [hπ', mul_pow, mul_pow, hn']; ring

theorem eq_spanImage_of_isTriangulationIdeal {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {n : ℕ} {r : Fin n → ℕ} {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {c k : ℕ} {cellAt : Subalgebra g.vE.integer K → Fin n} {ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)}
    {𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal V L₂ L T ω c k cellAt ev 𝔨) :
    ∀ R ∈ V, 𝔨 R = L.spanImage R {m | L.incl m ∈ 𝔨 R ∧ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R)} := by
  intro R hR
  unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rw [(h R hR).2 hv]
    apply Set.Subset.antisymm
    · apply Submodule.span_mono
      intro f hf
      obtain ⟨x, rfl⟩ := hf.1.2
      exact ⟨x, ⟨Submodule.subset_span hf, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R x).mp hf.1.1⟩, rfl⟩
    · intro x hx
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx ⊢
      exact (Submodule.span_le.mpr (by rintro _ ⟨m, hm, rfl⟩; exact hm.1)) hx
  · rw [(h R hR).1 hv]
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : (1 : L.formField) ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R) :=
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R 1).mp (by rw [map_one]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_monomials g R)
      have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, ⟨by rw [map_one]; exact R.one_mem, h1⟩, map_one _⟩)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by rintro _ ⟨m, hm, rfl⟩; exact hm.1)

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
