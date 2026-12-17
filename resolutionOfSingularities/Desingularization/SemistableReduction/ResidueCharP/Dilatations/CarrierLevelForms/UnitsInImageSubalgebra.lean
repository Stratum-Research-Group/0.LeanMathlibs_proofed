import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    Desingularization.LogRegularModels.IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul ha (isUnitIn_inv hb)

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) :
    Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_algebraMap (R : Subalgebra k K) {c : k} (hc : c ≠ 0) : Desingularization.LogRegularModels.IsUnitIn R (algebraMap k K c) :=
  ⟨R.algebraMap_mem c, by simpa using hc, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem radical_singleton_subset_of_pow_mem_span {R : Subalgebra k K} {a b : K} {n : ℕ} (h : a ^ n ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, l, hl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hl
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h
  refine ⟨hf, l * n, Submodule.mem_span_singleton.2 ⟨c ^ n * c', ?_⟩⟩
  rw [pow_mul, ← hc, smul_pow, ← hc', smul_smul]

theorem radical_spanIn {R : Subalgebra k K} (S : Set K) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical
  rw [Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.spanIn_spanIn]
end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem valuationRing_isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a)
    (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem valuationRing_isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem valuationRing_isUnitIn_div {R : Subalgebra vk.integer K} {a b : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a)
    (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]
  exact valuationRing_isUnitIn_mul ha (valuationRing_isUnitIn_inv hb)

theorem valuationRing_isUnitIn_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) {a : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_one_mem_span {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R)
    (h : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hc' : (c : K) * x = 1 := hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hc'
  exact ⟨hx, hx0, by rw [← eq_inv_of_mul_eq_one_left hc']; exact c.2⟩
end

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem uniformizerForm_mem (R : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ R :=
  R.algebraMap_mem (⟨L.subfieldUniformizer, le_of_lt L.lt⟩ : L.valuation.integer)

theorem uniformizerForm_ne_zero : L.uniformizerForm ≠ 0 := by
  unfold FunctionFieldFormOver.uniformizerForm
  rw [Ne, map_eq_zero]
  exact fun h => L.ne (congrArg Subtype.val h)

theorem mem_monomialsAtPoint_iff {R : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} :
    x ∈ monomialsAtPoint L R ↔ x ∈ R ∧ x ≠ 0 ∧ ∃ n : ℕ, L.uniformizerForm ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x} := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h3 (Submodule.subset_span rfl : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {L.uniformizerForm})).2⟩
  · rintro ⟨h1, h2, n, hn⟩
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R.mul_mem a.2 (uniformizerForm_mem R), n, ?_⟩
    rw [smul_pow]
    exact Submodule.smul_mem _ _ hn

theorem monomialsAtPoint_mono {R S : Subalgebra L.valuation.integer L.FormField} (h : R ≤ S) {x : L.FormField}
    (hx : x ∈ monomialsAtPoint L R) : x ∈ monomialsAtPoint L S := by
  obtain ⟨h1, h2, n, hn⟩ := mem_monomialsAtPoint_iff.1 hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  exact mem_monomialsAtPoint_iff.2 ⟨h h1, h2, n, Submodule.mem_span_singleton.2 ⟨⟨c, h c.2⟩, hc⟩⟩

variable {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem exists_mem_of_mem_imageSubalgebra (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} {y : K'}
    (hy : y ∈ imageSubalgebra ρ R) : ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap c =>
    obtain ⟨c₀, hc₀⟩ := residueMap_comp_levelIntegerToInteger_surjective L.toDiscreteSubfieldOver c
    exact ⟨algebraMap L.valuation.integer ξ c₀, R.algebraMap_mem c₀, by
      rw [hρ.compat]; exact congrArg _ hc₀⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨f', hf', rfl⟩ := hy
    exact ⟨f + f', R.add_mem hf hf', ρ.map_add f f'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨f', hf', rfl⟩ := hy
    exact ⟨f * f', R.mul_mem hf hf', map_mul ρ f f'⟩

theorem isUnitIn_imageSubalgebra_of_isUnitIn {R : Subalgebra L.valuation.integer L.FormField} (hRξ : R ≤ ξ) {v : L.FormField}
    (hv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R v) : Desingularization.LogRegularModels.IsUnitIn (imageSubalgebra ρ R) (ρ ⟨v, hRξ hv.1⟩) := by
  have h1 : ρ ⟨v, hRξ hv.1⟩ * ρ ⟨v⁻¹, hRξ hv.2.2⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (Subtype.ext (mul_inv_cancel₀ hv.2.1))
  refine ⟨mem_imageSubalgebra _ hv.1, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact mem_imageSubalgebra (ρ := ρ) ⟨v⁻¹, hRξ hv.2.2⟩ hv.2.2

theorem isUnitIn_of_isUnitIn_residueMap (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
    (hRξ : R ≤ ξ) {R' : Subalgebra kk K'}
    (hd : Desingularization.LogRegularModels.Dominates R' (imageSubalgebra ρ R)) (b : ξ) (hb : (b : L.FormField) ∈ R)
    (hu : Desingularization.LogRegularModels.IsUnitIn R' (ρ b)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : L.FormField) := by
  by_contra hn
  refine (hd.2 ⟨mem_imageSubalgebra b hb, fun hU => ?_⟩ : ρ b ∈ Desingularization.LogRegularModels.nonUnits R').2 hu
  obtain ⟨c, hc, hce⟩ := exists_mem_of_mem_imageSubalgebra hρ hU.2.2
  have h1 : ρ (1 - b * c) = 0 := by
    rw [RingHom.map_sub, map_mul, hce, map_one, mul_inv_cancel₀ hU.2.1, sub_self]
  have h2 := (hρ.ker _).1 h1
  rcases hl ((b : L.FormField) * c) (R.mul_mem hb hc) with h | h
  · refine hn ⟨hb, left_ne_zero_of_mul h.2.1, ?_⟩
    have : (b : L.FormField)⁻¹ = c * ((b : L.FormField) * c)⁻¹ := by
      have hb0 := left_ne_zero_of_mul h.2.1
      have hc0 := right_ne_zero_of_mul h.2.1
      field_simp
    rw [this]
    exact R.mul_mem hc h.2.2
  · exact h2.2 (valuationRing_isUnitIn_mono hRξ h)

variable {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}

theorem residueIdeal_eq_spanIn_singleton_of_eq_span {R' : Subalgebra kk K'} {R : Subalgebra L.valuation.integer L.FormField}
    (huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R) (hb : LiesOverLevelPoint Y ρ R' R)
    (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) {s : L.FormField} (hsR : s ∈ R) (hs : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {s}) :
    residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' {ρ ⟨s, hb.2.1 hsR⟩} := by
  rw [residueIdeal_eq_spanIn_imageSet huq hb J, hs, spanIn_imageSet_span_eq hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hsR)]
  congr 1
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    have : f = ⟨s, hb.2.1 hsR⟩ := Subtype.ext hf
    rw [this]
    rfl
  · rintro rfl
    exact ⟨⟨s, hb.2.1 hsR⟩, rfl, rfl⟩
end

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
