import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.SmallCombination
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.TriangulationIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.FormUniformizer
import Desingularization.SemistableReduction.LevelModels.RationalCones.Tropicalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def stratumIdeal (R : Subalgebra g.vE.integer K) : Ideal R :=
  Ideal.span {x : R | (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K)}

theorem stratum_eq_localizationAt_stratumIdeal (R : Subalgebra g.vE.integer K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R) := rfl

theorem algebraMap_mem_monomials_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc0 : c ≠ 0) (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R := by
  have hcpos : 0 < g.vE c := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0
  have hcK : algebraMap g.Eb K c ≠ 0 := fun h => hc0 ((algebraMap g.Eb K).injective (by rw [h, map_zero]))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hcpos g.π_lt
  have hw1 : g.vE (g.π ^ N / c) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one₀ hcpos).mpr hN.le
  refine ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), hcK, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_mul_of_mem_uniformizerIdeal hx
  refine ⟨R.mul_mem ha (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R), N, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ N * ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_valuation_le_one R hw1⟩, ?_⟩
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [map_div₀, map_pow, mul_pow]
  rw [smul_eq_mul, mul_assoc, div_mul_cancel₀ _ hcK]

theorem mem_stratumIdeal_of_valuation_lt_one (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
    (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R := by
  by_cases hc0 : c = 0
  · have : (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) = 0 := by
      ext; simp [hc0]
    rw [this]; exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_monomials_of_valuation_lt_one R hc0 hc, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hV hc).2⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_eq_div_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {x : K} (hx : x ∈ Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
  have hs0 : ∀ s : A, s ∉ p → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem)
  unfold Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, hp.ne_top ∘ (Ideal.eq_top_iff_one p).2, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r =>
    exact ⟨⟨algebraMap k K r, A.algebraMap_mem r⟩, 1, hp.ne_top ∘ (Ideal.eq_top_iff_one p).2, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem not_isUnitIn_localizationAt_of_mem (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) (m : A) (hm : m ∈ p) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (m : K) := by
  rintro ⟨-, hm0, hmi⟩
  obtain ⟨a, s, hs, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_localizationAt A p hp hmi
  have hsa : s = a * m := by
    apply Subtype.ext
    have := he
    rw [inv_eq_iff_eq_inv, inv_div] at this
    have ha : (a : K) ≠ 0 := by intro ha; rw [ha, div_zero] at this; exact hm0 this
    push_cast
    rw [this]; field_simp
  exact hs (hsa ▸ p.mul_mem_left a hm)

theorem isUnitIn_localizationAt_iff_of_mem_monomials (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime)
    (hP : ∀ m : A, (m : K) ∈ Desingularization.LogRegularModels.monomials π A → ¬ Desingularization.LogRegularModels.IsUnitIn A m → m ∈ p) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π A) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) m ↔ Desingularization.LogRegularModels.IsUnitIn A m := by
  constructor
  · intro hu
    by_contra hn
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_localizationAt_of_mem A p hp ⟨m, hm.1⟩ (hP ⟨m, hm.1⟩ hm hn) hu
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_localizationAt A p h1, h2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_localizationAt A p h3⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Ideal (L.comapSubalgebra R) :=
  Ideal.span {y : L.comapSubalgebra R | (y : L.formField) ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (y : L.formField)}

def MonomialMemStratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∀ x : R, (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R → ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K) →
    (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R ((fun y : L.comapSubalgebra R => L.incl (y : L.formField)) '' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R : Set (L.comapSubalgebra R)) ∪
      {z | ∃ c : g.Eb, g.vE c < 1 ∧ z = algebraMap g.Eb K c})

def LevelStratumIdealPrime (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).IsPrime

def StratumDescends (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∃ η : Subalgebra kk L.formField, η ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra R) ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint L.uniformizerIdeal η ∧
    (∀ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R), Desingularization.LogRegularModels.IsUnitIn η m ↔ Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) m) ∧
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R = L.baseChangeLocalization η ∧ L.comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) = η ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R)

theorem isUnitIn_stratum_iff (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) :
    Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra R) ∧
    ∀ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R),
      Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R)) m ↔ Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) m :=
  ⟨⟨_, hP, rfl⟩, fun _ hm => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_localizationAt_iff_of_mem_monomials L.uniformizerIdeal (L.comapSubalgebra R) _ hP
    (fun y hy hn => Ideal.subset_span ⟨hy, hn⟩) hm⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_eq_div_of_mem_integer_localizationAt (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
  have hs0 : ∀ s : A, s ∉ p → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem)
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, hp.ne_top ∘ (Ideal.eq_top_iff_one p).2, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r =>
    exact ⟨⟨algebraMap _ K r, A.algebraMap_mem r⟩, 1, hp.ne_top ∘ (Ideal.eq_top_iff_one p).2, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]

theorem not_isUnitIn_integer_localizationAt_of_mem (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) (m : A) (hm : m ∈ p) :
    ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (m : K) := by
  rintro ⟨-, hm0, hmi⟩
  obtain ⟨a, s, hs, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt A p hp hmi
  have hsa : s = a * m := by
    apply Subtype.ext
    have := he
    rw [inv_eq_iff_eq_inv, inv_div] at this
    have ha : (a : K) ≠ 0 := by intro ha; rw [ha, div_zero] at this; exact hm0 this
    push_cast
    rw [this]; field_simp
  exact hs (hsa ▸ p.mul_mem_left a hm)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
