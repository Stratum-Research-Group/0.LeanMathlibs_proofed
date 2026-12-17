import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealMonomial
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealStratum
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_nonunitsIn_of_isVertical (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), ?_⟩
  rintro ⟨_, hc0, hci⟩
  have hc0' : c ≠ 0 := by rintro rfl; exact hc0 (map_zero _)
  have hπpos : 0 < g.vE g.π := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact g.π_ne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπpos hc
  set w : g.Eb := c ^ N / g.π with hw
  have hw1 : g.vE w ≤ 1 := by
    rw [hw, map_div₀, map_pow]; exact (div_le_one₀ hπpos).mpr hN.le
  have hwR : algebraMap g.Eb K w ∈ R := R.algebraMap_mem (⟨w, hw1⟩ : g.vE.integer)
  have hcN : (algebraMap g.Eb K c)⁻¹ ^ N ∈ R := R.pow_mem hci N
  have hinv : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K w * (algebraMap g.Eb K c)⁻¹ ^ N := by
    rw [hw, map_div₀, map_pow, inv_pow]
    field_simp
  apply hV.2
  refine ⟨hV.1, fun h => g.π_ne ((algebraMap g.Eb K).injective (by rw [h, map_zero])), ?_⟩
  rw [hinv]; exact R.mul_mem hwR hcN

theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra g.vE.integer K} {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def stratumIdeal (R : Subalgebra g.vE.integer K) : Ideal R :=
  Ideal.span {x : R | (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K)}

theorem stratum_eq_localizationAt_stratumIdeal (R : Subalgebra g.vE.integer K) : stratum g R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (stratumIdeal R) := rfl

theorem algebraMap_mem_monomials_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc0 : c ≠ 0) (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R := by
  have hcpos : 0 < g.vE c := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0
  have hcK : algebraMap g.Eb K c ≠ 0 := fun h => hc0 ((algebraMap g.Eb K).injective (by rw [h, map_zero]))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hcpos g.π_lt
  have hw1 : g.vE (g.π ^ N / c) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one₀ hcpos).mpr hN.le
  refine ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), hcK, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_mul_uniformizer_of_mem_groundConstantIdealOnBase hx
  refine ⟨R.mul_mem ha (algebraMap_uniformizer_mem g R), N, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ N * ⟨_, algebraMap_mem_of_valuation_le_one R hw1⟩, ?_⟩
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [map_div₀, map_pow, mul_pow]
  rw [smul_eq_mul, mul_assoc, div_mul_cancel₀ _ hcK]

theorem algebraMap_mem_stratumIdeal_of_valuation_lt_one (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
    (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) ∈ stratumIdeal R := by
  by_cases hc0 : c = 0
  · have : (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) = 0 := by
      ext; simp [hc0]
    rw [this]; exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨algebraMap_mem_monomials_of_valuation_lt_one R hc0 hc, (algebraMap_mem_nonunitsIn_of_isVertical R hV hc).2⟩

end

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem exists_eq_div_of_mem_localizationAt_of_isPrime (A : Subalgebra vk.integer K) (p : Ideal A) (hp : p.IsPrime) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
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
    exact ⟨⟨algebraMap vk.integer K r, A.algebraMap_mem r⟩, 1, hp.ne_top ∘ (Ideal.eq_top_iff_one p).2, by simp⟩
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

theorem le_localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem not_isUnitIn_localizationAt_of_mem (A : Subalgebra vk.integer K) (p : Ideal A) (hp : p.IsPrime) (m : A) (hm : m ∈ p) :
    ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (m : K) := by
  rintro ⟨-, hm0, hmi⟩
  obtain ⟨a, s, hs, he⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime A p hp hmi
  have hsa : s = a * m := by
    apply Subtype.ext
    have := he
    rw [inv_eq_iff_eq_inv, inv_div] at this
    have ha : (a : K) ≠ 0 := by intro ha; rw [ha, div_zero] at this; exact hm0 this
    push_cast
    rw [this]; field_simp
  exact hs (hsa ▸ p.mul_mem_left a hm)

theorem isUnitIn_localizationAt_iff (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (A : Subalgebra vk.integer K) (p : Ideal A) (hp : p.IsPrime)
    (hP : ∀ m : A, (m : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials π A → ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn A m → m ∈ p) {m : K} (hm : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials π A) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) m ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn A m := by
  constructor
  · intro hu
    by_contra hn
    exact not_isUnitIn_localizationAt_of_mem A p hp ⟨m, hm.1⟩ (hP ⟨m, hm.1⟩ hm hn) hu
  · rintro ⟨h1, h2, h3⟩
    exact ⟨le_localizationAt A p h1, h2, le_localizationAt A p h3⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_eq_div_of_mem_localizationAt_of_rankOneBase (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) {x : K}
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

theorem not_isUnitIn_localizationAt_of_mem_base (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) (m : A) (hm : m ∈ p) :
    ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (m : K) := by
  rintro ⟨-, hm0, hmi⟩
  obtain ⟨a, s, hs, he⟩ := exists_eq_div_of_mem_localizationAt_of_rankOneBase A p hp hmi
  have hsa : s = a * m := by
    apply Subtype.ext
    have := he
    rw [inv_eq_iff_eq_inv, inv_div] at this
    have ha : (a : K) ≠ 0 := by intro ha; rw [ha, div_zero] at this; exact hm0 this
    push_cast
    rw [this]; field_simp
  exact hs (hsa ▸ p.mul_mem_left a hm)

end

end Desingularization.SemistableReduction.LevelIdeals
