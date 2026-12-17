import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
export Desingularization.SemistableReduction.LevelSubrings (BareResidueField bareResidue bareResidue_surjective isUnit_iff_ne_zero_and_inv_mem)
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {K TargetResidueField : Type u} [Field K] [Algebra k K] [Field TargetResidueField] [Algebra k TargetResidueField]
variable {A : Subalgebra vk.integer K} {p : Ideal A}

theorem mem_localizationAt_of_mem {A : Subalgebra vk.integer K} (p : Ideal A) {x : K} (hx : x ∈ A) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ∃ a b : A, b ∉ p ∧ x * b = a := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      exact ⟨1, b, hb, by simp [hb0]⟩
  | algebraMap r => exact ⟨algebraMap _ A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun hm => (hp.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * a', b * b', fun hm => (hp.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring

theorem mem_nonunitsIn_localizationAt_of_mul_eq {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) {a b : A} (hb : b ∉ P) (ha : a ∈ P) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
  refine ⟨hx, fun ⟨_, hx0, hi⟩ => ?_⟩
  obtain ⟨a'', b'', hb'', h''⟩ := exists_mul_eq_of_mem_localizationAt hP hi
  have : a * a'' = b * b'' := Subtype.ext (by
    push_cast; rw [← h, ← h'']; field_simp)
  exact (hP.mem_or_mem (this ▸ P.mul_mem_right a'' ha)).elim hb hb''

theorem exists_mul_eq_of_mem_nonunitsIn_localizationAt {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) : ∃ a b : A, b ∉ P ∧ a ∈ P ∧ x * b = a := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt hP hx.1
  refine ⟨a, b, hb, ?_, h⟩
  by_contra ha
  apply hx.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by rw [show a = 0 from Subtype.ext (by rw [← h]; simp)]; exact P.zero_mem)
  refine ⟨hx.1, hx0, ?_⟩
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x⁻¹ = (b : K) * (a : K)⁻¹ := by rw [← h]; field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (mem_localizationAt_of_mem P b.2) (inv_mem_localizationAt ha)

theorem add_mem_nonunitsIn_localizationAt {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x y : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) :
    x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
  obtain ⟨a, b, hb, ha, h⟩ := exists_mul_eq_of_mem_nonunitsIn_localizationAt hP hx
  obtain ⟨a', b', hb', ha', h'⟩ := exists_mul_eq_of_mem_nonunitsIn_localizationAt hP hy
  refine mem_nonunitsIn_localizationAt_of_mul_eq hP (Subalgebra.add_mem _ hx.1 hy.1) (a := a * b' + a' * b) (b := b * b')
    (fun hm => (hP.mem_or_mem hm).elim hb hb')
    (P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha')) ?_
  push_cast; rw [← h, ← h']; ring

theorem isLocalRing_localizationAt (hp : p.IsPrime) : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have ha' : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨a.2, fun hu => ha ((_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ a).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have hb' : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨b.2, fun hu => hb ((_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ b).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have h := add_mem_nonunitsIn_localizationAt hp ha' hb'
  intro hu
  obtain ⟨h0, hi⟩ := (_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ (a + b)).mp hu
  exact h.2 ⟨h.1, h0, hi⟩

open Classical in
noncomputable def extendByZero (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[vk.integer] TargetResidueField) (a : K) : TargetResidueField :=
  if h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p then ρ ⟨a, h⟩ else 0

theorem extendByZero_apply_of_mem (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[vk.integer] TargetResidueField) {a : K} (h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : extendByZero ρ a = ρ ⟨a, h⟩ :=
  dif_pos h

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_isUnitIn_uniformizer (R : Subalgebra g.vE.integer K) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) (c : g.Eb) :
    algebraMap g.Eb K c ∈ R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact R.zero_mem
  have hv0 : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pos_iff_ne_zero.mpr hv0)) g.π_lt
  have hc : g.vE (c * g.π ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc g.vE c * g.vE g.π ^ n ≤ g.vE c * (g.vE c)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le'
      _ = 1 := mul_inv_cancel₀ hv0
  have he : algebraMap g.Eb K c = algebraMap g.Eb K (c * g.π ^ n) * (algebraMap g.Eb K g.π)⁻¹ ^ n := by
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : g.vE.integer)) (pow_mem hU.2.2 n)

end
end Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
