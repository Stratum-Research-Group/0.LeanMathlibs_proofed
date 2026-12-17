import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractions

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def awaySubalgebra (R : Subalgebra k K) (g : K) (hg : g ∈ R) : Subalgebra k K where
  carrier := {y | ∃ N : ℕ, ∃ t ∈ R, g ^ N * y = t}
  mul_mem' := by
    rintro a b ⟨N, t, ht, hN⟩ ⟨M, s, hs, hM⟩
    refine ⟨N + M, t * s, R.mul_mem ht hs, ?_⟩
    rw [← hN, ← hM]; ring
  add_mem' := by
    rintro a b ⟨N, t, ht, hN⟩ ⟨M, s, hs, hM⟩
    refine ⟨N + M, g ^ M * t + g ^ N * s,
      R.add_mem (R.mul_mem (R.pow_mem hg M) ht) (R.mul_mem (R.pow_mem hg N) hs), ?_⟩
    rw [← hN, ← hM]; ring
  algebraMap_mem' := fun c => ⟨0, algebraMap k K c, R.algebraMap_mem c, by simp⟩

theorem mem_awaySubalgebra_iff {R : Subalgebra k K} {g : K} {hg : g ∈ R} {y : K} :
    y ∈ awaySubalgebra R g hg ↔ ∃ N : ℕ, ∃ t ∈ R, g ^ N * y = t := Iff.rfl

theorem le_adjoinFractions (R : Subalgebra k K) (S : Set K) (g : K) : R ≤ adjoinFractions R S g :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem div_mem_adjoinFractions {R : Subalgebra k K} {S : Set K} {g s : K} (hs : s ∈ S) :
    s / g ∈ adjoinFractions R S g :=
  Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)

theorem adjoinFractions_le_awaySubalgebra (R : Subalgebra k K) (S : Set K) (g : K) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hS : S ⊆ R) : adjoinFractions R S g ≤ awaySubalgebra R g hg := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨s, hs, rfl⟩)
  · exact mem_awaySubalgebra_iff.2 ⟨0, x, hx, by simp⟩
  · exact mem_awaySubalgebra_iff.2 ⟨1, s, hS hs, by rw [pow_one]; field_simp⟩

theorem adjoinFractions_adjoinFractions_le_awaySubalgebra (R : Subalgebra k K) (S : Set K) (f g : K) (e : ℕ) (hg : g ∈ R)
    (hg0 : g ≠ 0) (hS : S ⊆ R) (hf : f ∈ R) :
    adjoinFractions (adjoinFractions R S g) {f} (g ^ e) ≤ awaySubalgebra R g hg := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨s, hs, rfl⟩)
  · exact adjoinFractions_le_awaySubalgebra R S g hg hg0 hS hx
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact mem_awaySubalgebra_iff.2 ⟨e, s, hf, by field_simp⟩

theorem exists_eq_add_div_mul_of_mem_adjoinFractions (A : Subalgebra k K) (f h : K) :
    ∀ x ∈ adjoinFractions A {f} h, ∃ r ∈ A, ∃ y ∈ adjoinFractions A {f} h, x = r + f / h * y := by
  have hAle : A ≤ adjoinFractions A {f} h := le_adjoinFractions A {f} h
  have hu : f / h ∈ adjoinFractions A {f} h := div_mem_adjoinFractions (Set.mem_singleton f)
  intro x hx
  unfold adjoinFractions at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, rfl⟩
    · exact ⟨x, hx, 0, Subalgebra.zero_mem _, by ring⟩
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨0, A.zero_mem, 1, Subalgebra.one_mem _, by ring⟩
  | algebraMap c => exact ⟨algebraMap k K c, A.algebraMap_mem c, 0, Subalgebra.zero_mem _, by ring⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨r1, hr1, y1, hy1, rfl⟩ := ihx
    obtain ⟨r2, hr2, y2, hy2, rfl⟩ := ihy
    exact ⟨r1 + r2, A.add_mem hr1 hr2, y1 + y2, Subalgebra.add_mem _ hy1 hy2, by ring⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨r1, hr1, y1, hy1, rfl⟩ := ihx
    obtain ⟨r2, hr2, y2, hy2, rfl⟩ := ihy
    refine ⟨r1 * r2, A.mul_mem hr1 hr2, y1 * r2 + r1 * y2 + f / h * y1 * y2, ?_, by ring⟩
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hy1 (hAle hr2))
      (Subalgebra.mul_mem _ (hAle hr1) hy2)) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hu hy1) hy2)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractions

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractions

universe w

theorem extensionChartDecomposition : ExtensionChartDecomposition.{w} := by
  intro k K _ _ _ R S f g d e hS hf hg hg0 hde hsat
  have hR₁R' : adjoinFractions R S g ≤ adjoinFractions (adjoinFractions R S g) {f} (g ^ e) := le_adjoinFractions _ _ _
  have hgR₁ : g ∈ adjoinFractions R S g := le_adjoinFractions R S g hg
  have hgd : g ^ d ≠ 0 := pow_ne_zero d hg0
  have he : g ^ e = g ^ (e - d) * g ^ d := by rw [← pow_add, Nat.sub_add_cancel hde]
  have ha : ∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g,
      r = g ^ (e - d) * (f / g ^ e) * s := by
    intro r hr
    obtain ⟨s, hs, hrs⟩ := hsat r hr
    refine ⟨s, hs, ?_⟩
    have hgd' : g ^ (e - d) ≠ 0 := pow_ne_zero _ hg0
    calc r = g ^ d * r / g ^ d := by field_simp
      _ = f * s / g ^ d := by rw [hrs]
      _ = g ^ (e - d) * (f / g ^ e) * s := by rw [he]; field_simp
  refine ⟨ha, exists_eq_add_div_mul_of_mem_adjoinFractions _ f (g ^ e), ?_⟩
  intro r hr
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨N, t, ht, hN⟩ := mem_awaySubalgebra_iff.1 (adjoinFractions_adjoinFractions_le_awaySubalgebra R S f g e hg hg0 hS hf hy)
    refine ⟨hr, e + N, t, ht, ?_⟩
    have hge : g ^ e ≠ 0 := pow_ne_zero e hg0
    rw [← hN, pow_add]
    field_simp
  · intro hk
    obtain ⟨s, hs, hrs⟩ := ha r hk
    exact ⟨g ^ (e - d) * s, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hR₁R' hgR₁) _) (hR₁R' hs),
      by rw [hrs]; ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
