import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidMonomials
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isMonomialIdeal_of_eq_spanIn (π J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (G : Set K) (hG : G ⊆ Desingularization.LogRegularModels.monomials π R)
    (hJ : J R = Desingularization.LogRegularModels.spanIn R G) : Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal
  rw [hJ]
  apply le_antisymm
  · intro x hx
    have hsub : G ⊆ ((Desingularization.LogRegularModels.spanIn R G) ∩ Desingularization.LogRegularModels.monomials π R) := fun g hg => ⟨Submodule.subset_span hg, hG hg⟩
    exact (Submodule.span_mono hsub) hx
  · intro x hx
    have hsub : ((Desingularization.LogRegularModels.spanIn R G) ∩ Desingularization.LogRegularModels.monomials π R) ⊆ (Submodule.span R G : Set K) := fun g hg => hg.1
    have := Submodule.span_le.mpr hsub
    exact this hx

theorem isMonomialIdeal_starIdeal (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (N : ℕ)
    (R : Subalgebra k K) : Desingularization.LogRegularModels.IsMonomialIdeal π (starIdeal V π η w N) R :=
  isMonomialIdeal_of_eq_spanIn π _ R
    {m | m ∈ monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)}
    (fun _ hm => hm.1) rfl

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan_iff {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R T :=
  Iff.rfl

theorem mem_rad_iff_mem_radical_idealOfSpan {R : Subalgebra k K} {T : Set K} (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.radical R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan_iff]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan_iff] at hn; simpa using hn⟩

theorem spanIn_subset_rad {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.radical R T) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_rad_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_rad_iff_mem_radical_idealOfSpan (T := T) ⟨y, hy.1⟩).1 hy
    have := (mem_rad_iff_mem_radical_idealOfSpan (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using this
  | smul r x _ hx =>
    have hx' := (mem_rad_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have := (mem_rad_iff_mem_radical_idealOfSpan (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]; simpa using this

theorem rad_singleton_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m : K} : Desingularization.LogRegularModels.radical R {m} ⊆ Desingularization.LogRegularModels.radical R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨hle hf, n, Submodule.mem_span_singleton.mpr ⟨⟨r, hle r.2⟩, ?_⟩⟩
  rw [← hr]; rfl

theorem mono_subset_of_le {π : Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (hle : R ≤ R') (hπ : π R' = Desingularization.LogRegularModels.spanIn R' (π R)) :
    Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨hle hm, hm0, ?_⟩
  rw [hπ]
  exact spanIn_subset_rad (fun f hf => rad_singleton_subset_of_le hle (hrad hf))

theorem mul_mem_mono {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R)
    (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R) : m * m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨hfR, a + b, Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩⟩
  rw [pow_add, ← hr, ← hs]
  change ((r : K) * (s : K)) * (m * m') = ((r : K) * m) * ((s : K) * m')
  ring

theorem one_mem_mono {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ?_⟩
  have hfR : f ∈ R := hπ hf
  refine ⟨hfR, 1, ?_⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.mpr ⟨⟨f, hfR⟩, by change f * 1 = f; rw [mul_one]⟩

theorem pow_mem_mono {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m : K} (hπ : π R ⊆ R) (hm : m ∈ Desingularization.LogRegularModels.monomials π R)
    (n : ℕ) : m ^ n ∈ Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_mono hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_mono ih hm

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
