import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

theorem isMonomialIdealAt_of_eq_spanIn (π J : IdealSheaf k K) (R : Subalgebra k K) (G : Set K) (hG : G ⊆ boundaryMonoid π R)
    (hJ : J R = spanIn R G) : IsMonomialIdealAt π J R := by
  unfold IsMonomialIdealAt
  rw [hJ]
  apply le_antisymm
  · intro x hx
    have hsub : G ⊆ ((spanIn R G) ∩ boundaryMonoid π R) := fun g hg => ⟨Submodule.subset_span hg, hG hg⟩
    exact (Submodule.span_mono hsub) hx
  · intro x hx
    have hsub : ((spanIn R G) ∩ boundaryMonoid π R) ⊆ (Submodule.span R G : Set K) := fun g hg => hg.1
    have := Submodule.span_le.mpr hsub
    exact this hx

theorem isMonomialIdealAt_starIdeal (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K) (w : components V π η → ℚ) (N : ℕ)
    (R : Subalgebra k K) : IsMonomialIdealAt π (starIdeal V π η w N) R :=
  isMonomialIdealAt_of_eq_spanIn π _ R
      {m | m ∈ boundaryMonoid π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)}
      (fun _ hm => hm.1) rfl

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ spanIn R T := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (x : R) : (x : K) ∈ radicalIn R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan] at hn; simpa using hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radicalIn_iff (T := T) ⟨y, hy.1⟩).1 hy
    have := (mem_radicalIn_iff (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using this
  | smul r x _ hx =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have := (mem_radicalIn_iff (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]; simpa using this

theorem radicalIn_singleton_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m : K} : radicalIn R {m} ⊆ radicalIn R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨hle hf, n, Submodule.mem_span_singleton.mpr ⟨⟨r, hle r.2⟩, ?_⟩⟩
  rw [← hr]; rfl

theorem boundaryMonoid_subset_of_le {π : IdealSheaf k K} {R R' : Subalgebra k K} (hle : R ≤ R') (hπ : π R' = spanIn R' (π R)) :
    boundaryMonoid π R ⊆ boundaryMonoid π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨hle hm, hm0, ?_⟩
  rw [hπ]
  exact spanIn_subset_radicalIn (fun f hf => radicalIn_singleton_subset_of_le hle (hrad hf))

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ boundaryMonoid π R) (hm' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨hfR, a + b, Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩⟩
  rw [pow_add, ← hr, ← hs]
  change ((r : K) * (s : K)) * (m * m') = ((r : K) * m) * ((s : K) * m')
  ring

theorem one_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ?_⟩
  have hfR : f ∈ R := hπ hf
  refine ⟨hfR, 1, ?_⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.mpr ⟨⟨f, hfR⟩, by change f * 1 = f; rw [mul_one]⟩

theorem pow_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (hπ : π R ⊆ R) (hm : m ∈ boundaryMonoid π R) (n : ℕ) :
    m ^ n ∈ boundaryMonoid π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_boundaryMonoid hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_boundaryMonoid ih hm

theorem monomialEqUnitMulLogCoordMonomial (k : Type u) [CommRing k] : MonomialEqUnitMulLogCoordMonomial k := by
  intro K _ _ _ π R _ C m hm
  obtain ⟨a, ha, u, hu, rfl⟩ := C.mono m hm.1 hm.2.1 hm.2.2
  refine ⟨a, ha, ?_⟩
  have h0 : laurentMonomial C.e a ≠ 0 := Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _
  have : u * ((∏ i, C.e i ^ a i : Kˣ) : K) / laurentMonomial C.e a = u := by
    change u * laurentMonomial C.e a / laurentMonomial C.e a = u
    field_simp
  rw [this]; exact hu

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
