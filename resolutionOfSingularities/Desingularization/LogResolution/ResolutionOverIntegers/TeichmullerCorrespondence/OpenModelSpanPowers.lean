import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebraOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem div_mem_of_mem_spanIn {A R : Subalgebra k K} {S : Set K} {f y : K} (hAR : A ≤ R)
    (hS : ∀ g ∈ S, g / f ∈ R) (hy : y ∈ spanIn A S) : y / f ∈ R := by
  have hy' : y ∈ Submodule.span A S := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact R.mul_mem (hAR a.2) hx

theorem mul_mem_spanIn {A : Subalgebra k K} {S : Set K} {a y : K} (ha : a ∈ A) (hy : y ∈ spanIn A S) :
    a * y ∈ spanIn A S := by
  have h := (Submodule.span A S).smul_mem (⟨a, ha⟩ : A) hy
  rwa [Subalgebra.smul_def] at h

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hxy : IsUnitIn R (x * y)) : IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul hxy.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.2.1
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.2.1
    field_simp
  rw [this]
  exact R.mul_mem hy hxy.2.2

theorem pow_mul_mem_spanIn_of_le {A : Subalgebra k K} {S : Set K} {u g : K} (hu : u ∈ A) {n N : ℕ} (hn : n ≤ N)
    (h : u ^ n * g ∈ spanIn A S) : u ^ N * g ∈ spanIn A S := by
  have : u ^ N * g = u ^ (N - n) * (u ^ n * g) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
  rw [this]
  exact mul_mem_spanIn (A.pow_mem hu _) h

theorem exists_uniform_pow_mul_mem_spanIn {ι : Type*} [Finite ι] (s : ι → K) (A : ι → Subalgebra k K) (S : ι → Set K)
    (hSf : ∀ i, (S i).Finite) (hA : ∀ i l, s l / s i ∈ A i)
    (h : ∀ i l, ∀ g ∈ S l, ∃ n : ℕ, (s l / s i) ^ n * g ∈ spanIn (A i) (S i)) :
    ∃ N : ℕ, ∀ i l, ∀ g ∈ S l, (s l / s i) ^ N * g ∈ spanIn (A i) (S i) := by
  classical
  let c : ι → ι → K → ℕ := fun i l g => if hg : g ∈ S l then Classical.choose (h i l g hg) else 0
  have hT : (⋃ i, ⋃ l, (c i l) '' S l).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun l => (hSf l).image _
  obtain ⟨N, hN⟩ := hT.bddAbove
  refine ⟨N, fun i l g hg => ?_⟩
  have hle : c i l g ≤ N := hN (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨l, ⟨g, hg, rfl⟩⟩⟩)
  have hc : (s l / s i) ^ (c i l g) * g ∈ spanIn (A i) (S i) := by
    simp only [c, dif_pos hg]
    exact Classical.choose_spec (h i l g hg)
  exact pow_mul_mem_spanIn_of_le (hA i l) hle hc

section
variable {ι : Type*} (s : ι → K) (A : ι → Subalgebra k K) (S : ι → Set K) (N : ℕ)

theorem pow_succ_mul_div_pow_succ_mul_eq {i l : ι} {f g : K} (hsi : s i ≠ 0) (hf : f ≠ 0) :
    s l ^ (N + 1) * g / (s i ^ (N + 1) * f) = (s l / s i) * ((s l / s i) ^ N * g) / f := by
  rw [div_pow]
  field_simp
  ring

theorem pow_succ_mul_div_mem_of_le (hs : ∀ i, s i ≠ 0) (hA : ∀ i l, s l / s i ∈ A i)
    (hN : ∀ i l, ∀ g ∈ S l, (s l / s i) ^ N * g ∈ spanIn (A i) (S i))
    {R : Subalgebra k K} {i : ι} {f : K} (hf : f ≠ 0) (hiR : A i ≤ R) (hfR : ∀ g ∈ S i, g / f ∈ R)
    (l : ι) (g : K) (hg : g ∈ S l) : s l ^ (N + 1) * g / (s i ^ (N + 1) * f) ∈ R := by
  rw [pow_succ_mul_div_pow_succ_mul_eq s N (hs i) hf]
  exact div_mem_of_mem_spanIn hiR hfR (mul_mem_spanIn (hA i l) (hN i l g hg))

theorem le_and_div_mem_of_pow_succ_mul_div_mem (hs : ∀ i, s i ≠ 0) (hSne : ∀ i, ∀ f ∈ S i, f ≠ 0) (hA : ∀ i l, s l / s i ∈ A i)
    (hN : ∀ i l, ∀ g ∈ S l, (s l / s i) ^ N * g ∈ spanIn (A i) (S i))
    {R : Subalgebra k K} {a : ι} {g₀ : K} (hg₀ : g₀ ∈ S a) (haR : A a ≤ R) (hg₀R : ∀ g ∈ S a, g / g₀ ∈ R)
    (hdom : ∀ i, IsUnitIn R (s i / s a) → A i ≤ R)
    {i : ι} {f : K} (hf : f ∈ S i)
    (h : ∀ l, ∀ g ∈ S l, s l ^ (N + 1) * g / (s i ^ (N + 1) * f) ∈ R) :
    A i ≤ R ∧ ∀ g ∈ S i, g / f ∈ R := by
  have hf0 := hSne i f hf
  have hg00 := hSne a g₀ hg₀
  have hx := h a g₀ hg₀
  have hy := pow_succ_mul_div_mem_of_le s A S N hs hA hN hg00 haR hg₀R i f hf
  have hyU : IsUnitIn R (s i ^ (N + 1) * f / (s a ^ (N + 1) * g₀)) := by
    refine ⟨hy, div_ne_zero (mul_ne_zero (pow_ne_zero _ (hs i)) hf0)
      (mul_ne_zero (pow_ne_zero _ (hs a)) hg00), ?_⟩
    rw [inv_div]
    exact hx
  rw [pow_succ_mul_div_pow_succ_mul_eq s N (hs a) hg00, mul_div_assoc] at hyU
  have hz : (s i / s a) ^ N * f / g₀ ∈ R := div_mem_of_mem_spanIn haR hg₀R (hN a i f hf)
  have hu := isUnitIn_of_isUnitIn_mul (haR (hA a i)) hz hyU
  refine ⟨hdom i hu, fun g hg => ?_⟩
  have := h i g hg
  rwa [mul_div_mul_left _ _ (pow_ne_zero _ (hs i))] at this

end

theorem le_of_le_of_isUnitIn_div [FaithfulSMul k K] (hB : ChartAxioms k) {ι : Type*} {Y : PointSpace k K} (s : ι → K)
    (A : ι → Subalgebra k K) (hD : ∀ i, spec (A i) = {R | R ∈ Y ∧ ∀ l, s l / s i ∈ R}) (hs : ∀ i, s i ≠ 0)
    {R' : Subalgebra k K} (hR' : IsLocalSubalgebra R') (a i : ι) (haR : A a ≤ R') (hu : IsUnitIn R' (s i / s a)) : A i ≤ R' := by
  obtain ⟨R, hR, hdomR⟩ := (hB.centre hR' haR).exists
  have hR2 := hR
  rw [hD a] at hR2
  have hia : s i / s a ∈ R := hR2.2 i
  have hUR : IsUnitIn R (s i / s a) := by
    by_contra hn
    have : s i / s a ∈ nonUnitsIn R' := hdomR.2 ⟨hia, hn⟩
    exact this.2 hu
  have hRi : R ∈ spec (A i) := by
    rw [hD i]
    refine ⟨hR2.1, fun l => ?_⟩
    have : s l / s i = (s l / s a) * (s i / s a)⁻¹ := by
      rw [inv_div]
      field_simp [hs a, hs i]
    rw [this]
    exact R.mul_mem (hR2.2 l) hUR.2.2
  exact ((hB.spec_iff.1 hRi).2.1).trans hdomR.1

theorem exists_pow_mul_mem_spanIn_of_isGeneratedOn [FaithfulSMul k K] (hB : ChartAxioms k) (hId : IdealSheafProperties k) {J : IdealSheaf k K} {Ai Al : Subalgebra k K}
    {Si Sl : Set K} {u g : K} (hAi : IsNormalAffineChart Ai) (hu : u ∈ Ai) (hu0 : u ≠ 0) (hsub : spec (away Ai u) ⊆ spec Al)
    (hGi : IsGeneratedOn Ai J Si) (hGl : IsGeneratedOn Al J Sl) (hg : g ∈ Sl) : ∃ n : ℕ, u ^ n * g ∈ spanIn Ai Si := by
  have hsp : spec (away Ai u) = {R ∈ spec Ai | IsUnitIn R u} := (hB.away_chart hAi hu hu0).2
  have hG' : IsGeneratedOn (away Ai u) J Si :=
    ⟨hGi.1.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.le_away Ai u), fun R hR => hGi.2 R (by rw [hsp] at hR; exact hR.1)⟩
  have hgsec : g ∈ sections (away Ai u) J := by
    refine ⟨hB.mem_local.2 fun R hR => ?_, fun R hR => ?_⟩
    · exact (hB.spec_iff.1 (hsub hR)).2.1 (hGl.1 hg)
    · rw [hGl.2 R (hsub hR)]
      exact Submodule.subset_span hg
  rw [(hId.sec_gen hG').1] at hgsec
  exact (hB.span_away hu hu0).1 hgsec

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
