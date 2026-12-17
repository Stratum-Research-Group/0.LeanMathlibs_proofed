import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedFractionPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {kb : Type u} [Field kb] {D : Type u} [CommRing D] [IsDomain D] [Algebra kb D] {n : ℕ}
  (𝒟 : (Fin n → ℤ) → Submodule kb D) [GradedAlgebra 𝒟]

open Classical in
theorem iSupIndep_piece : iSupIndep (piece 𝒟) := by
  apply iSupIndep_of_dfinsupp_lsum_injective
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hf
  have hf' : ∑ i ∈ f.support, ((f i : piece 𝒟 i) : FractionRing D) = 0 := by
    simpa [DFinsupp.sum] using hf
  have hrep : ∀ i, ∃ m : Fin n → ℤ, ∃ a b : D, a ∈ 𝒟 (i + m) ∧ b ∈ 𝒟 m ∧ b ≠ 0 ∧
      ((f i : piece 𝒟 i) : FractionRing D) =
        algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b := fun i => (f i).2
  choose m a b ha hb hb0 hfe using hrep
  set s := f.support
  set B : D := ∏ j ∈ s, b j
  set M : Fin n → ℤ := ∑ j ∈ s, m j
  let c : (Fin n → ℤ) → D := fun i => a i * ∏ j ∈ s.erase i, b j
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hb0 j
  have h1 : ∀ i ∈ s, algebraMap D (FractionRing D) B * ((f i : piece 𝒟 i) : FractionRing D) =
      algebraMap D (FractionRing D) (c i) := by
    intro i hi
    rw [hfe i]
    have hBi : B = b i * ∏ j ∈ s.erase i, b j := (Finset.mul_prod_erase s b hi).symm
    have := algebraMap_ne_zero (hb0 i)
    rw [hBi]; simp only [c, map_mul]; field_simp
  have hc : ∀ i ∈ s, c i ∈ 𝒟 (i + M) := by
    intro i hi
    have hp : (∏ j ∈ s.erase i, b j) ∈ 𝒟 (∑ j ∈ s.erase i, m j) :=
      SetLike.prod_mem_graded 𝒟 m b (F := s.erase i) fun j _ => hb j
    refine mem_of_mem_of_eq 𝒟 (SetLike.GradedMul.mul_mem (ha i) hp) ?_
    rw [add_assoc, Finset.add_sum_erase s m hi]
  have hsum : ∑ i ∈ s, c i = 0 := by
    apply IsFractionRing.injective D (FractionRing D)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl h1, ← Finset.mul_sum, hf', mul_zero]
  ext l0
  simp only [DFinsupp.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero]
  by_cases hl0 : l0 ∈ s
  · have hd := congrArg (fun z => (DirectSum.decompose 𝒟 z (l0 + M) : D)) hsum
    simp only [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
      DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hd
    rw [Finset.sum_eq_single l0 (fun i hi hne => DirectSum.decompose_of_mem_ne 𝒟 (hc i hi)
      (fun h => hne (add_right_cancel h))) (fun h => (h hl0).elim),
      DirectSum.decompose_of_mem_same 𝒟 (hc l0 hl0)] at hd
    have := h1 l0 hl0
    rw [hd, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (algebraMap_ne_zero hB0)
  · rw [DFinsupp.notMem_support_iff.1 hl0]; rfl

theorem algebraMap_mem_iSup_piece (a : D) : algebraMap D (FractionRing D) a ∈ ⨆ l, piece 𝒟 l := by
  classical
  have h := DirectSum.sum_support_decompose 𝒟 a
  rw [← h, map_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i (algebraMap_mem_piece 𝒟 (DirectSum.decompose 𝒟 a i).2)

theorem exists_eq_div_iSup_piece (x : FractionRing D) : ∃ a ∈ ⨆ l, piece 𝒟 l, ∃ b ∈ ⨆ l, piece 𝒟 l, b ≠ 0 ∧ x = a / b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
  exact ⟨algebraMap D (FractionRing D) a, algebraMap_mem_iSup_piece 𝒟 a, algebraMap D (FractionRing D) b,
    algebraMap_mem_iSup_piece 𝒟 b, algebraMap_ne_zero (nonZeroDivisors.ne_zero hb), rfl⟩

noncomputable def grading : TorusGrading kb (FractionRing D) n where
  pc := piece 𝒟
  one := one_mem_piece_zero 𝒟
  mul := mul_mem_piece_add 𝒟
  inv := inv_mem_piece_neg 𝒟
  indep := iSupIndep_piece 𝒟
  frac := exists_eq_div_iSup_piece 𝒟

theorem grading_piece (l : Fin n → ℤ) : (grading 𝒟).pc l = piece 𝒟 l := rfl

variable (kb D) in
noncomputable def toFractionField : D →ₐ[kb] FractionRing D := IsScalarTower.toAlgHom kb D (FractionRing D)

variable (kb D) in
noncomputable def chartRing : Subalgebra kb (FractionRing D) := (toFractionField kb D).range

variable (kb D) in
noncomputable def equivChartRing : D ≃ₐ[kb] chartRing kb D :=
  AlgEquiv.ofInjective (toFractionField kb D) (IsFractionRing.injective D (FractionRing D))

theorem equivChartRing_apply (x : D) :
    ((equivChartRing kb D x : chartRing kb D) : FractionRing D) = algebraMap D (FractionRing D) x := rfl

theorem algebraMap_mem_chartRing (a : D) : algebraMap D (FractionRing D) a ∈ chartRing kb D := ⟨a, rfl⟩

theorem isHomogeneous_chartRing : (grading 𝒟).IsHomogeneous (chartRing kb D) := by
  classical
  rintro x ⟨a, rfl⟩
  have h := DirectSum.sum_support_decompose 𝒟 a
  show algebraMap D (FractionRing D) a ∈ _
  rw [← h, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    ⟨algebraMap_mem_piece 𝒟 (DirectSum.decompose 𝒟 a i).2, algebraMap_mem_chartRing _⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
