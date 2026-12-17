import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.GaloisData
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure ReductionData (S : IntermediateFieldData K) where
  m : ℕ
  h : Fin m → K
  hL : ∀ l, h l ∈ S.L
  M : Matrix (Fin m) (Fin m) K
  hK1 : ∀ a l, M a l ∈ S.invariantField
  tri : ∀ a l, a < l → M a l = 0
  diagP : ∀ a, M a a ∈ S.P
  diag0 : ∀ a, M a a ≠ 0
  x1 : ∀ a, ‖∑ l, M a l * h l‖ ≤ 1
  orth : ∀ c : Fin m → K, (∀ a, c a ∈ S.invariantField) → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * ∑ l, M b l * h l‖

namespace ReductionData
variable {S : IntermediateFieldData K} (F : ReductionData S)

def point (a : Fin F.m) : K := ∑ l, F.M a l * F.h l

theorem x_one (a : Fin F.m) : ‖F.point a‖ ≤ 1 := F.x1 a

theorem h_mem (l : Fin F.m) : F.h l ∈ S.subgroup := S.extension_le_ambient (S.lower_le_extension (F.hL l))
theorem maximalIdeal_mem (a l : Fin F.m) : F.M a l ∈ S.subgroup := S.intermediate_le_ambient (F.hK1 a l)
theorem x_mem (a : Fin F.m) : F.point a ∈ S.subgroup :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (F.maximalIdeal_mem a l) (F.h_mem l)

theorem sigma_x {σ : S.subgroup ≃+* S.subgroup} (hσ : σ ∈ galoisSubgroup S) (a : Fin F.m) :
    (σ ⟨F.point a, F.x_mem a⟩ : K) = ∑ l, (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K) * F.h l := by
  have e : (⟨F.point a, F.x_mem a⟩ : S.subgroup) = ∑ l, (⟨F.M a l, F.maximalIdeal_mem a l⟩ : S.subgroup) * ⟨F.h l, F.h_mem l⟩ :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; simp [point])
  rw [e, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Subfield.coe_mul, hσ.lfix ⟨F.h l, F.h_mem l⟩ (F.hL l)]

theorem mem_of_entries (T : Subfield K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j ∈ T) :
    A.det ∈ T := by
  rw [Matrix.det_apply']
  exact T.sum_mem fun p _ => T.mul_mem (intCast_mem T _) (T.prod_mem fun i _ => hA _ _)

theorem entries_inv (T : Subfield K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j ∈ T) :
    ∀ i j, A⁻¹ i j ∈ T := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine T.mul_mem (T.inv_mem (mem_of_entries T A hA)) ?_
  rw [Matrix.adjugate_apply]
  refine mem_of_entries T _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs; exacts [T.one_mem, T.zero_mem]
  · exact hA _ _

end ReductionData

namespace ReductionData
variable {S : IntermediateFieldData K} (F : ReductionData S)

theorem exists_subring {σ : S.subgroup ≃+* S.subgroup} (hσ : σ ∈ galoisSubgroup S) :
    ∃ A : Matrix (Fin F.m) (Fin F.m) K, (∀ a b, A a b ∈ S.invariantField) ∧ (∀ a b, ‖A a b‖ ≤ 1) ∧
      (∀ a b, a < b → A a b = 0) ∧ (∀ a, ‖A a a - 1‖ < 1) ∧
      (∀ a, (σ ⟨F.point a, F.x_mem a⟩ : K) = ∑ b, A a b * F.point b) ∧
      (∀ a l, (A * F.M) a l = (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K)) := by
  classical
  set Mσ : Matrix (Fin F.m) (Fin F.m) K := Matrix.of fun a l => (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K)
  have hlow : F.M.BlockTriangular OrderDual.toDual := fun i j hij => F.tri i j hij
  have hdet : F.M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular F.M hlow]
    exact Finset.prod_ne_zero_iff.2 fun a _ => F.diag0 a
  haveI : Invertible F.M := F.M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hdet)
  have hMσlow : Mσ.BlockTriangular OrderDual.toDual := fun i j hij => by
    have h0 : (⟨F.M i j, F.maximalIdeal_mem i j⟩ : S.subgroup) = 0 := Subtype.ext (by
      show F.M i j = ((0 : S.subgroup) : K)
      rw [F.tri i j hij]; simp)
    simp only [Mσ, Matrix.of_apply, h0, map_zero]; simp
  set A := Mσ * F.M⁻¹
  have hAM : A * F.M = Mσ := by
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hAlow : A.BlockTriangular OrderDual.toDual :=
    hMσlow.mul (Matrix.blockTriangular_inv_of_blockTriangular hlow)
  have hAK1 : ∀ a b, A a b ∈ S.invariantField := fun a b => by
    show (Mσ * F.M⁻¹) a b ∈ S.invariantField
    rw [Matrix.mul_apply]
    exact S.invariantField.sum_mem fun l _ => S.invariantField.mul_mem ((hσ.kmap _ (F.hK1 a l)).1)
      (entries_inv S.invariantField F.M F.hK1 l b)
  have hsig : ∀ a, (σ ⟨F.point a, F.x_mem a⟩ : K) = ∑ b, A a b * F.point b := fun a => by
    rw [F.sigma_x hσ a]
    have : ∀ l, (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K) = ∑ b, A a b * F.M b l := fun l => by
      rw [← Matrix.mul_apply, hAM]; rfl
    simp only [this, point, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  refine ⟨A, hAK1, fun a b => ?_, fun a b hab => hAlow hab, fun a => ?_, hsig, fun a l => by rw [hAM]; rfl⟩
  · have := F.orth (fun b => A a b) (fun b => hAK1 a b) b
    have hs := hsig a
    simp only [point] at hs
    rw [← hs] at this
    have e : ‖(σ ⟨F.point a, F.x_mem a⟩ : K)‖ = ‖F.point a‖ := hσ.iso _
    simp only [point] at e this
    rw [e] at this; exact this.trans (F.x1 a)
  · have hd : (A * F.M) a a = A a a * F.M a a := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with h | h
        · rw [F.tri b a h, mul_zero]
        · rw [hAlow h, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hAM] at hd
    simp only [Mσ, Matrix.of_apply] at hd
    have hM0 : F.M a a ≠ 0 := F.diag0 a
    have hne : (⟨F.M a a, F.maximalIdeal_mem a a⟩ : S.subgroup) ≠ 0 := fun h0 => hM0 (by
      have := congrArg Subtype.val h0; simpa using this)
    have hp := hσ.pfix ⟨F.M a a, F.maximalIdeal_mem a a⟩ (F.diagP a) hne
    have eA : A a a - 1 = ((σ ⟨F.M a a, F.maximalIdeal_mem a a⟩ : K) - F.M a a) / F.M a a := by
      rw [hd]; field_simp
    rw [eA, norm_div]
    exact (div_lt_one (norm_pos_iff.2 hM0)).2 hp

end ReductionData

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
