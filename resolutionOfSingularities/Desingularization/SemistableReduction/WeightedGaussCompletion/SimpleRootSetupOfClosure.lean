import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootSetupOfEmbedding
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1)

theorem simpleRootSetup_baseClosure : (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosure = Z.Kc.map (baseFieldEmbedding Z) := topologicalClosure_perfectAdjoinExtensionBasis Z

theorem simpleRootSetup_baseClosureAdjoinRoot (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) :
    (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot = K1.map (baseFieldEmbedding Z) := by
  rw [hK1, Subfield.map_sup, RingHom.map_field_closure, Set.image_singleton]
  show (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosure ⊔ Subfield.closure {((θ : Z.K') : KK)} = _
  rw [simpleRootSetup_baseClosure]
  rfl

theorem perfectSubfield_le_baseClosureAdjoinRoot (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) :
    (simpleRootSetup Z θ g hm hg1 hg0 hgd).P ≤ (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot := by
  have h1 : (simpleRootSetup Z θ g hm hg1 hg0 hgd).P ≤ perfectAdjoinExtensionBasis Z := by
    rintro x ⟨y, hy, rfl⟩
    exact Subfield.mem_map.2 ⟨y, le_sup_left (a := Z.F.P) hy, rfl⟩
  exact fun x hx => (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosure_le_baseClosureAdjoinRoot (le_topologicalClosure _ (h1 hx))

end ResidueFieldFrameSetup

theorem det_ne_zero_of_lowerTriangular {E : Type u} [Field E] {m : ℕ} (M : Matrix (Fin m) (Fin m) E)
    (htri : ∀ a l, a < l → M a l = 0) (hd : ∀ a, M a a ≠ 0) : M.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular M (fun i j hij => htri i j hij)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hd a

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK)

theorem sum_mul_generators_eq_of_frameMatrix (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (a : Fin Z.F.m) :
    ∑ l, ((M' a l : Z.K') : KK) * Z.h l =
      ∑ b, (((M' * Z.F.M⁻¹) a b : Z.K') : KK) * ∑ l, ((Z.F.M b l : Z.K') : KK) * Z.h l := by
  have hdet : Z.F.M.det ≠ 0 := det_ne_zero_of_lowerTriangular _ Z.F.tri fun a => (Z.F.diag a).2
  have hC : M' = (M' * Z.F.M⁻¹) * Z.F.M := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  set C := M' * Z.F.M⁻¹
  have hM : ∀ l, M' a l = ∑ b, C a b * Z.F.M b l := fun l => by
    rw [← Matrix.mul_apply, ← hC]
  simp only [hM, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end ResidueFieldFrameSetup

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK)

theorem norm_sum_le_one_of_matrixDistLe (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (hWi : MatrixDistLe M' Z.F.M 1) (a : Fin Z.F.m) :
    ‖∑ l, ((M' a l : Z.K') : KK) * Z.h l‖ ≤ 1 := by
  rw [sum_mul_generators_eq_of_frameMatrix]
  refine norm_sum_le_of_norm_le _ _ zero_le_one fun b _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hWi a b).1 (norm_nonneg _) (Z.x_le b)

theorem norm_coeff_le_norm_sum_frame (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (K1 : Subfield Z.K')
    (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M') (hWi : MatrixDistLe M' Z.F.M 1) (c : Fin Z.F.m → KK)
    (hc : ∀ a, c a ∈ K1.map (baseFieldEmbedding Z)) (a : Fin Z.F.m) :
    ‖c a‖ ≤ ‖∑ b, c b * ∑ l, ((M' b l : Z.K') : KK) * Z.h l‖ := by
  choose c' hc' hcc using fun a => Subfield.mem_map.1 (hc a)
  have hceq : c = fun a => ((c' a : Z.K') : KK) := funext fun a => (hcc a).symm
  subst hceq
  have hdetM : Z.F.M.det ≠ 0 := det_ne_zero_of_lowerTriangular _ Z.F.tri fun a => (Z.F.diag a).2
  have hdetM' : M'.det ≠ 0 := det_ne_zero_of_lowerTriangular _ hM'.2.1 fun a => by
    rw [hM'.1 a]
    exact (Z.F.diag a).2
  set C := M' * Z.F.M⁻¹
  set D := Z.F.M * M'⁻¹
  have hCD : C * D = 1 := by
    simp only [C, D, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z.F.M⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetM),
      Matrix.one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetM')]
  set d : Fin Z.F.m → Z.K' := fun k => ∑ b, c' b * C b k
  have hsum : ∑ b, ((c' b : Z.K') : KK) * ∑ l, ((M' b l : Z.K') : KK) * Z.h l =
      ∑ k, (d k : KK) * ∑ l, ((Z.F.M k l : Z.K') : KK) * Z.h l := by
    have hx : ∀ b, ∑ l, ((M' b l : Z.K') : KK) * Z.h l =
        ∑ k, ((C b k : Z.K') : KK) * ∑ l, ((Z.F.M k l : Z.K') : KK) * Z.h l :=
      fun b => sum_mul_generators_eq_of_frameMatrix Z M' b
    simp_rw [hx]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [d, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hc'd : c' a = ∑ k, d k * D k a := by
    have : c' a = ∑ b, c' b * (C * D) b a := by
      rw [hCD]
      simp [Matrix.one_apply]
    rw [this]
    simp only [d, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  have : ‖((c' a : Z.K') : KK)‖ = ‖c' a‖ := rfl
  rw [this, hc'd]
  refine norm_sum_le_of_norm_le _ _ (norm_nonneg _) fun k _ => ?_
  rw [norm_mul]
  calc ‖d k‖ * ‖D k a‖ ≤ ‖d k‖ * 1 := mul_le_mul_of_nonneg_left (hWi k a).2 (norm_nonneg _)
    _ = ‖d k‖ := mul_one _
    _ ≤ _ := Z.orth d k

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
