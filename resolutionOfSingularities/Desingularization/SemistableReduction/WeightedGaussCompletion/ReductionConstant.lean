import Desingularization.SemistableReduction.WeightedGaussCompletion.ReductionMembership
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisReduction

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem reductionConstant_of_existsFrameOverEtaleExtension {p : ℕ} [Fact p.Prime] (h3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) : ReductionConstantOfConstantOnGenerators.{u} p := by
  intro KK _ _ _ _ Z hW N O hN hKN hLN hO DD _ _ C ρ hC hint hsmall hK hR y a hy
  have : CompleteSpace Z.K' := Z.cpl.completeSpace_coe
  have : CharP Z.K' p := Z.K'.subtype.charP Subtype.val_injective p
  obtain ⟨θ, g, K1, rfl, -, hgm, -, hgθ, -, M', hM'F, hWM⟩ :=
    h3 Z.K' Z.K' Z.F (RingHom.id _) Z.F.P Z.Kc 0 Z.e 0 Fin.elim0 Z.s Fin.elim0 Z.θ₀ hW
      (fun _ => rfl) Z.sph (fun x hx => hx) (isOrthonormalPBasis_fin_zero_of_perfect Z.F.P Z.F.perf _)
      (isOrthonormalPBasis_sumElim_fin_zero_left _ _ Z.opb) (isOrthonormalPBasis_sumElim_fin_zero_right _ _ Z.F.opb) Z.Kc_eq Z.sep (fun x hx => Z.B_le hx)
  have hMid : Z.F.M.map (RingHom.id Z.K') = Z.F.M := by ext; rfl
  rw [hMid] at hWM
  have hMu : IsUnit Z.F.M.det := SubfieldImageRadius.isUnit_det_of_lowerTriangular _ (fun a => (Z.F.diag a).2) Z.F.tri
  have hM'u : IsUnit M'.det :=
    SubfieldImageRadius.isUnit_det_of_lowerTriangular M' (fun a => by rw [hM'F.1 a]; exact (Z.F.diag a).2) hM'F.2.1
  let x' : Fin Z.F.m → KK := fun b => ∑ l, ((M' b l : Z.K') : KK) * Z.h l
  have hxle : ∀ b, ‖x' b‖ ≤ 1 := by
    intro b
    have e := sum_matrix_mul_apply_mul (M' * Z.F.M⁻¹) Z.F.M Z.h b
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMu, Matrix.mul_one] at e
    show ‖∑ l, ((M' b l : Z.K') : KK) * Z.h l‖ ≤ 1
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun c _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hWM b c).1 (norm_nonneg _) (Z.x_le c)
  have hxN : ∀ b, x' b ∈ N := fun b =>
    N.sum_mem fun l _ => N.mul_mem (hKN (M' b l).2) (hLN (Z.h_mem l))
  have hFEN : Z.compositum ≤ N := by
    refine sup_le ?_ hLN
    intro z hz
    obtain ⟨x, _, rfl⟩ := Subfield.mem_map.1 hz
    exact hKN x.2
  have hHN : Z.compositum.topologicalClosure ≤ N := Subfield.topologicalClosure_minimal _ hFEN hN
  have hFE : ∀ y : O, (y : KK) ∈ Z.compositum → ρ y ∈ C := by
    refine reduction_mem_of_mem_sup hO hC (Z.F.P.map Z.K'.subtype) Z.L ?_ ?_ hLN hR
    · intro r hr
      obtain ⟨x, hx, hxr⟩ := Z.F.onto r hr
      exact ⟨(x : KK), Subfield.mem_map.2 ⟨x, hx, rfl⟩, hxr⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := Subfield.mem_map.1 hz
      exact hKN x.2
  have hHH : ∀ y : O, (y : KK) ∈ Z.compositum.topologicalClosure → ρ y ∈ C :=
    reduction_mem_of_mem_topologicalClosure hO hC hsmall Z.compositum hFEN hFE
  have hKc : ∀ z : Z.K', z ∈ Z.Kc → (z : KK) ∈ Z.compositum.topologicalClosure := by
    intro z hz
    have hz' : z ∈ closure ((Z.F.P ⊔ Subfield.closure (Set.range Z.s) : Subfield Z.K') : Set Z.K') := by
      rw [← Z.Kc_eq]; exact hz
    have hle : Z.F.P ⊔ Subfield.closure (Set.range Z.s) ≤ Z.compositum.comap Z.K'.subtype := by
      refine sup_le (fun w hw => ?_) (Subfield.closure_le.2 ?_)
      · exact Subfield.mem_comap.2
          ((le_sup_left : Z.F.P.map Z.K'.subtype ≤ Z.F.P.map Z.K'.subtype ⊔ Z.L)
            (Subfield.mem_map.2 ⟨w, hw, rfl⟩))
      · rintro _ ⟨i, rfl⟩; exact Subfield.mem_comap.2 (Z.s_mem i)
    exact map_mem_closure continuous_subtype_val hz' fun w hw => Subfield.mem_comap.1 (hle hw)
  let φ : Z.Kc →+* Z.compositum.topologicalClosure :=
    { toFun := fun z => ⟨((z : Z.K') : KK), hKc z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hθ : IsAlgebraic Z.compositum.topologicalClosure ((θ : Z.K') : KK) := by
    refine ⟨g.map φ, (hgm.map φ).ne_zero, ?_⟩
    have hc : (algebraMap Z.compositum.topologicalClosure KK).comp φ = Z.K'.subtype.comp (algebraMap Z.Kc Z.K') :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc,
      show ((θ : Z.K') : KK) = Z.K'.subtype θ from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      hgθ, map_zero]
  let S := (algebraicClosure Z.compositum.topologicalClosure KK).toSubfield
  have hS : ∀ w ∈ Z.compositum.topologicalClosure, w ∈ S := fun w hw =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : Z.compositum.topologicalClosure))
  have hK1S : Z.Kc ⊔ Subfield.closure {θ} ≤ S.comap Z.K'.subtype := by
    refine sup_le (fun w hw => Subfield.mem_comap.2 (hS _ (hKc w hw))) ?_
    rw [Subfield.closure_le, Set.singleton_subset_iff]
    exact Subfield.mem_comap.2 (mem_algebraicClosure_iff.2 hθ)
  have hxalg : ∀ b, IsAlgebraic Z.compositum.topologicalClosure (x' b) := by
    intro b
    refine mem_algebraicClosure_iff.1 (S.sum_mem fun l _ => S.mul_mem ?_ ?_)
    · exact Subfield.mem_comap.1 (hK1S (hM'F.2.2 b l))
    · exact hS _ (Subfield.le_topologicalClosure _
        ((le_sup_right : Z.L ≤ Z.F.P.map Z.K'.subtype ⊔ Z.L) (Z.h_mem l)))
  let xO : Fin Z.F.m → O := fun b => ⟨x' b, (hO _).2 ⟨hxN b, hxle b⟩⟩
  have hxC : ∀ b, ρ (xO b) ∈ C := fun b =>
    reduction_mem_of_isAlgebraic hO hC hint Z.compositum.topologicalClosure hHN hHH (xO b) (hxalg b)
  have e := sum_matrix_mul_apply_mul (Z.F.M * M'⁻¹) M' Z.h a
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM'u, Matrix.mul_one] at e
  let cO : Fin Z.F.m → O := fun b =>
    ⟨(((Z.F.M * M'⁻¹) a b : Z.K') : KK), (hO _).2 ⟨hKN ((Z.F.M * M'⁻¹) a b).2, (hWM a b).2⟩⟩
  have hyO : y = ∑ b, cO b * xO b := by
    apply Subtype.ext
    rw [hy, e]
    push_cast
    rfl
  rw [hyO, map_sum]
  exact C.sum_mem fun b _ => by rw [map_mul]; exact C.mul_mem (hK (cO b) ((Z.F.M * M'⁻¹) a b).2) (hxC b)

end Desingularization.SemistableReduction.AdditivePolynomials
