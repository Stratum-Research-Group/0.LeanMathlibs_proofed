import Desingularization.SemistableReduction.LogChartAlgebra.UnitPart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTranslation_of_mem (hTP : ExistsUniqueTaylorMapAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem y_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} ∪ Set.range c.y) :=
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  rw [← c.maxl] at h
  exact h.1

theorem W_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i : Fin c.d) : c.W i ∈ R := by
  have h := c.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  rw [MvPolynomial.aeval_X] at h
  exact h.1

theorem hasCoeffsIn_unitPart_of_isLogTranslation (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) (a : Fin c.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c.e a) := by
  refine hasCoeffsIn_unitPart_of_closure_eq_top R τ h0 c.e _ (closure_range_single_eq_top c.r) ?_ a
  rintro _ ⟨i, rfl⟩
  have hU : unitPart τ c.e (Pi.single i 1) = 1 + X (Sum.inl i) := by
    unfold unitPart
    rw [laurentMonomial_single, hT.1 i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp
  rw [hU]
  classical
  intro d
  rw [map_add]
  refine R.add_mem (hasCoeffsIn_one R d) ?_
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_unitPart_other_logCoord (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c1 1 τ) (a : Fin c2.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c2.e a) := by
  have hk := hasCoeffsIn_of_isLogTranslation_of_mem hTP π R hR c1 τ h0 hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c1.bdry
  have hg := hMonoidMonomialsAreMonomial K π R hR hπ c1 a₀ ha₀
  have hgR : laurentMonomial c1.e a₀ ∈ R := hg.1.1
  have hgC : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {laurentMonomial c1.e a₀}) (τ (laurentMonomial c1.e a₀)) := by
    rw [map_laurentMonomial_eq_C_mul_unitPart]; exact hasCoeffsIn_C_mul R _ (hasCoeffsIn_unitPart_of_isLogTranslation π R c1 τ h0 hT a₀)
  refine hasCoeffsIn_unitPart_of_closure_eq_top R τ h0 c2.e c2.Q c2.gen ?_ a
  intro b hb
  have hm := (hMonoidMonomialsAreMonomial K π R hR hπ c2 b hb).1
  have hgrad : laurentMonomial c1.e a₀ ∈ Desingularization.LogRegularModels.radical R {laurentMonomial c2.e b} := by
    have h1 : laurentMonomial c1.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
      rw [hrad]; exact ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := h1
    have h2 : laurentMonomial c1.e a₀ ^ n ∈ Desingularization.LogRegularModels.radical R {laurentMonomial c2.e b} := by
      apply MonomialSpanIdeals.spanIn_radical_subset
      exact (Submodule.span_mono hm.2.2) hn
    obtain ⟨-, N, hN⟩ := h2
    exact ⟨hgR, n * N, by rw [pow_mul]; exact hN⟩
  have := hTaylorPreservesMonomialDivisor K R hR τ (laurentMonomial c1.e a₀) (laurentMonomial c2.e b) h0 hk hgR (laurentMonomial_ne_zero _ _) hgC hm.1 hm.2.1 hgrad
  exact hasCoeffsIn_C_inv_mul R (laurentMonomial_ne_zero _ _) this

theorem exists_subst_eq_of_isLogTranslation (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ1 : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K)
    (τ2 : K →ₐ[k] MvPowerSeries (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) K)
    (h01 : ∀ f, constantCoeff (τ1 f) = f) (hT1 : IsLogTranslation c1 1 τ1)
    (h02 : ∀ f, constantCoeff (τ2 f) = f) (hT2 : IsLogTranslation c2 1 τ2) :
    ∃ cc : (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) → MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K,
      Desingularization.SemistableReduction.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc ∧ ∀ f, τ1 f = subst cc (τ2 f) := by
  have hk := hasCoeffsIn_of_isLogTranslation_of_mem hTP π R hR c1 τ1 h01 hT1
  let cc : (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) → MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K :=
    Sum.elim (fun i => unitPart τ1 c2.e (Pi.single i 1) - 1)
      (Sum.elim (fun i => τ1 (c2.y i) - C (c2.y i)) (fun i => τ1 (c2.W i) - C (c2.W i)))
  have hsubC : ∀ x : K, x ∈ R → HasCoeffsIn (R : Set K) (τ1 x - C x) ∧ constantCoeff (τ1 x - C x) = 0 := by
    intro x hx
    refine ⟨fun d => ?_, by rw [map_sub, h01, constantCoeff_C, sub_self]⟩
    classical
    rw [map_sub, coeff_C]
    split_ifs
    · exact R.sub_mem (hk x hx d) hx
    · rw [sub_zero]; exact hk x hx d
  have hcc : Desingularization.SemistableReduction.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc := by
    rintro (i | i | i)
    · refine ⟨fun d => ?_, ?_⟩
      · show coeff d (unitPart τ1 c2.e (Pi.single i 1) - 1) ∈ (R : Set K)
        rw [map_sub]
        exact R.sub_mem (hasCoeffsIn_unitPart_other_logCoord hTP hMonoidMonomialsAreMonomial hTaylorPreservesMonomialDivisor π R hR hπ c1 c2 τ1 h01 hT1 _ d) (hasCoeffsIn_one R d)
      · show constantCoeff (unitPart τ1 c2.e (Pi.single i 1) - 1) = 0
        rw [map_sub, constantCoeff_unitPart τ1 h01, map_one, sub_self]
    · exact hsubC _ (y_mem c2 i)
    · exact hsubC _ (W_mem c2 i)
  have ha : HasSubst cc := hasSubst_of_constantCoeff_zero fun s => (hcc s).2
  let Φ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K :=
    ((substAlgHom ha).restrictScalars k).comp τ2
  have hΦ : ∀ f, Φ f = subst cc (τ2 f) := fun f => by simp [Φ, coe_substAlgHom]
  have hΦ0 : ∀ f, constantCoeff (Φ f) = f := by
    intro f
    have e1 : subst cc (τ2 f) = subst cc (τ2 f - C (constantCoeff (τ2 f))) + C (constantCoeff (τ2 f)) := by
      rw [subst_sub ha, subst_C]; ring
    rw [hΦ, e1, map_add, constantCoeff_subst_eq_zero ha (fun s => (hcc s).2)
      (by rw [map_sub, constantCoeff_C, sub_self]), constantCoeff_C, zero_add, h02]
  have hC : ∀ x : K, substAlgHom ha (C x) = C x := fun x => by rw [coe_substAlgHom, subst_C]
  have he : ∀ i, τ1 (c2.e i) = Φ (c2.e i) := by
    intro i
    rw [hΦ, ← coe_substAlgHom ha, hT2.1 i]
    simp only [map_mul, map_add, map_one, substAlgHom_X, one_mul, cc, Sum.elim_inl, unitPart, laurentMonomial_single]
    simp only [coe_substAlgHom, subst_C]
    have hu : C (c2.e i : K) * C ((c2.e i : K)⁻¹) =
        (1 : MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) := by
      rw [← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one]
    linear_combination (-(τ1 (c2.e i))) * hu
  have hy : ∀ i, τ1 (c2.y i) = Φ (c2.y i) := by
    intro i
    rw [hΦ, ← coe_substAlgHom ha, hT2.2.1 i]
    simp only [map_mul, map_add, map_one, hC, substAlgHom_X, one_mul, cc, Sum.elim_inl, Sum.elim_inr]
    ring
  have hW : ∀ i, τ1 (c2.W i) = Φ (c2.W i) := by
    intro i
    rw [hΦ, ← coe_substAlgHom ha, hT2.2.2 i]
    simp only [map_mul, map_add, map_one, hC, substAlgHom_X, one_mul, cc, Sum.elim_inr]
    ring
  have huniq : τ1 = Φ := (hTP K π R hR c2).2 τ1 Φ h01 hΦ0 he hy hW
  exact ⟨cc, hcc, fun f => (congrArg (fun φ : K →ₐ[k] _ => φ f) huniq).trans (hΦ f)⟩

theorem v_le_of_gaussNormTaylorCoeffLe (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k)
    (hGs : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (hπ : π R ⊆ R) (A B : Set K) (hA : A ⊆ R)
    (hM : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsTaylorCoeffIdealAt π R A B) (w : Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.HasCenter R) (t : ℝ) (ht : 0 ≤ t)
    (hS : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.GaussNormTaylorCoeffLe π w R A t) : ∀ g ∈ B, w.v g ≤ t := by
  obtain ⟨c1, τ1, h01, hT1, hB⟩ := hM
  obtain ⟨c2, τ2, h02, hT2, hS2⟩ := hS
  obtain ⟨cc, hcc, hf⟩ := exists_subst_eq_of_isLogTranslation hTP hMonoidMonomialsAreMonomial hTaylorPreservesMonomialDivisor π R hR hπ c1 c2 τ1 τ2 h01 hT1 h02 hT2
  have hk2 := hasCoeffsIn_of_isLogTranslation_of_mem hTP π R hR c2 τ2 h02 hT2
  have hDD : Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑τ1) A ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑τ2) A := hSA.coeffSpan_subst_subset hcc hf
  have key := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) (hGs.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) (fun f hf => hk2 f hf) hA ht).mp (fun f hf => hS2 f hf)
  have hB' : B = Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ A, ∃ d, g = coeff d (τ1 f)} := hB
  intro g hg
  rw [hB'] at hg
  exact key g (hDD hg)

end UnitParts
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
