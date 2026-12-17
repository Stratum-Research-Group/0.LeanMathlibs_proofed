import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitPartOfMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitParts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem freeParameters_mem {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ nonunitsIn R := by
    rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact h.1

theorem residueLifts_mem {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (i : Fin c.d) : c.W i ∈ R := by
  have h := c.res.1 (MvPolynomial.X i) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X i)
  rw [MvPolynomial.aeval_X] at h
  exact h.1

theorem hasCoeffsIn_unitPart_of_isPoint (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c1 1 τ) (a : Fin c2.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c2.e a) := by
  have hk := hasCoeffsIn_of_isLogTranslation hTP π R hR c1 τ h0 hT
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c1.bdry
  have hgR : algebraMap k K ϖ ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  have hg0 : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hτc : ∀ x : k, τ (algebraMap k K x) = C (algebraMap k K x) := fun x => by
    rw [τ.commutes]
    first
      | exact MvPowerSeries.algebraMap_apply ..
      | rfl
      | exact MvPowerSeries.algebraMap_apply' ..
  have hgC : HasCoeffsIn (span R {algebraMap k K ϖ}) (τ (algebraMap k K ϖ)) := by
    rw [hτc]
    have := hasCoeffsIn_C_mul R (algebraMap k K ϖ) (σ := Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) (F := 1) (fun d => hasCoeffsIn_one R d)
    rwa [mul_one] at this
  obtain ⟨c, hc0, -, hq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) c2.t ((1 : k), a)
  have hc10 : c * 1 ≠ 0 := by simpa using hc0
  have hm := (hTermMemMonomialsNonUnitIff K π R hR hπ c2 (c * 1, a) hq hc10).1
  have hgrad : algebraMap k K ϖ ∈ radical R {monomialTerm c2.e (c * 1, a)} := by
    have h1 : algebraMap k K ϖ ∈ radical R (π R) := by
      rw [hrad]; exact ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := h1
    have h2 : algebraMap k K ϖ ^ n ∈ radical R {monomialTerm c2.e (c * 1, a)} := by
      apply MonomialRadicals.span_radical_singleton_subset
      exact (Submodule.span_mono hm.2.2) hn
    obtain ⟨-, N, hN⟩ := h2
    exact ⟨hgR, n * N, by rw [pow_mul]; exact hN⟩
  have hMUm := hTaylorCoeffSpanOfMemRadical K R hR τ (algebraMap k K ϖ) (monomialTerm c2.e (c * 1, a)) h0 hk hgR hg0 hgC hm.1 hm.2.1 hgrad
  have hdiv := hasCoeffsIn_C_inv_mul R hm.2.1 hMUm
  have hc' : algebraMap k K (c * 1) ≠ 0 := (map_ne_zero _).2 hc10
  have hm_eq : monomialTerm c2.e (c * 1, a) = algebraMap k K (c * 1) * laurentMonomial c2.e a := rfl
  have hu : C (algebraMap k K (c * 1))⁻¹ * C (algebraMap k K (c * 1)) =
      (1 : MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) := by
    rw [← map_mul, inv_mul_cancel₀ hc', map_one]
  have e : unitPart τ c2.e a = C (monomialTerm c2.e (c * 1, a))⁻¹ * τ (monomialTerm c2.e (c * 1, a)) := by
    unfold unitPart
    rw [hm_eq, map_mul τ (algebraMap k K (c * 1)) (laurentMonomial c2.e a), hτc, mul_inv (algebraMap k K (c * 1)) (laurentMonomial c2.e a),
      map_mul C ((algebraMap k K (c * 1))⁻¹) ((laurentMonomial c2.e a)⁻¹)]
    linear_combination (-(C ((laurentMonomial c2.e a)⁻¹) * τ (laurentMonomial c2.e a))) * hu
  rw [e]; exact hdiv

theorem exists_subst_eq_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : LogCoordinates R (π R))
    (τ1 : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K)
    (τ2 : K →ₐ[k] MvPowerSeries (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) K)
    (h01 : ∀ f, constantCoeff (τ1 f) = f) (hT1 : IsLogTranslation c1 1 τ1)
    (h02 : ∀ f, constantCoeff (τ2 f) = f) (hT2 : IsLogTranslation c2 1 τ2) :
    ∃ cc : (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) → MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K,
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc ∧ ∀ f, τ1 f = subst cc (τ2 f) := by
  have hk := hasCoeffsIn_of_isLogTranslation hTP π R hR c1 τ1 h01 hT1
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
  have hcc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc := by
    rintro (i | i | i)
    · refine ⟨fun d => ?_, ?_⟩
      · show coeff d (unitPart τ1 c2.e (Pi.single i 1) - 1) ∈ (R : Set K)
        rw [map_sub]
        exact R.sub_mem (hasCoeffsIn_unitPart_of_isPoint hTP hTermMemMonomialsNonUnitIff hTaylorCoeffSpanOfMemRadical π R hR hπ c1 c2 τ1 h01 hT1 _ d) (hasCoeffsIn_one R d)
      · show constantCoeff (unitPart τ1 c2.e (Pi.single i 1) - 1) = 0
        rw [map_sub, constantCoeff_unitPart τ1 h01, map_one, sub_self]
    · exact hsubC _ (freeParameters_mem c2 i)
    · exact hsubC _ (residueLifts_mem c2 i)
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

theorem toFun_le_of_taylorBoundedBy (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk)
    (hGs : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R) (hπ : π R ⊆ R) (A B : Set K) (hA : A ⊆ R)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.IsLogDerivativeClosureOfSets π R A B) (w : SeminormPoint vk K) (hw : w.HasCenter R) (t : ℝ) (ht : 0 ≤ t)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.TaylorBoundedBy π w R A t) : ∀ g ∈ B, w.v g ≤ t := by
  obtain ⟨c1, τ1, h01, hT1, hB⟩ := hM
  obtain ⟨c2, τ2, h02, hT2, hS2⟩ := hS
  obtain ⟨cc, hcc, hf⟩ := exists_subst_eq_of_isLogTranslation hTP hTermMemMonomialsNonUnitIff hTaylorCoeffSpanOfMemRadical π R hR hπ c1 c2 τ1 τ2 h01 hT1 h02 hT2
  have hk2 := hasCoeffsIn_of_isLogTranslation hTP π R hR c2 τ2 h02 hT2
  have hCoeffSpanSubset : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑τ1) A ⊆ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑τ2) A := hSA.coeffSpan_subst_subset hcc hf
  have key := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) (hGs.isBoundedMulSeminorm_toFun_of_hasCenter hw) (fun f hf => hk2 f hf) hA ht).mp (fun f hf => hS2 f hf)
  have hB' : B = span R {g | ∃ f ∈ A, ∃ d, g = coeff d (τ1 f)} := hB
  intro g hg
  rw [hB'] at hg
  exact key g (hCoeffSpanSubset hg)

end UnitParts
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
