import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BaseFieldImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitBallSolutions
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem henselianFunction_comp_isometry {A : Type u} [CommRing A] {I : Ideal A} {f : (A →+* F) → F} {a₀ : A}
    (hf : IsHenselianFunctionWithResidue I f a₀) (π : A →+* F) (hπ : IsAdmissiblePoint I π) (j : F →+* F) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    f (j.comp π) = j (f π) := by
  obtain ⟨p, z, -, hfz⟩ := hf
  obtain ⟨y, hy, -⟩ := IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  have hπ' : IsAdmissiblePoint I (j.comp π) :=
    ⟨fun a => by simpa [hj] using hπ.1 a, fun a ha => by simpa [hj] using hπ.2 a ha⟩
  have hy' : p.IsHenselSolution (j.comp π) (fun i => j (y i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := eval₂_comp_left j π y (p.G i)
      rw [hy.1 i, map_zero] at this
      exact this.symm
    · have := hy.2 i
      rw [RingHom.comp_apply, ← map_sub, hj]; exact this
  rw [hfz _ hπ' _ hy', hfz π hπ y hy]
  exact (eval₂_comp_left j π y z).symm
end

section
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F] {N : ℕ}

theorem norm_eval₂_le_of_isGaussTuple {L : IntermediateField k F} {Q : L →ₐ[k] F} {b z : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) Q b ρ) (hz : ∀ i, ‖z i‖ ≤ ρ i) (p : MvPolynomial (Fin N) L) :
    ‖eval₂ (Q : L →+* F) z p‖ ≤ ‖eval₂ (Q : L →+* F) b p‖ := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support Q z p]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d _ => ?_
  refine le_trans ?_ ((norm_le_norm_eval₂_of_isGaussTuple hG).2 p d)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, norm_pow, (norm_le_norm_eval₂_of_isGaussTuple hG).1 i]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

theorem isGaussTuple_add {L : IntermediateField k F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (t : Fin N → L) (ht : ∀ i, ‖(t i : F)‖ ≤ ρ i) :
    IsGaussTuple (normValuation F) L.val (fun i => b i + t i) ρ := by
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  have hq : ∀ (p : MvPolynomial (Fin N) L) (z : Fin N → F),
      eval₂ (L.val : L →+* F) z (bind₁ (fun i => X i + C (t i)) p) =
        eval₂ (L.val : L →+* F) (fun i => z i + t i) p := by
    intro p z
    have := eval₂Hom_bind₁ (L.val : L →+* F) z (fun i => X i + C (t i)) p
    simp only [coe_eval₂Hom] at this
    rw [this]
    congr 1
    funext i
    simp
  have key : ∀ p : MvPolynomial (Fin N) L,
      ‖eval₂ (L.val : L →+* F) b p‖ ≤ ‖eval₂ (L.val : L →+* F) (fun i => b i + t i) p‖ := by
    intro p
    have h1 : eval₂ (L.val : L →+* F) b p =
        eval₂ (L.val : L →+* F) (fun i => b i - t i) (bind₁ (fun i => X i + C (t i)) p) := by
      rw [hq]; simp
    rw [h1, ← hq]
    refine norm_eval₂_le_of_isGaussTuple hG (fun i => ?_) _
    refine (norm_sub_le_max _ _).trans (max_le ?_ (ht i))
    rw [hb i]
  have hn : ∀ i, ‖b i + t i‖ = ρ i := by
    intro i
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb i).le (ht i))) ?_
    have := key (X i)
    simp only [eval₂_X] at this
    rw [← hb i]; exact this
  refine isGaussTuple_of_norm_le hn fun p d => ?_
  have e : ‖∏ i, (b i + t i) ^ d i‖ = ‖∏ i, b i ^ d i‖ := by
    simp only [norm_prod, norm_pow, hn, hb]
  rw [e]
  exact ((norm_le_norm_eval₂_of_isGaussTuple hG).2 p d).trans (key p)

theorem isGaussTuple_of_near {L : IntermediateField k F} {ψ₁ ψ₂ : L →ₐ[k] F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) ψ₁ b ρ) {θ : ℝ} (hθ : θ < 1) (hn : ∀ x, ‖ψ₂ x - ψ₁ x‖ ≤ θ * ‖ψ₁ x‖) :
    IsGaussTuple (normValuation F) ψ₂ b ρ := by
  classical
  set θ' := max θ 0 with hθ'
  have hθ'1 : θ' < 1 := max_lt hθ one_pos
  have hn' : ∀ x, ‖ψ₂ x - ψ₁ x‖ ≤ θ' * ‖ψ₁ x‖ := fun x =>
    (hn x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have heq : ∀ x, ‖ψ₂ x‖ = ‖ψ₁ x‖ := by
    intro x
    by_cases hx : ψ₁ x = 0
    · have := hn' x
      rw [hx, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at this
      rw [this, hx]
    · refine norm_eq_of_norm_sub_lt ((hn' x).trans_lt ?_)
      have : 0 < ‖ψ₁ x‖ := norm_pos_iff.2 hx
      nlinarith
  have hE : ∀ p : MvPolynomial (Fin N) L, ‖eval₂ (ψ₂ : L →+* F) b p - eval₂ (ψ₁ : L →+* F) b p‖ ≤
      θ' * ‖eval₂ (ψ₁ : L →+* F) b p‖ := by
    intro p
    have hsum : eval₂ (ψ₂ : L →+* F) b p - eval₂ (ψ₁ : L →+* F) b p =
        ∑ d ∈ p.support, (ψ₂ (p.coeff d) - ψ₁ (p.coeff d)) * ∏ i, b i ^ d i := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support ψ₂ b p, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support ψ₁ b p, ← Finset.sum_sub_distrib]
      simp only [sub_mul]
    rw [hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (le_max_right _ _) (norm_nonneg _)) fun d _ => ?_
    rw [norm_mul]
    calc ‖ψ₂ (p.coeff d) - ψ₁ (p.coeff d)‖ * ‖∏ i, b i ^ d i‖
        ≤ θ' * ‖ψ₁ (p.coeff d)‖ * ‖∏ i, b i ^ d i‖ :=
          mul_le_mul_of_nonneg_right (hn' _) (norm_nonneg _)
      _ = θ' * (‖ψ₁ (p.coeff d)‖ * ‖∏ i, b i ^ d i‖) := by ring
      _ ≤ θ' * ‖eval₂ (ψ₁ : L →+* F) b p‖ :=
          mul_le_mul_of_nonneg_left ((norm_le_norm_eval₂_of_isGaussTuple hG).2 p d) (le_max_right _ _)
  have hv : ∀ p : MvPolynomial (Fin N) L, ‖eval₂ (ψ₂ : L →+* F) b p‖ = ‖eval₂ (ψ₁ : L →+* F) b p‖ := by
    intro p
    by_cases h0 : eval₂ (ψ₁ : L →+* F) b p = 0
    · have := hE p
      rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at this
      rw [this, h0]
    · refine norm_eq_of_norm_sub_lt ((hE p).trans_lt ?_)
      have : 0 < ‖eval₂ (ψ₁ : L →+* F) b p‖ := norm_pos_iff.2 h0
      nlinarith
  refine isGaussTuple_of_norm_le (norm_le_norm_eval₂_of_isGaussTuple hG).1 fun p d => ?_
  rw [heq, hv]
  exact (norm_le_norm_eval₂_of_isGaussTuple hG).2 p d

end

section
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem exists_eq_div_chartSubring {K : IntermediateField k F} (C : ValuationChart (normValuation F) K) (f : K) :
    ∃ g h : chartSubring C, f = (g : K) / (h : K) := by
  obtain ⟨B, hB, hR⟩ := C.aff
  obtain ⟨g, hg, h, hh, hfgh⟩ := (hB.2.2 f).1 f.2
  have hBR : ∀ z ∈ B, z ∈ C.R := fun z hz => by
    rw [← SetLike.mem_coe, hR]; exact ⟨z, hz, 1, B.one_mem, by simp, by simp⟩
  have hBK : ∀ z ∈ B, z ∈ K := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  refine ⟨⟨⟨g, hBK g hg⟩, hBR g hg⟩, ⟨⟨h, hBK h hh⟩, hBR h hh⟩, ?_⟩
  apply Subtype.ext
  simp [hfgh]

theorem exists_extension_near_of_chartSubring {K : IntermediateField k F} (C : ValuationChart (normValuation F) K) (φ : chartSubring C →+* F) (P : K →ₐ[k] F)
    (hk : ∀ (b : chartSubring C) (c : k), (b : K) = algebraMap k K c → φ b = algebraMap k F c)
    {θ : ℝ} (hθ : θ < 1) (hn : ∀ b : chartSubring C, ‖φ b - P b‖ ≤ θ * ‖P b‖) :
    ∃ ϑ : K →ₐ[k] F, (∀ b : chartSubring C, ϑ b = φ b) ∧ ∀ f, ‖ϑ f - P f‖ ≤ max θ 0 * ‖P f‖ := by
  classical
  set θ' := max θ 0 with hθ'
  have hθ'1 : θ' < 1 := max_lt hθ one_pos
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  have hn' : ∀ b : chartSubring C, ‖φ b - P b‖ ≤ θ' * ‖P b‖ := fun b =>
    (hn b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let _ : Algebra (chartSubring C) K := (chartSubring C).subtype.toAlgebra
  have hinjA : Function.Injective (algebraMap (chartSubring C) K) := Subtype.val_injective
  have : FaithfulSMul (chartSubring C) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjA
  have : IsFractionRing (chartSubring C) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨g, h, e⟩ := exists_eq_div_chartSubring C z
    exact ⟨g, h, e⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 := hn' b
    rw [hb, zero_sub, norm_neg] at h1
    have h2 : ‖P b‖ = 0 := by
      by_contra hne
      have : 0 < ‖P b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    have : (b : K) = 0 := (map_eq_zero_iff P P.toRingHom.injective).1 (norm_eq_zero.1 h2)
    exact Subtype.ext this
  let ϑ0 : K →+* F := IsFractionRing.lift hinj
  have hϑ0 : ∀ b : chartSubring C, ϑ0 (b : K) = φ b := fun b => IsFractionRing.lift_algebraMap hinj b
  have hkK : ∀ c : k, normValuation F (algebraMap k F c) ≤ 1 → algebraMap k K c ∈ chartSubring C := fun c hc => by
    show ((algebraMap k K c : K) : F) ∈ C.R
    exact C.R.algebraMap_mem (⟨c, hc⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation F))
  have hsm : ∀ c : k, normValuation F (algebraMap k F c) ≤ 1 → ϑ0 (algebraMap k K c) = algebraMap k F c := fun c hc => by
    have := hϑ0 ⟨_, hkK c hc⟩
    rw [this]; exact hk _ c rfl
  refine ⟨{ ϑ0 with commutes' := fun c => ?_ }, fun b => hϑ0 b, fun f => ?_⟩
  · change ϑ0 (algebraMap k K c) = algebraMap k F c
    by_cases hc : normValuation F (algebraMap k F c) ≤ 1
    · exact hsm c hc
    · have hc' : normValuation F (algebraMap k F c⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
      have h := hsm c⁻¹ hc'
      rw [map_inv₀, map_inv₀, map_inv₀] at h
      exact inv_injective h
  · change ‖ϑ0 f - P f‖ ≤ θ' * ‖P f‖
    obtain ⟨g, h, rfl⟩ := exists_eq_div_chartSubring C f
    by_cases hh : (h : K) = 0
    · simp [hh]
    by_cases hg : (g : K) = 0
    · simp [hg]
    have hPh : P h ≠ 0 := (map_ne_zero_iff P P.toRingHom.injective).2 hh
    have hPg : P g ≠ 0 := (map_ne_zero_iff P P.toRingHom.injective).2 hg
    rw [map_div₀, map_div₀, hϑ0, hϑ0]
    set α := φ g; set β := φ h; set x := P g; set y := P h
    have hα := hn' g; have hβ := hn' h
    have hβn : ‖β‖ = ‖y‖ := norm_eq_of_norm_sub_lt (hβ.trans_lt (by
      have : 0 < ‖y‖ := norm_pos_iff.2 hPh
      nlinarith))
    have hβ0 : β ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hβn; exact hPh (norm_eq_zero.1 hβn.symm)
    have e : α / β - x / y = ((α - x) * y - x * (β - y)) / (β * y) := by
      field_simp; ring
    rw [e, norm_div, norm_mul, hβn, norm_div]
    have hnum : ‖(α - x) * y - x * (β - y)‖ ≤ θ' * ‖x‖ * ‖y‖ := by
      refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hα (norm_nonneg _)
      · rw [norm_mul]
        calc ‖x‖ * ‖β - y‖ ≤ ‖x‖ * (θ' * ‖y‖) := mul_le_mul_of_nonneg_left hβ (norm_nonneg _)
          _ = θ' * ‖x‖ * ‖y‖ := by ring
    have hy : 0 < ‖y‖ := norm_pos_iff.2 hPh
    rw [div_le_iff₀ (by positivity)]
    calc ‖(α - x) * y - x * (β - y)‖ ≤ θ' * ‖x‖ * ‖y‖ := hnum
      _ = θ' * (‖x‖ / ‖y‖) * (‖y‖ * ‖y‖) := by field_simp
end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
