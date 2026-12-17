import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.UltralimitOrthonormality
open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

lemma map_smul_eq {R S : Type*} [CommRing R] [CommRing S] {σ : Type*} (f : R →+* S) (c : R)
    (P : MvPolynomial σ R) : map f (c • P) = f c • map f P := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one (G : MvPolynomial (Fin m) E) (h : ∀ α, ‖coeff α G‖ ≤ 1) :
    ∃ Gt : MvPolynomial (Fin m) (normValuationSubring E), map (normValuationSubring E).subtype Gt = G := by
  refine ⟨∑ α ∈ G.support, monomial α ⟨coeff α G, mem_normValuationSubring_iff.2 (h α)⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial]; rfl

lemma exists_integral_lift_of_reduction {G : MvPolynomial (Fin m) E} {Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb) :
    ∃ Gt : MvPolynomial (Fin m) (normValuationSubring E), map (normValuationSubring E).subtype Gt = G ∧
      map (IsLocalRing.residue (normValuationSubring E)) Gt = Gb := by
  choose a ha hb using h
  have hint : ∀ α, ‖coeff α G‖ ≤ 1 := fun α => by
    have := (ha α).symm ▸ mem_normValuationSubring_iff.1 (a α).2
    simpa [MvPolynomial.coeff_coe] using this
  obtain ⟨Gt, hGt⟩ := exists_map_subtype_eq_of_norm_coeff_le_one G hint
  refine ⟨Gt, hGt, ?_⟩
  ext α
  rw [coeff_map, ← hb α]
  congr 1
  apply Subtype.ext
  have := congrArg (coeff α) hGt
  rw [coeff_map] at this
  rw [ha α, MvPolynomial.coeff_coe, ← this]; rfl

lemma reduction_of_map_subtype_eq {G : MvPolynomial (Fin m) E} {Gt : MvPolynomial (Fin m) (normValuationSubring E)}
    (h : map (normValuationSubring E).subtype Gt = G) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) (map (IsLocalRing.residue (normValuationSubring E)) Gt) := fun α =>
  ⟨Gt.coeff α, by rw [MvPolynomial.coeff_coe, ← h, coeff_map]; rfl, by rw [coeff_map]⟩

theorem spanMap_initialReductions_eq_span {K : Type u} [Field K] (φ : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* K) (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s) :
    spanMap φ (initialReductions M I) = Submodule.span K
      (Set.range fun s => map φ (map (IsLocalRing.residue (normValuationSubring E)) (Gt s))) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Gb, ⟨G0, hG0, hRed⟩, rfl⟩
    obtain ⟨G0t, hG0t, rfl⟩ := exists_integral_lift_of_reduction hRed
    have hexp := hGsp G0 hG0
    have hG0t' : G0t = ∑ s, G0t.coeff (β s) • Gt s := by
      apply MvPolynomial.map_injective _ (normValuationSubring E).subtype_injective
      rw [hG0t, map_sum]
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_eq, hGt, ← hG0t, coeff_map]
    rw [hG0t', map_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul_eq, map_smul_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨G s, hGV s, reduction_of_map_subtype_eq (hGt s)⟩, rfl⟩

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m : ℕ}

lemma mvPolynomial_ext_of_map_evalRingHom_eq {P Q : MvPolynomial (Fin m) Rg} (h : ∀ n, map (evalRingHom Rg n) P = map (evalRingHom Rg n) Q) :
    P = Q := by
  refine MvPolynomial.ext _ _ fun α => ?_
  refine ext_of_evalRingHom_eq (Rg := Rg) fun n => ?_
  have := congrArg (coeff α) (h n)
  simpa [coeff_map] using this

lemma map_evalRingHom_map_valuationRingToSubring (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (n : ℕ) (P : MvPolynomial (Fin m) (normValuationSubring E)) :
    map (evalRingHom Rg n) (map (valuationRingToSubring hc T hT) P) = map (T n) (map (normValuationSubring E).subtype P) := by
  rw [map_map, map_map]; rfl

lemma map_valuationRingToSubring_eq_map_residueFieldLift (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (P : MvPolynomial (Fin m) (normValuationSubring E)) :
    map π (map (valuationRingToSubring hc T hT) P) = map (residueFieldLift hc T hT) (map (IsLocalRing.residue (normValuationSubring E)) P) := by
  rw [map_map, map_map, residueFieldLift_comp_residue]

theorem linearSubst_residue_mem_span_of_triangular (hc : IsGrowthUltralimit H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (I : Set (MvPolynomial (Fin m) E))
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α)) (M : Matrix (Fin m) (Fin m) E)
    (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0) {d : ℕ}
    (G : Fin d → MvPolynomial (Fin m) E) (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E))
    (β : Fin d → Fin m →₀ ℕ) (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGp : ∀ s s', coeff (β s') (G s) = if s = s' then 1 else 0)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s)
    (τR : Matrix (Fin m) (Fin m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = M.map (T₁ n) * (M.map (T₂ n))⁻¹) (s : Fin d) :
    linearSubst (τR.map π) (map (residueFieldLift hc T₁ hT₁) (map (IsLocalRing.residue (normValuationSubring E)) (Gt s))) ∈
      Submodule.span K (Set.range fun s' =>
        map (residueFieldLift hc T₂ hT₂) (map (IsLocalRing.residue (normValuationSubring E)) (Gt s'))) := by
  set L₁ := map (valuationRingToSubring hc T₁ hT₁) (Gt s)
  have key : linearSubst τR L₁ = ∑ s', coeff (β s') (linearSubst τR L₁) • map (valuationRingToSubring hc T₂ hT₂) (Gt s') := by
    refine mvPolynomial_ext_of_map_evalRingHom_eq fun n => ?_
    have e1 : map (evalRingHom Rg n) (linearSubst τR L₁) =
        linearSubst (M.map (T₁ n) * (M.map (T₂ n))⁻¹) (map (T₁ n) (G s)) := by
      rw [map_linearSubst, hτ, map_evalRingHom_map_valuationRingToSubring, hGt]
    rw [map_sum]
    simp only [map_smul_eq, map_evalRingHom_map_valuationRingToSubring, hGt]
    simp only [← coeff_map, e1]
    exact linearSubst_map_eq_sum_pivot_coeff_smul (T₁ n) (T₂ n) I (hI n) M hM hMd G β hGV hGp hGsp s
  have := congrArg (map π) key
  rw [map_linearSubst, map_sum] at this
  simp only [map_smul_eq, map_valuationRingToSubring_eq_map_residueFieldLift, L₁] at this
  rw [this]
  refine Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)

theorem spanMap_map_linearSubst_eq_of_span {K : Type u} [Field K] {κ : Type u} [Field κ] (φ₁ φ₂ : κ →+* K)
    (J : Set (MvPolynomial (Fin m) κ)) {d : ℕ} (F₁ F₂ : Fin d → MvPolynomial (Fin m) K)
    (τ τ' : Matrix (Fin m) (Fin m) K) (hττ' : τ' * τ = 1)
    (hJ₁ : spanMap φ₁ J = Submodule.span K (Set.range F₁))
    (hJ₂ : spanMap φ₂ J = Submodule.span K (Set.range F₂))
    (h12 : ∀ s, linearSubst τ (F₁ s) ∈ Submodule.span K (Set.range F₂))
    (h21 : ∀ s, linearSubst τ' (F₂ s) ∈ Submodule.span K (Set.range F₁)) :
    (spanMap φ₁ J).map (linearSubst τ).toLinearMap = spanMap φ₂ J := by
  rw [hJ₁, hJ₂]
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    exact h12 s
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨linearSubst τ' (F₂ s), h21 s, ?_⟩
    simp only [AlgHom.toLinearMap_apply]
    rw [linearSubst_linearSubst, hττ', linearSubst_one]

end
end Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
