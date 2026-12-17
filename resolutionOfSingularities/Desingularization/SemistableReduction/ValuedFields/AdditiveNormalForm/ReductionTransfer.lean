import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.RamificationNormBound
open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

lemma map_smul_ring {R S : Type*} [CommRing R] [CommRing S] {σ : Type*} (f : R →+* S) (c : R)
    (P : MvPolynomial σ R) : map f (c • P) = f c • map f P := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma lift_integers (G : MvPolynomial (Fin m) E) (h : ∀ α, ‖coeff α G‖ ≤ 1) :
    ∃ Gt : MvPolynomial (Fin m) (extensionIntegers E), map (extensionIntegers E).subtype Gt = G := by
  refine ⟨∑ α ∈ G.support, MvPolynomial.monomial α ⟨coeff α G, mem_integers.2 (h α)⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial]; rfl

lemma reduction_iff {G : MvPolynomial (Fin m) E} {Gb : MvPolynomial (Fin m) (residue E)}
    (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin m) E) Gb) :
    ∃ Gt : MvPolynomial (Fin m) (extensionIntegers E), map (extensionIntegers E).subtype Gt = G ∧
      map (IsLocalRing.residue (extensionIntegers E)) Gt = Gb := by
  choose a ha hb using h
  have hint : ∀ α, ‖coeff α G‖ ≤ 1 := fun α => by
    have := (ha α).symm ▸ mem_integers.1 (a α).2
    simpa [MvPolynomial.coeff_coe] using this
  obtain ⟨Gt, hGt⟩ := lift_integers G hint
  refine ⟨Gt, hGt, ?_⟩
  ext α
  rw [coeff_map, ← hb α]
  congr 1
  apply Subtype.ext
  have := congrArg (coeff α) hGt
  rw [coeff_map] at this
  rw [ha α, MvPolynomial.coeff_coe, ← this]; rfl

lemma reduction_of {G : MvPolynomial (Fin m) E} {Gt : MvPolynomial (Fin m) (extensionIntegers E)}
    (h : map (extensionIntegers E).subtype Gt = G) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin m) E) (map (IsLocalRing.residue (extensionIntegers E)) Gt) := fun α =>
  ⟨Gt.coeff α, by rw [MvPolynomial.coeff_coe, ← h, coeff_map]; rfl, by rw [coeff_map]⟩

theorem extension_reduction_eq {K : Type u} [Field K] (φ : residue E →+* K) (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (extensionIntegers E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (extensionIntegers E).subtype (Gt s) = G s)
    (hGV : ∀ s, substitution M (G s) ∈ Submodule.span E I)
    (hGsp : ∀ Q, substitution M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s) :
    extension φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) = Submodule.span K
      (Set.range fun s => map φ (map (IsLocalRing.residue (extensionIntegers E)) (Gt s))) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Gb, ⟨G0, hG0, hRed⟩, rfl⟩
    obtain ⟨G0t, hG0t, rfl⟩ := reduction_iff hRed
    have hexp := hGsp G0 hG0
    have hG0t' : G0t = ∑ s, G0t.coeff (β s) • Gt s := by
      apply MvPolynomial.map_injective _ (extensionIntegers E).subtype_injective
      rw [hG0t, map_sum]
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_ring, hGt, ← hG0t, coeff_map]
    rw [hG0t', map_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul_ring, map_smul_ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨G s, hGV s, reduction_of (hGt s)⟩, rfl⟩

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m : ℕ}

lemma polynomial_ext {P Q : MvPolynomial (Fin m) Rg} (h : ∀ n, map (evaluation Rg n) P = map (evaluation Rg n) Q) :
    P = Q := by
  refine MvPolynomial.ext _ _ fun α => ?_
  refine ext_ring (Rg := Rg) fun n => ?_
  have := congrArg (coeff α) (h n)
  simpa [coeff_map] using this

lemma map_eval_ringHom (hc : CauchyData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (n : ℕ) (P : MvPolynomial (Fin m) (extensionIntegers E)) :
    map (evaluation Rg n) (map (backwardMap hc T hT) P) = map (T n) (map (extensionIntegers E).subtype P) := by
  rw [map_map, map_map]; rfl

lemma map_uniformizer (hc : CauchyData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (P : MvPolynomial (Fin m) (extensionIntegers E)) :
    map π (map (backwardMap hc T hT) P) = map (forwardMap hc T hT) (map (IsLocalRing.residue (extensionIntegers E)) P) := by
  rw [map_map, map_map, reductionMap_comp]

theorem transfer_reduction (hc : CauchyData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (I : Set (MvPolynomial (Fin m) E))
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α)) (M : Matrix (Fin m) (Fin m) E)
    (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0) {d : ℕ}
    (G : Fin d → MvPolynomial (Fin m) E) (Gt : Fin d → MvPolynomial (Fin m) (extensionIntegers E))
    (β : Fin d → Fin m →₀ ℕ) (hGt : ∀ s, map (extensionIntegers E).subtype (Gt s) = G s)
    (hGV : ∀ s, substitution M (G s) ∈ Submodule.span E I)
    (hGp : ∀ s s', coeff (β s') (G s) = if s = s' then 1 else 0)
    (hGsp : ∀ Q, substitution M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s)
    (τR : Matrix (Fin m) (Fin m) Rg)
    (hτ : ∀ n, τR.map (evaluation Rg n) = M.map (T₁ n) * (M.map (T₂ n))⁻¹) (s : Fin d) :
    substitution (τR.map π) (map (forwardMap hc T₁ hT₁) (map (IsLocalRing.residue (extensionIntegers E)) (Gt s))) ∈
      Submodule.span K (Set.range fun s' =>
        map (forwardMap hc T₂ hT₂) (map (IsLocalRing.residue (extensionIntegers E)) (Gt s'))) := by
  set L₁ := map (backwardMap hc T₁ hT₁) (Gt s)
  have key : substitution τR L₁ = ∑ s', coeff (β s') (substitution τR L₁) • map (backwardMap hc T₂ hT₂) (Gt s') := by
    refine polynomial_ext fun n => ?_
    have e1 : map (evaluation Rg n) (substitution τR L₁) =
        substitution (M.map (T₁ n) * (M.map (T₂ n))⁻¹) (map (T₁ n) (G s)) := by
      rw [map_substitution, hτ, map_eval_ringHom, hGt]
    rw [map_sum]
    simp only [map_smul_ring, map_eval_ringHom, hGt]
    simp only [← coeff_map, e1]
    exact norm_bound_estimate (T₁ n) (T₂ n) I (hI n) M hM hMd G β hGV hGp hGsp s
  have := congrArg (map π) key
  rw [map_substitution, map_sum] at this
  simp only [map_smul_ring, map_uniformizer, L₁] at this
  rw [this]
  refine Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)

theorem extension_transfer_eq {K : Type u} [Field K] {κ : Type u} [Field κ] (φ₁ φ₂ : κ →+* K)
    (J : Set (MvPolynomial (Fin m) κ)) {d : ℕ} (F₁ F₂ : Fin d → MvPolynomial (Fin m) K)
    (τ τ' : Matrix (Fin m) (Fin m) K) (hττ' : τ' * τ = 1)
    (hJ₁ : extension φ₁ J = Submodule.span K (Set.range F₁))
    (hJ₂ : extension φ₂ J = Submodule.span K (Set.range F₂))
    (h12 : ∀ s, substitution τ (F₁ s) ∈ Submodule.span K (Set.range F₂))
    (h21 : ∀ s, substitution τ' (F₂ s) ∈ Submodule.span K (Set.range F₁)) :
    (extension φ₁ J).map (substitution τ).toLinearMap = extension φ₂ J := by
  rw [hJ₁, hJ₂]
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    exact h12 s
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨substitution τ' (F₂ s), h21 s, ?_⟩
    simp only [AlgHom.toLinearMap_apply]
    rw [substitution_comp, hττ', substitution_one]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
