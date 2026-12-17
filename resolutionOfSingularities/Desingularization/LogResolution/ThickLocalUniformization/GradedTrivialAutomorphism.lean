import Desingularization.LogResolution.ThickLocalUniformization.WordWeight
import Desingularization.LogResolution.HahnFieldEmbeddings.ShapeEvaluation
import Desingularization.HahnEmbedding.LeadingTermGraph
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

theorem norm_sum_lt {F ι : Type*} [NormedField F] [IsUltrametricDist F] (s : Finset ι)
    (f : ι → F) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

theorem norm_eval₂_sub_lt_of_sameGraded {m : ℕ} {P₀ W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ} (hg : Desingularization.AbsorbingWords.IsGaussPoint P₀ c)
    (hs : Desingularization.AbsorbingWords.SameGraded P₀ W₀) {a : MvPolynomial (Fin m) K} (ha : a ≠ 0) :
    ‖eval₂ (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a - eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ <
      ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ := by
  obtain ⟨d₀, hd₀⟩ := ne_zero_iff.1 ha
  have hpos : 0 < ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ := by
    have h2 : 0 < ‖P₀ (a.coeff d₀)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hd₀)
    exact h2.trans_le (hg.2 a d₀)
  have e : eval₂ (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a - eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a =
      ∑ d ∈ a.support, (W₀ (a.coeff d) - P₀ (a.coeff d)) * ∏ i, c i ^ d i := by
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e]
  refine norm_sum_lt _ _ hpos fun d hd => ?_
  rw [norm_mul]
  have h0 : a.coeff d ≠ 0 := mem_support_iff.1 hd
  have h1 := hs (a.coeff d) h0
  have h3 : ‖∏ i, c i ^ d i‖ ≤ 1 := Desingularization.AbsorbingWords.GaussPointIsometries.norm_prod_pow_le_one hg.1 d
  calc ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ * ‖∏ i, c i ^ d i‖ ≤ ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) h3
    _ < ‖P₀ (a.coeff d)‖ := h1
    _ ≤ _ := hg.2 a d

theorem exists_grTrivialAut_comp_eq [IsAlgClosed κ] {m : ℕ} {P₀ W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (w : Fin m → κ)
    (hg : Desingularization.AbsorbingWords.IsGaussPoint P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w i)) (hs : Desingularization.AbsorbingWords.SameGraded P₀ W₀) :
    ∃ γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, γ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ (∀ f, γ (P₀ f) = W₀ f) ∧
      ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (w i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (w i) := by
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  set c : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w i)
  let eP : MvPolynomial (Fin m) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ := eval₂Hom (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c
  let eW : MvPolynomial (Fin m) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ := eval₂Hom (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c
  have hcl : ∀ a, a ≠ 0 → ‖eW a - eP a‖ < ‖eP a‖ := fun a ha => norm_eval₂_sub_lt_of_sameGraded hg hs ha
  have hPi : Function.Injective eP := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hWi : Function.Injective eW := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  let P₁ : FractionRing (MvPolynomial (Fin m) K) →+* Desingularization.AbsorbingWords.RealHahnSeries κ := IsFractionRing.lift hPi
  let W₁ : FractionRing (MvPolynomial (Fin m) K) →+* Desingularization.AbsorbingWords.RealHahnSeries κ := IsFractionRing.lift hWi
  let e : FractionRing (MvPolynomial (Fin m) K) ≃+* P₁.fieldRange :=
    RingEquiv.ofBijective P₁.rangeRestrictField P₁.rangeRestrictField_bijective
  let σ : P₁.fieldRange →+* Desingularization.AbsorbingWords.RealHahnSeries κ := W₁.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = W₁ z := fun z => congrArg W₁ (e.symm_apply_apply z)
  have hPW : ∀ z, z ≠ 0 → ‖W₁ z - P₁ z‖ < ‖P₁ z‖ := fun z hz => by
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin m) K)) z
    have ha : a ≠ 0 := by rintro rfl; exact hz (IsLocalization.mk'_zero _)
    have hb : (b : MvPolynomial (Fin m) K) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    simp only [P₁, W₁, IsFractionRing.lift_mk']
    exact norm_div_sub_div_lt_of_norm_sub_lt (hcl a ha) (hcl b hb)
  obtain ⟨ρ, h1, h2⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ) _ σ fun x hx => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ]
    have hz : z ≠ 0 := by rintro rfl; exact hx (map_zero e)
    exact hPW z hz
  have h3 : ∀ z, ρ (P₁ z) = W₁ z := fun z => (h2 (e z)).trans (hσ z)
  have hC : ∀ f : K, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (MvPolynomial.C f)) = P₀ f ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.C f)) = W₀ f := fun f => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hX : ∀ i, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (X i)) = c i ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (X i)) = c i := fun i => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hk : ∀ f, ρ (P₀ f) = W₀ f := fun f => by rw [← (hC f).1, h3, (hC f).2]
  let ρ' : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    have := hk (algebraMap k K a); rwa [P₀.commutes, W₀.commutes] at this
  exact ⟨ρ', h1, hk, fun i => by
    show ρ (c i) = c i
    have := h3 (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (X i))
    rwa [(hX i).1, (hX i).2] at this⟩

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
