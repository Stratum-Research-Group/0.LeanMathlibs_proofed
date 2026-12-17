import Foliation.Curves.GaloisCharts.ValuationSubringByCentre
import Foliation.Curves.GaloisCharts.ConjugateValuationExtensions

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts
open scoped Pointwise

attribute [local instance] valuationSubringAlgebraOfTower

theorem valuationSubringsConjugateUnderGalois : ValuationSubringsConjugateUnderGalois.{u} := by
  intro K L _ _ _ _ _ V₁ V₂ h
  set V : ValuationSubring K := V₁.comap (algebraMap K L) with hV
  have hV₁ : ∀ a : K, a ∈ V ↔ algebraMap K L a ∈ V₁ := fun a => ValuationSubring.mem_comap
  have hV₂ : ∀ a : K, a ∈ V ↔ algebraMap K L a ∈ V₂ := fun a => (hV₁ a).trans (h a)
  have : SMulCommClass (L ≃ₐ[K] L) V L := ⟨fun g r y => by
    rw [AlgEquiv.smul_def, AlgEquiv.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    exact g.commutes (r : K)⟩
  let B := integralClosure V L
  have hB : ∀ W : ValuationSubring L, (∀ a : K, a ∈ V ↔ algebraMap K L a ∈ W) →
      ∀ b : B, (b : L) ∈ W :=
    fun W hW b => mem_valuationSubring_of_isIntegral_of_le V W (fun a ha => (hW a).1 ha) _ b.2
  have : Algebra.IsInvariant V B (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      exact congrArg (fun t : B => (t : L)) (hb g)
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    obtain ⟨a, ha⟩ := hfix
    have haV : a ∈ V := (hV₁ a).2 (by rw [ha]; exact hB V₁ hV₁ b)
    exact ⟨⟨a, haV⟩, Subtype.ext ha⟩⟩
  let φ : ∀ W : ValuationSubring L, (∀ a : K, a ∈ V ↔ algebraMap K L a ∈ W) → B →+* W :=
    fun W hW => (algebraMap B L).codRestrict W (hB W hW)
  let P : ∀ W : ValuationSubring L, (∀ a : K, a ∈ V ↔ algebraMap K L a ∈ W) → Ideal B :=
    fun W hW => (IsLocalRing.maximalIdeal W).comap (φ W hW)
  have hPmem : ∀ W hW (b : B), b ∈ P W hW ↔ ¬ ((b : L) ≠ 0 ∧ (b : L)⁻¹ ∈ W) := by
    intro W hW b
    show φ W hW b ∈ IsLocalRing.maximalIdeal W ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (valuationSubring_isUnit_mk_iff W _ (hB W hW b))
  have : (P V₁ hV₁).IsPrime := Ideal.comap_isPrime (φ V₁ hV₁) (IsLocalRing.maximalIdeal V₁)
  have : (P V₂ hV₂).IsPrime := Ideal.comap_isPrime (φ V₂ hV₂) (IsLocalRing.maximalIdeal V₂)
  have hunder : (P V₂ hV₂).under V = (P V₁ hV₁).under V := by
    ext r
    show algebraMap V B r ∈ P V₂ hV₂ ↔ algebraMap V B r ∈ P V₁ hV₁
    rw [hPmem V₂ hV₂, hPmem V₁ hV₁]
    show ¬ (algebraMap K L (r : K) ≠ 0 ∧ (algebraMap K L (r : K))⁻¹ ∈ V₂) ↔
      ¬ (algebraMap K L (r : K) ≠ 0 ∧ (algebraMap K L (r : K))⁻¹ ∈ V₁)
    rw [← map_inv₀, ← h]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq V B (L ≃ₐ[K] L)
    (P V₂ hV₂) (P V₁ hV₁) hunder
  refine ⟨g⁻¹, ?_⟩
  have hkey : ∀ b : B, b ∈ P V₁ hV₁ ↔ g⁻¹ • b ∈ P V₂ hV₂ := fun b => by
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  set σ := g⁻¹ with hσ
  let W : ValuationSubring L := V₂.comap (σ : L →+* L)
  have hWmem : ∀ y, y ∈ W ↔ σ y ∈ V₂ := fun y => ValuationSubring.mem_comap
  have hVW : ∀ a : K, a ∈ V ↔ algebraMap K L a ∈ W := fun a => by
    rw [hWmem, σ.commutes]; exact hV₂ a
  have hcen : ∀ b : L, IsIntegral V b → b ≠ 0 → (b⁻¹ ∈ V₁ ↔ b⁻¹ ∈ W) := by
    intro b hb hb0
    have hk := hkey ⟨b, hb⟩
    rw [hPmem V₁ hV₁, hPmem V₂ hV₂] at hk
    have hs : ((σ • (⟨b, hb⟩ : B) : B) : L) = σ b := rfl
    rw [hs] at hk
    have hσb : σ b ≠ 0 := (map_ne_zero σ).mpr hb0
    rw [hWmem, map_inv₀]
    exact not_iff_not.mp (by simpa [hb0, hσb] using hk)
  have h1 : V₁ ≤ W := valuationSubring_le_of_centre_le V V₁ W hV₁ (fun a ha => (hVW a).1 ha)
    fun b hb hb0 hbi => (hcen b hb hb0).1 hbi
  have h2 : W ≤ V₁ := valuationSubring_le_of_centre_le V W V₁ hVW (fun a ha => (hV₁ a).1 ha)
    fun b hb hb0 hbi => (hcen b hb hb0).2 hbi
  intro x
  rw [← hWmem]
  exact ⟨fun hx => h2 hx, fun hx => h1 hx⟩

end Foliation.Curves.GaloisCharts
