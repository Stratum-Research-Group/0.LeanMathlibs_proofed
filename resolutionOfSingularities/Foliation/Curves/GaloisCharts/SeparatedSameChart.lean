import Foliation.Curves.GaloisCharts.DominatingValuationExtension
import Foliation.Curves.GaloisCharts.ResolutionContainsBaseSeparatedRegular
import Foliation.Curves.GaloisCharts.GaloisChartIntegralClosure
import Foliation.Curves.GaloisCharts.ValuationConjugacy

open Foliation.Statement CompleteModels

universe u

namespace Foliation.Curves.GaloisCharts

theorem descendedResolutionSeparatedSameChart_of (h6 : ResolutionLocalRingsAutStable.{u}) (h7 : ResolutionEquivariantSmoothAffineCover.{u}) : DescendedResolutionSeparatedSameChart.{u} := by
  intro R hR k K L _ _ _ _ _ _ _ _ _ _ A hAfg hAfr hAic hDt O₁ hO₁ O₂ hO₂ V hVk hd₁ hd₂
  classical
  obtain ⟨-, hDfr, hDic, hDgal, -⟩ := integralClosureGaloisProperties k K L A hAfg hAfr hAic

  let f : (L ≃ₐ[K] L) →* (L ≃ₐ[k] L) :=
    { toFun := fun σ => σ.restrictScalars k
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let H : Subgroup (L ≃ₐ[k] L) := f.range
  have hHfin : Finite H := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hHstab : ∀ σ ∈ H, (integralClosureIn k A L).map σ.toAlgHom = integralClosureIn k A L := by
    rintro _ ⟨τ, rfl⟩
    exact hDgal τ
  obtain ⟨n, E, hE, hmemE⟩ := h7 R hR k L (integralClosureIn k A L) hDt hDfr hDic H hHfin hHstab
  have hEgal : ∀ q, ∀ σ : L ≃ₐ[K] L, (E q).map (σ.restrictScalars k).toAlgHom = E q :=
    fun q σ => (hE q).2.2.2.1 (σ.restrictScalars k) ⟨σ, rfl⟩

  have hext : ∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, RingDominates (comapBaseField k K O : Set K) (V : Set K) →
      ∃ W : ValuationSubring L, (∀ a : K, algebraMap K L a ∈ W ↔ a ∈ V) ∧
        RingDominates (O : Set L) (W : Set L) := by
    intro O hO hd
    obtain ⟨q, P, hP, hOP⟩ := (hmemE O).1 hO
    exact existsDominatingValuationExtension k K L (E q) (hEgal q) P hP O hOP V hd
  obtain ⟨W₁, hW₁, hdom₁⟩ := hext O₁ hO₁ hd₁
  obtain ⟨W₂, hW₂, hdom₂⟩ := hext O₂ hO₂ hd₂
  obtain ⟨τ, hτ⟩ := valuationSubringsConjugateUnderGalois K L W₁ W₂ (fun a => (hW₁ a).trans (hW₂ a).symm)

  let σ : L ≃ₐ[k] L := (τ.symm).restrictScalars k
  have hσD : (integralClosureIn k A L).map σ.toAlgHom = integralClosureIn k A L := hDgal τ.symm
  have hO₂' := h6 R hR k L (integralClosureIn k A L) hDt hDfr hDic σ hσD O₂ hO₂
  have hmem' : ∀ x : L, x ∈ O₂.map σ.toAlgHom ↔ τ x ∈ O₂ := by
    intro x
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show τ (τ.symm y) ∈ O₂
      rw [AlgEquiv.apply_symm_apply]; exact hy
    · intro hx
      refine ⟨τ x, hx, ?_⟩
      show τ.symm (τ x) = x
      exact AlgEquiv.symm_apply_apply τ x
  have hnu : ∀ (S : Set L) (T : Set L), (∀ y, y ∈ S ↔ τ y ∈ T) → ∀ x, IsNonunitIn S x ↔ IsNonunitIn T (τ x) := by
    intro S T hST x
    simp only [IsNonunitIn, hST, map_inv₀, map_eq_zero_iff _ τ.injective]
  have hdom₂' : RingDominates ((O₂.map σ.toAlgHom : Subalgebra k L) : Set L) (W₁ : Set L) := by
    constructor
    · intro x hx
      have h1 : τ x ∈ O₂ := (hmem' x).1 hx
      exact (hτ x).1 (hdom₂.1 h1)
    · intro x hx
      rw [hnu _ (O₂ : Set L) (fun y => hmem' y) x, hdom₂.2 (τ x) ((hmem' x).1 hx),
        hnu (W₁ : Set L) (W₂ : Set L) (fun y => (hτ y).symm) x]
  have hW₁k : IsValuationRingOver k W₁ := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, hW₁]
    exact hVk c
  have heq : O₁ = O₂.map σ.toAlgHom :=
    resolutionLocalRingsSeparated R hR k L (integralClosureIn k A L) hDt hDfr hDic W₁ hW₁k O₁ hO₁ _ hO₂' hdom₁ hdom₂'
  ext a
  show IsScalarTower.toAlgHom k K L a ∈ O₁ ↔ IsScalarTower.toAlgHom k K L a ∈ O₂
  rw [IsScalarTower.coe_toAlgHom', heq, hmem', AlgEquiv.commutes]

end Foliation.Curves.GaloisCharts
