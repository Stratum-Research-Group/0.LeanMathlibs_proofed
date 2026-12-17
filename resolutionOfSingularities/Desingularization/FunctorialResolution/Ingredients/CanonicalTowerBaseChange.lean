import Desingularization.FunctorialResolution.CanonicalBlowupTower.PairInvariant
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.LocalBlowupTower Desingularization.FunctorialResolution.CanonicalBlowupTower Desingularization.FunctorialResolution

theorem canonical_blowup_tower_of_base_change (hBC : NormalizedBlowupLocalBaseChange.{u}) : BlowupTowerIdealsInvariant.{u} := by
  intro k _ _ p _ _ j R W hW w 𝔞 m cc mn nnG mJ JG hD A K ι X X' XX X₂ π₁ e₁ nn π₂ e₂ J'
    hπ₁ hopen₁ hcov₁ hcomp₁ hnn hπ₂ hopen₂ hcov₂ hcomp₂ hJ' Nj ν hfin _ hbl ρ₁ hρ d d' s
  obtain ⟨-, -, h𝔞, -, -, hnnG, hJG, h𝔟, -, -, -, -, -, -, -, -, hag⟩ := hD
  haveI := hopen₁
  let E₂ : (il : Σ i, Fin (mn i)) → Spec (CommRingCat.of (X' il.1 il.2)) ⟶ X₂ := fun il => e₂ il.1 il.2
  haveI : ∀ il : Σ i, Fin (mn i), IsOpenImmersion (E₂ il) := fun il => hopen₂ il.1 il.2
  have hc₁ : ∀ z : XX, ∃ i q, (e₁ i) q = z := by
    intro z
    have hz : z ∈ ⋃ i, Set.range (e₁ i).base := hcov₁ ▸ Set.mem_univ z
    obtain ⟨i, q, hq⟩ := Set.mem_iUnion.1 hz
    exact ⟨i, q, hq⟩
  have hc₂ : ∀ z : X₂, ∃ il q, (E₂ il) q = z := by
    intro z
    have hz : z ∈ ⋃ i, ⋃ l, Set.range (e₂ i l).base := hcov₂ ▸ Set.mem_univ z
    obtain ⟨i, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨l, q, hq⟩ := Set.mem_iUnion.1 hz
    exact ⟨⟨i, l⟩, q, hq⟩
  have hd₂ : ∀ il : Σ i, Fin (mn i), E₂ il ≫ π₂ ≫ π₁ =
      Spec.map (CommRingCat.ofHom (algebraMap A (X' il.1 il.2))) := by
    rintro ⟨i, l⟩
    show e₂ i l ≫ π₂ ≫ π₁ = _
    rw [← Category.assoc, hcomp₂, Category.assoc, hcomp₁, ← Spec.map_comp]
    rfl
  have key := pair_invariant hBC p R W hW w 𝔞 (Ideal.span (Set.range cc)) h𝔞 h𝔟
    X (fun il : Σ i, Fin (mn i) => X' il.1 il.2) (fun i => Set.range (nnG i))
    (fun il => Set.range (JG il.1 il.2))
    (by rintro i _ ⟨l, rfl⟩; exact (hnnG i l).1)
    (by rintro ⟨i, l⟩ _ ⟨l', rfl⟩; exact (hJG i l l').1)
    π₁ e₁ hc₁ hcomp₁ nn hnn π₂ E₂ hc₂ hd₂ J' (fun il => hJ' il.1 il.2) hπ₁ hπ₂ ν hbl ρ₁ hρ
    (by
      intro Y hY y hy b₁ b₂ h₁ h₂ φ₁ φ₂ hφ₁ hφ₂
      obtain ⟨H₁, H₂⟩ := hag Y hY y hy b₁ b₂ h₁ h₂ φ₁ φ₂ hφ₁ hφ₂
      exact ⟨H₁, by rintro ⟨i, l⟩ ⟨i', l'⟩; exact H₂ i l i' l'⟩)
  rw [localizedPushforwardIdeal_eq]
  intro Y y hy a b ha hb
  have := key Y y hy a b ha hb d d' s
  rw [Scheme.IdealSheafData.comap_comp _ (R.localSchemeMapOfEq a y w ha) (locToTower R W w),
    Scheme.IdealSheafData.comap_comp _ (R.localSchemeMapOfEq b y w hb) (locToTower R W w)] at this
  exact this

end Desingularization.FunctorialResolution.Ingredients
