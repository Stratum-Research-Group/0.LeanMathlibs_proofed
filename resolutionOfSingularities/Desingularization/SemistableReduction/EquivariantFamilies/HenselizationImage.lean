import Desingularization.SemistableReduction.EquivariantFamilies.AdjoinTuple
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem apply_mem_of_apply_mem_generators {M T : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hSM : S ⊆ M)
    (hMS : M ≤ adjoin k S) (ψ : M →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hS : ∀ s (hs : s ∈ S), ψ ⟨s, hSM hs⟩ ∈ T)
    (x : M) : ψ x ∈ T := by
  let E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
    { carrier := {y | ∃ hy : y ∈ M, ψ ⟨y, hy⟩ ∈ T}
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        have : (⟨a * b, mul_mem ha hb⟩ : M) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, map_mul]; exact mul_mem ha' hb'⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        have : (⟨a + b, add_mem ha hb⟩ : M) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add]; exact add_mem ha' hb'⟩
      algebraMap_mem' := fun c => ⟨M.algebraMap_mem c, by
        have : (⟨algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
        rw [this, AlgHom.commutes]; exact T.algebraMap_mem c⟩
      inv_mem' := fun a ⟨ha, ha'⟩ => ⟨inv_mem ha, by
        have : (⟨a⁻¹, inv_mem ha⟩ : M) = (⟨a, ha⟩ : M)⁻¹ := rfl
        rw [this, map_inv₀]; exact inv_mem ha'⟩ }
  have hSE : S ⊆ E := fun s hs => ⟨hSM hs, hS s hs⟩
  obtain ⟨hx, hx'⟩ := (hMS.trans (adjoin_le_iff.2 hSE)) x.2
  exact hx'

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K}

theorem le_adjoin_root_coordinates {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G) :
    K ≤ adjoin k (insert θ (range Ch.coordinates)) := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := Ch.aff
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  have key : ∀ x ∈ Ch.R, x ∈ adjoin k (insert θ (range Ch.coordinates)) := fun x hx => by
    rw [hstd.2.2.2.2] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (algebra_adjoin_le_adjoin k _ hg') (algebra_adjoin_le_adjoin k _ hh')
  exact div_mem (key _ (mem_localRing_of_mem_of_eq_centerSubalgebra Ch hR hg)) (key _ (mem_localRing_of_mem_of_eq_centerSubalgebra Ch hR hh))

theorem apply_mem_henselization_map (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (F : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) F) :
    g x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (F.map (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · have hsep : (minpoly F x).Separable := hx.1
    let e := IntermediateField.equivMap F (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    have hq : ((minpoly F x).map (e : F →+* F.map (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ))).Separable :=
      hsep.map
    refine hq.of_dvd (minpoly.dvd _ _ ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    have : ((algebraMap (F.map (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries κ)).comp
        (e : F →+* F.map (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ))) =
        (g : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap F (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
      ext y; rfl
    rw [this]
    have h2 := Polynomial.hom_eval₂ (minpoly F x) (algebraMap F (Desingularization.AbsorbingWords.RealHahnSeries κ)) (g : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) x
    rw [Polynomial.aeval_def] at h0
    rw [h0, map_zero] at h2
    exact h2.symm
  · obtain ⟨c, hc, hc'⟩ := hx.2 ε hε
    refine ⟨g c, ⟨c, hc, rfl⟩, ?_⟩
    rw [← map_sub, normValuation_apply]
    rw [normValuation_apply] at hc'
    have : ‖g (x - c)‖₊ = ‖x - c‖₊ := by ext; exact hg _
    rwa [this]

theorem image_henselization_subset (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hL : ∀ x ∈ L, g x ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L) :
    g '' Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L ⊆ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 := apply_mem_henselization_map g hg L hx
  refine (hHenselizationIsImmediateIdempotent L).2.2.1 (L.map (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact hL y hy

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
