import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace SeparableChart

theorem isSeparable_adjoin_image_val {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (L : IntermediateField k κ)
    (S : Set L) (a : L) (h : IsSeparable (adjoin k S) a) :
    IsSeparable (adjoin k (L.val '' S)) (a : κ) := by
  rw [← adjoin_map]
  set E := adjoin k S
  let φ := IntermediateField.equivMap E L.val
  have hq : (Polynomial.map (φ : E →+* E.map L.val) (minpoly E a)).Separable :=
    (show (minpoly E a).Separable from h).map
  have h0 : Polynomial.aeval (a : κ) (Polynomial.map (φ : E →+* E.map L.val) (minpoly E a)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (E.map L.val) κ).comp (φ : E →+* E.map L.val) =
        (L.val : L →+* κ).comp (algebraMap E L) := by
      ext x; rfl
    rw [hc]
    have h1 := Polynomial.hom_eval₂ (minpoly E a) (algebraMap E L) (L.val : L →+* κ) a
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h1
    exact h1.symm
  exact hq.of_dvd (minpoly.dvd _ _ h0)

end SeparableChart

theorem existsSeparatingResidueBasis_of_isAlgClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ExistsSeparatingResidueBasis k Ω w := by
  intro B hBfg hB1
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  obtain ⟨t, ht⟩ := hBfg
  have htB : ∀ z ∈ t, w z ≤ 1 := fun z hz => hB1 z (ht ▸ Algebra.subset_adjoin hz)
  let g : t → valuationSubalgebra hw := fun z => ⟨z, htB z z.2⟩
  have hs'val : Subtype.val '' Set.range g = (t : Set Ω) := by
    rw [← Set.range_comp]; ext z; simp [g]
  set L : IntermediateField k κ := IntermediateField.adjoin k (ρ '' Set.range g) with hL
  have hLfin : (ρ '' Set.range g).Finite := (Set.finite_range g).image _
  have : Algebra.EssFiniteType k L :=
    IntermediateField.essFiniteType_iff.mpr ⟨hLfin.toFinset, by simp [L]⟩
  have hR : localizationAtCenterSubalgebra w B ≤ valuationSubalgebra hw := fun f hf => valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1 f hf
  have hmem : ∀ f : valuationSubalgebra hw, (f : Ω) ∈ localizationAtCenterSubalgebra w B → ρ f ∈ L := by
    intro f hf
    exact (mem_adjoin_residue_iff hw ρ hρ (Set.range g) (ρ f)).mpr ⟨f, by rwa [hs'val, ht], rfl⟩
  obtain ⟨b, hb, hbsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  let e : Fin b.card ≃ b := b.equivFin.symm
  have hlift : ∀ l : Fin b.card, ∃ f : valuationSubalgebra hw, (f : Ω) ∈ localizationAtCenterSubalgebra w B ∧ ρ f = ((e l : L) : κ) := by
    intro l
    have := (mem_adjoin_residue_iff hw ρ hρ (Set.range g) ((e l : L) : κ)).mp (e l : L).2
    rwa [hs'val, ht] at this
  choose F hFc hFρ using hlift
  refine ⟨b.card, fun l => (F l : Ω), hFc, ?_, ?_, ?_⟩
  · rw [resIndep_iff_algebraicIndependent_residue hw ρ hρ F]
    have h1 : AlgebraicIndependent k (fun l => (e l : L)) := hb.1.comp _ e.injective
    have h2 := h1.map' (f := L.val) L.val.injective
    convert h2 using 1
    ext l; simp [hFρ]
  · rw [residueSeparableOver_iff hw ρ hρ hR F]
    intro f hf
    have ha := hmem ⟨f, hR hf⟩ hf
    have hsep : IsSeparable (adjoin k (b : Set L)) (⟨_, ha⟩ : L) := Algebra.IsSeparable.isSeparable _ _
    have h3 := SeparableChart.isSeparable_adjoin_image_val L (b : Set L) _ hsep
    have hset : Set.range (fun l => ρ (F l)) = L.val '' (b : Set L) := by
      ext z; constructor
      · rintro ⟨l, rfl⟩; exact ⟨e l, (e l).2, (hFρ l).symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨e.symm ⟨y, hy⟩, by simp [hFρ]⟩
    rw [hset]; exact h3
  · intro m W' hW' hind
    let G : Fin m → valuationSubalgebra hw := fun l => ⟨W' l, hR (hW' l)⟩
    have h1 := (resIndep_iff_algebraicIndependent_residue hw ρ hρ G).mp hind
    let c : Fin m → L := fun l => ⟨ρ (G l), hmem (G l) (hW' l)⟩
    have h2 : AlgebraicIndependent k c := AlgebraicIndependent.of_comp L.val h1
    have h3 := h2.lift_cardinalMk_le_trdeg
    rw [← hb.cardinalMk_eq_trdeg] at h3
    simpa using h3

end Desingularization.SemistableReduction.Charts
