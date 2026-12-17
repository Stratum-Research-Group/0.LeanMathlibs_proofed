import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueFieldExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace SeparableChart

theorem isSeparable_of_equiv {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (L : IntermediateField k κ)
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

theorem exists_separable_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    HasSeparatingCoordinate k Ω w := by
  intro B hBfg hB1
  have : IsAlgClosed k := hG.1
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_residue (k := k) (w := w)
  obtain ⟨t, ht⟩ := hBfg
  have htB : ∀ z ∈ t, w z ≤ 1 := fun z hz => hB1 z (ht ▸ Algebra.subset_adjoin hz)
  let g : t → (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) := fun z => ⟨z, htB z z.2⟩
  have hs'val : Subtype.val '' Set.range g = (t : Set Ω) := by
    rw [← Set.range_comp]; ext z; simp [g]
  set L : IntermediateField (residueField ρ hρ) κ := IntermediateField.adjoin (residueField ρ hρ) (ρ '' Set.range g) with hL
  have hLfin : (ρ '' Set.range g).Finite := (Set.finite_range g).image _
  have : Algebra.EssFiniteType (residueField ρ hρ) L :=
    IntermediateField.essFiniteType_iff.mpr ⟨hLfin.toFinset, by simp [L]⟩
  have hR : center w B ≤ (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) := fun f hf => center_le_one hB1 f hf
  have hmem : ∀ f : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω), (f : Ω) ∈ center w B → ρ f ∈ L := by
    intro f hf
    exact (residue_eq_of_center ρ hρ (Set.range g) (ρ f)).mpr ⟨f, by rwa [hs'val, ht], rfl⟩
  have := perfectField_residueField ρ hρ
  obtain ⟨b, hb, hbsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (residueField ρ hρ) L
  let e : Fin b.card ≃ b := b.equivFin.symm
  have hlift : ∀ l : Fin b.card, ∃ f : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω), (f : Ω) ∈ center w B ∧ ρ f = ((e l : L) : κ) := by
    intro l
    have := (residue_eq_of_center ρ hρ (Set.range g) ((e l : L) : κ)).mp (e l : L).2
    rwa [hs'val, ht] at this
  choose F hFc hFρ using hlift
  refine ⟨b.card, fun l => (F l : Ω), hFc, ?_, ?_, ?_⟩
  · rw [residue_independent_iff ρ hρ F]
    have h1 : AlgebraicIndependent (residueField ρ hρ) (fun l => (e l : L)) := hb.1.comp _ e.injective
    have h2 := h1.map' (f := L.val) L.val.injective
    convert h2 using 1
    ext l; simp [hFρ]
  · rw [residue_separable_iff ρ hρ hR F]
    intro f hf
    have ha := hmem ⟨f, hR hf⟩ hf
    have hsep : IsSeparable (adjoin (residueField ρ hρ) (b : Set L)) (⟨_, ha⟩ : L) := Algebra.IsSeparable.isSeparable _ _
    have h3 := SeparableChart.isSeparable_of_equiv L (b : Set L) _ hsep
    have hset : Set.range (fun l => ρ (F l)) = L.val '' (b : Set L) := by
      ext z; constructor
      · rintro ⟨l, rfl⟩; exact ⟨e l, (e l).2, (hFρ l).symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨e.symm ⟨y, hy⟩, by simp [hFρ]⟩
    rw [hset]; exact h3
  · intro m W' hW' hind
    let G : Fin m → (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) := fun l => ⟨W' l, hR (hW' l)⟩
    have h1 := (residue_independent_iff ρ hρ G).mp hind
    let c : Fin m → L := fun l => ⟨ρ (G l), hmem (G l) (hW' l)⟩
    have h2 : AlgebraicIndependent (residueField ρ hρ) c := AlgebraicIndependent.of_comp L.val h1
    have h3 := h2.lift_cardinalMk_le_trdeg
    rw [← hb.cardinalMk_eq_trdeg] at h3
    simpa using h3

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
