import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.ValueSectionExtension
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarResidueField
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ValuationExtension
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries (AbhyankarResidueAlgebraic ValuationExtendsToAlgebraicClosure valuationMaximalIdeal valuationMaximalIdeal_isMaximal nonempty_algHom_of_isAlgebraic_adjoin_finset isAlgebraic_residue_adjoin_of_polynomial)

theorem exists_finset_isAlgebraic_algebraicClosure {F L : Type u} [Field F] [Field L] [Algebra F L] (t : Finset L)
    (ht : ∀ x : L, IsAlgebraic (IntermediateField.adjoin F (t : Set L)) x) :
    ∃ t' : Finset (AlgebraicClosure L), ∀ y : AlgebraicClosure L,
      IsAlgebraic (IntermediateField.adjoin F (t' : Set (AlgebraicClosure L))) y := by
  classical
  refine ⟨t.image (algebraMap L (AlgebraicClosure L)), fun y => ?_⟩
  have hmap : (IntermediateField.adjoin F (t : Set L)).map (IsScalarTower.toAlgHom F L (AlgebraicClosure L)) =
      IntermediateField.adjoin F ((t.image (algebraMap L (AlgebraicClosure L)) : Finset _) : Set (AlgebraicClosure L)) := by
    rw [IntermediateField.adjoin_map, Finset.coe_image]; rfl
  have hin : ∀ z : IntermediateField.adjoin F (t : Set L),
      ((algebraMap L (AlgebraicClosure L)).comp (algebraMap (IntermediateField.adjoin F (t : Set L)) L)) z ∈
      IntermediateField.adjoin F ((t.image (algebraMap L (AlgebraicClosure L)) : Finset _) : Set (AlgebraicClosure L)) :=
    fun z => by rw [← hmap]; exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  have h1 : Algebra.IsAlgebraic (IntermediateField.adjoin F (t : Set L)) L := ⟨ht⟩
  have h2 : Algebra.IsAlgebraic (IntermediateField.adjoin F (t : Set L)) (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans _ L _
  have hy : IsAlgebraic (IntermediateField.adjoin F (t : Set L)) y := Algebra.IsAlgebraic.isAlgebraic y
  exact hy.ringHom_of_comp_eq (RingHom.codRestrict _ _ hin) (RingHom.id (AlgebraicClosure L))
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

@[instance_reducible] noncomputable def residueQuotientField {L : Type u} [Field L] (w : Valuation L ℝ≥0) : Field (w.integer ⧸ valuationMaximalIdeal w) :=
  @Ideal.Quotient.field _ _ _ (valuationMaximalIdeal_isMaximal w)

attribute [local instance] residueQuotientField

set_option maxHeartbeats 6500000 in
theorem exists_isometric_ringHom_extension (hB1 : MatchedEmbeddingExtendsSubring.{u}) (hSec : ExistsValueSection.{u}) (hR : AbhyankarResidueAlgebraic.{u})
    (kF κ : Type u) [Field kF] [Field κ]
    [IsAlgClosed κ] [Algebra kF κ] (D : ValuedFieldWithResidue kF) (s : D.ValueSection) (j : D.F →+* RealHahnSeriesField κ)
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent kF a) (hj : ∀ x, LeadingTermsMatch D s (algebraMap kF κ) x (j x))
    (L' : Type u) [Field L'] [IsAlgClosed L'] [Algebra D.F L'] (w' : Valuation L' ℝ≥0)
    (hw' : ∀ x : D.F, w' (algebraMap D.F L' x) = D.v x)
    (t : Finset L') (ht : ∀ x : L', IsAlgebraic (IntermediateField.adjoin D.F (t : Set L')) x) :
    ∃ J : L' →+* RealHahnSeriesField κ, (∀ x : D.F, J (algebraMap D.F L' x) = j x) ∧ ∀ x : L', ‖J x‖ = ((w' x : ℝ≥0) : ℝ) := by
  classical
  let D' : ValuedFieldWithResidue (w'.integer ⧸ valuationMaximalIdeal w') :=
    { F := L'
      v := w'
      ρ := Ideal.Quotient.mk _
      ρ_surj := Ideal.Quotient.mk_surjective
      ρ_ker := fun x => Ideal.Quotient.eq_zero_iff_mem }
  have : IsAlgClosed D'.F := ‹IsAlgClosed L'›
  obtain ⟨s₀⟩ := hSec _ D'
  obtain ⟨s', hs'⟩ := exists_valueSection_extension_of_isometry D D' (algebraMap D.F L') hw' s s₀
  let incl : D.v.integer →+* w'.integer :=
    ((algebraMap D.F L').comp D.v.integer.subtype).codRestrict w'.integer (fun x => by
      change w' (algebraMap D.F L' x) ≤ 1; rw [hw']; exact x.2)
  let g : D.v.integer →+* (w'.integer ⧸ valuationMaximalIdeal w') := (Ideal.Quotient.mk _).comp incl
  have hg : RingHom.ker D.ρ ≤ RingHom.ker g := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    change w' (algebraMap D.F L' x) < 1
    rw [hw']; exact (D.ρ_ker x).1 hx
  let φ : kF →+* (w'.integer ⧸ valuationMaximalIdeal w') := D.ρ.liftOfSurjective D.ρ_surj ⟨g, hg⟩
  have hφ : ∀ x, φ (D.ρ x) = g x := fun x => RingHom.liftOfSurjective_comp_apply _ _ _ x
  letI : Algebra kF (w'.integer ⧸ valuationMaximalIdeal w') := φ.toAlgebra
  obtain ⟨T, hT1, hT⟩ := hR D.F L' w' t ht
  let T' : Finset (w'.integer ⧸ valuationMaximalIdeal w') :=
    T.attach.image fun τ => Ideal.Quotient.mk _ (⟨τ.1, hT1 τ.1 τ.2⟩ : w'.integer)
  let res : w'.integer →+* (w'.integer ⧸ valuationMaximalIdeal w') := Ideal.Quotient.mk _
  have hres (u : w'.integer) : res u = 0 ↔ w' (u : L') < 1 :=
    Ideal.Quotient.eq_zero_iff_mem
  have hF (γ : D.F) (hγ : w' (algebraMap D.F L' γ) ≤ 1) :
      ∃ a : kF, algebraMap kF (w'.integer ⧸ valuationMaximalIdeal w') a = res ⟨algebraMap D.F L' γ, hγ⟩ := by
    let x : D.v.integer := ⟨γ, by change D.v γ ≤ 1; rwa [← hw']⟩
    refine ⟨D.ρ x, ?_⟩
    change φ (D.ρ x) = g x
    exact hφ x
  have hT' (τ : L') (hτ : τ ∈ T) : res ⟨τ, hT1 τ hτ⟩ ∈ T' :=
    Finset.mem_image.2 ⟨⟨τ, hτ⟩, Finset.mem_attach _ _, rfl⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin kF (T' : Set (w'.integer ⧸ valuationMaximalIdeal w'))) (w'.integer ⧸ valuationMaximalIdeal w') := by
    constructor
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨Q, hQc, hQ1, hQu⟩ := hT u u.2
    exact isAlgebraic_residue_adjoin_of_polynomial
      (F := D.F) (L := L') (k := kF) (k' := w'.integer ⧸ valuationMaximalIdeal w')
      w' res hres hF T hT1 T' hT' u Q hQc hQ1 hQu
  obtain ⟨ψ⟩ := nonempty_algHom_of_isAlgebraic_adjoin_finset T' hAlg hκ
  have hψ : ∀ x : D.v.integer, ψ (Ideal.Quotient.mk _ (incl x)) = algebraMap kF κ (D.ρ x) := fun x => by
    rw [← ψ.commutes]; congr 1; exact (hφ x).symm
  have hAC : IsAlgClosed (⊤ : Subfield κ) := IsAlgClosed.of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨J, hJ1, hJ2⟩ := hB1 (w'.integer ⧸ valuationMaximalIdeal w') κ D' s' ψ.toRingHom ⊤ ⊤
    (fun g _ n hn => ⟨g / n, AddSubgroup.mem_top _, by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp⟩)
    (fun g _ => AddSubgroup.mem_top _) hAC (fun a => Subfield.mem_top _)
    ((algebraMap D.F L').prod j).range (by
      rintro _ ⟨x, rfl⟩
      refine ⟨?_, fun g => ⟨Subfield.mem_top _, fun _ => AddSubgroup.mem_top _⟩⟩
      rcases hj x with ⟨h1, h2⟩ | ⟨h1, h2, u, hu1, hu2⟩
      · left; exact ⟨by change algebraMap D.F L' x = 0; rw [h1, map_zero], h2⟩
      · right
        refine ⟨h1, ?_, incl u, ?_, ?_⟩
        · change ((w' (algebraMap D.F L' x) : ℝ≥0) : ℝ) = _; rw [hw']; exact h2
        · change algebraMap D.F L' u * s'.s (j x).order = algebraMap D.F L' x
          rw [hs' _ ⟨x, h2⟩, ← map_mul, hu1]
        · exact (hψ u).trans hu2)
  refine ⟨J, fun x => hJ2 _ ⟨x, rfl⟩, fun x => ?_⟩
  rcases (hJ1 x).1 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · rw [h2, norm_zero, h1, map_zero, NNReal.coe_zero]
  · rw [RealHahnSeriesField.norm_def, if_neg h1]; exact h2.symm

theorem extendsIsometricToFinitelyGenerated_of_abhyankarResidueAlgebraic (hB1 : MatchedEmbeddingExtendsSubring.{u}) (hSec : ExistsValueSection.{u}) (hR : AbhyankarResidueAlgebraic.{u}) (hVE : ValuationExtendsToAlgebraicClosure.{u}) : ExtendsIsometricToFinitelyGenerated.{u} := by
  intro kF κ _ _ _ _ D _ s j hκ hj L _ _ w hw ⟨t, ht⟩
  obtain ⟨w', hw'⟩ := hVE L w
  obtain ⟨t', ht'⟩ := exists_finset_isAlgebraic_algebraicClosure t ht
  obtain ⟨J, hJ1, hJ2⟩ := exists_isometric_ringHom_extension hB1 hSec hR kF κ D s j hκ hj (AlgebraicClosure L) w'
    (fun x => by rw [IsScalarTower.algebraMap_apply D.F L (AlgebraicClosure L), hw', hw]) t' ht'
  exact ⟨J.comp (algebraMap L _),
    fun x => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hJ1],
    fun x => by rw [RingHom.comp_apply, hJ2, hw']⟩

theorem extendsIsometricToFinitelyGenerated_of_existsValueSection (hB1 : MatchedEmbeddingExtendsSubring.{u}) (hSec : ExistsValueSection.{u}) : ExtendsIsometricToFinitelyGenerated.{u} := extendsIsometricToFinitelyGenerated_of_abhyankarResidueAlgebraic hB1 hSec TeichmullerExpansion.TeichmullerSeries.abhyankarResidueAlgebraic TeichmullerExpansion.TeichmullerSeries.valuationExtendsToAlgebraicClosure

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
