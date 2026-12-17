import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ImageOfBase
import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
open IntermediateField Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

namespace ThetaPushExtension
section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem embedding_apply_mem_of_parameter_mem (Y : PushedEmbedding X) (E : IntermediateField k Ω) (hK : ∀ f : adjoinTuple K ![Y.u], (f : Ω) ∈ K → Y.Q f ∈ E)
    (hu : Y.u ∈ E) (f : adjoinTuple K ![Y.u]) : Y.Q f ∈ E := by
  let L := adjoinTuple K ![Y.u]
  let S : Subfield L := E.toSubfield.comap (Y.Q : L →+* Ω)
  let T : Subfield Ω := S.map (L.val : L →+* Ω)
  let T' : IntermediateField k Ω :=
    { carrier := T, mul_mem' := fun ha hb => T.mul_mem ha hb, one_mem' := T.one_mem,
      add_mem' := fun ha hb => T.add_mem ha hb, zero_mem' := T.zero_mem,
      algebraMap_mem' := fun x => ⟨algebraMap k L x, by
        show Y.Q (algebraMap k L x) ∈ E
        rw [AlgHom.commutes]; exact E.algebraMap_mem x, rfl⟩,
      inv_mem' := fun _ hx => T.inv_mem hx }
  have hBaseLeImage : K ≤ T' := fun z hz => ⟨⟨z, (le_sup_left : K ≤ L) hz⟩, hK _ hz, rfl⟩
  have huT : adjoin k (Set.range ![Y.u]) ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu' : Y.u ∈ L := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ L) (subset_adjoin k _ ⟨0, rfl⟩)
    refine ⟨⟨Y.u, hu'⟩, ?_, rfl⟩
    show Y.Q ⟨Y.u, hu'⟩ ∈ E
    rw [Y.Q_u _ rfl]; exact hu
  obtain ⟨g, hg, hgf⟩ := (sup_le hBaseLeImage huT : L ≤ T') f.2
  have : g = f := Subtype.ext hgf
  rw [← this]; exact hg

theorem adjoinTuple_imageOfBase_parameter_eq_fieldRange (Y : PushedEmbedding X) : adjoinTuple (imageOfBase Y) ![Y.u] = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, mem_sup_adjoin_range_self K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    refine embedding_apply_mem_of_parameter_mem Y _ (fun f hf => ?_) (mem_sup_adjoin_range_self _ ![Y.u] 0) f
    exact (le_sup_left : imageOfBase Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)

theorem exists_isometricFamily_of_eq {L L' : IntermediateField k Ω} (e : L = L') {M : ℕ} {b : Fin M → Ω} (τ : IsometricFamily L b) :
    ∃ τ' : IsometricFamily L' b, τ'.g = τ.g ∧ (τ.IsGroupLaw → τ'.IsGroupLaw) := by
  subst e; exact ⟨τ, rfl, id⟩

end
end ThetaPushExtension

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_isTorusOfUnit (hFE : FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedEmbedding X) (h : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ τ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c), IsTorusOfUnit Y τ := by
  classical
  obtain ⟨hBig, hC⟩ := EquivariantActions.largeAndComplete k κ p h.inf
  have := hC
  have hKess : Algebra.EssFiniteType k (adjoinTuple K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hKQ : Algebra.EssFiniteType k (ThetaPushExtension.imageOfBase Y) := by
    have := hKess
    exact Algebra.EssFiniteType.of_surjective
      ((Y.Q.comp (IntermediateField.inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).codRestrict
        (ThetaPushExtension.imageOfBase Y).toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
      (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hle : ThetaPushExtension.imageOfBase Y ≤ Y.Q.fieldRange := fun z hz => by
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hg1 : IsGaussTuple (normValuation _) (ThetaPushExtension.imageOfBase Y).val (Fin.append a Y.c) 1 :=
    isGaussTuple_of_le hle (isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y h.ga)
  have hF := ((hFE hBig (ThetaPushExtension.imageOfBase Y) (N + X.e) (Fin.append a Y.c) hKQ hg1).1 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact Y.ru_pos) (ThetaPushExtension.isGaussTuple_parameter henselianFunctionsAreRestrictedPowerSeries Y)).2.2 0
    (by have := h.e_pos; omega)
  obtain ⟨τ, ⟨l, hfix, hu⟩, hgrp⟩ := hF
  obtain ⟨τ', hg, hgrp'⟩ := ThetaPushExtension.exists_isometricFamily_of_eq (ThetaPushExtension.adjoinTuple_imageOfBase_parameter_eq_fieldRange Y) τ
  refine ⟨τ', ⟨fun f hf => ?_, l, ?_⟩, hgrp' hgrp⟩
  · rw [hg]; exact hfix _ (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)
  · rw [hg]; simpa using hu 0

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
