import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.StableChartRefinement.MovedGround.MovedGround
open IntermediateField Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

namespace ThetaPush
section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem embedding_mem_of_gaussVariable_mem (Y : PushedValuation X) (E : IntermediateField k Ω) (hK : ∀ f : adjoinTuple K ![Y.u], (f : Ω) ∈ K → Y.Q f ∈ E)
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

theorem adjoinTuple_baseFieldImage_eq_fieldRange (Y : PushedValuation X) : adjoinTuple (baseFieldImage Y) ![Y.u] = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, apply_mem_sup_adjoin_range K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    refine embedding_mem_of_gaussVariable_mem Y _ (fun f hf => ?_) (apply_mem_sup_adjoin_range _ ![Y.u] 0) f
    exact (le_sup_left : baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)

theorem exists_automorphismFamily_of_eq {L L' : IntermediateField k Ω} (e : L = L') {M : ℕ} {b : Fin M → Ω} (τ : AutomorphismFamily κg L b) :
    ∃ τ' : AutomorphismFamily κg L' b, τ'.g = τ.g ∧ (τ.HasGroupLaw → τ'.HasGroupLaw) := by
  subst e; exact ⟨τ, rfl, id⟩

end
end ThetaPush

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

set_option maxHeartbeats 1000000 in
theorem exists_isTorusForParameter (hFE : FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X) (h : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ τ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c), IsTorusForParameter Y τ := by
  classical
  obtain ⟨hBig, hC⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p h.inf
  have := hC
  have hKQ : IsSmallFiniteTypeOverGround Y.pushedGround (ThetaPush.baseFieldImage Y) := PushedHenselization.MovedGround.isSmallFiniteTypeOverGround_baseFieldImage hBig.triv Y h.vff.1 h.preserves_center_lowers_corank.2.2.2.2.1
  have hle : ThetaPush.baseFieldImage Y ≤ Y.Q.fieldRange := fun z hz => by
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hg1 : IsGaussTuple (normValuation _) (ThetaPush.baseFieldImage Y).val (Fin.append a Y.c) 1 :=
    isGaussTuple_mono hle (isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y h.ga)
  have hF := ((hFE Y.pushedGround hBig (ThetaPush.baseFieldImage Y) (N + X.e) (Fin.append a Y.c) hKQ hg1).1 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact Y.ru_pos) (ThetaPush.isGaussTuple_gaussVariable IsPresentedFunction.exists_tateExpansion Y)).2.2 0
    (by have := h.e_pos; omega)
  obtain ⟨τ, ⟨l, hfix, hu⟩, hgrp⟩ := hF
  obtain ⟨τ', hg, hgrp'⟩ := ThetaPush.exists_automorphismFamily_of_eq (ThetaPush.adjoinTuple_baseFieldImage_eq_fieldRange Y) τ
  refine ⟨τ', ⟨fun f hf => ?_, l, ?_⟩, hgrp' hgrp⟩
  · rw [hg]; exact hfix _ (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)
  · rw [hg]; simpa using hu 0

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
