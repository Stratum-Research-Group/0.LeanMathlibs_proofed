import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizationPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem exists_normalizedBlowupChart_of_dominates (hL : AlgebraicLemmas vk) {F : EquivariantVarietyWithBoundary vk K j} (hpp : ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F) {t W : IdealSheaf vk K} (hW : F.IsAdmissibleIdeal F.X W)
    {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) {x y : Subalgebra vk.integer K} (hx : IsCenterOnModel F W w x) (hy : IsCenterOnModel F t w y)
    (hxy : Dominates x y) :
    ∃ (R₁ : Subalgebra vk.integer K) (p s : K) (T : Set K), R₁ ∈ F.X ∧ Dominates y R₁ ∧ F.π R₁ = span R₁ {p} ∧
      p ∈ R₁ ∧ IsUnitIn w.R p ∧ T.Finite ∧ T ⊆ R₁ ∧ s ∈ T ∧ W R₁ = span R₁ T ∧ T ⊆ span x {s} ∧
      x ∈ spec (normalizedBlowupChart y T s) ∧ idealNorm F.X W w = w.v s ∧ IsUnitIn w.R s := by
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hy.1
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hcy : w.HasCenter R₁ := center_of_dominates hy.2 hd
  obtain ⟨p, hp⟩ := hpp R₁ hR₁
  have hpR : p ∈ R₁ :=
    (hL.idls.at_pt (isOpenIn_self hL F.var) F.idl hR₁).1 (by rw [hp]; exact subset_spanIn _ _ rfl)
  have hpU : IsUnitIn w.R p := by
    obtain ⟨hpos, ⟨g, hg, hgv⟩, -⟩ := idealNorm_eq_max_toFun_of_span_eq hL (hL.model.self F).2 hw hR₁ hcy (Set.finite_singleton p)
      (Set.singleton_nonempty p) (by simpa using hpR) hp
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact isUnitIn_support_of_toFun_pos (hcy.1 hpR) (hgv ▸ hpos)
  obtain ⟨hWsub, -, T, hT, -, hSpanEq⟩ := hL.idls.at_pt (isOpenIn_self hL F.var) hW.1 hR₁
  have hTR : T ⊆ R₁ := fun z hz => hWsub (by rw [hSpanEq]; exact subset_spanIn _ _ hz)
  obtain ⟨s, hsT, hs0, hxs⟩ := (hL.normalizedBlowup_properties.at_pt F.var hW.1 hR₁ hSpanEq).1 ⟨hx.1, hdx.1⟩
  have hbx : normalizedBlowupChart R₁ T s ≤ x := (hL.base.spec_iff.1 hxs).2.1
  have hTs : T ⊆ span x {s} := by
    intro z hz
    rw [mem_spanIn_singleton]
    exact ⟨z / s, hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))),
      (div_mul_cancel₀ z hs0).symm⟩
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL F.var hW.1 hx.1
  have hxy' : x ∈ spec (normalizedBlowupChart y T s) := by
    refine hL.base.mid hxs (normalization_mono hL (Algebra.adjoin_mono
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 hd.1)))) ?_
    refine normalization_le_of_isNormal hL (hL.base.pt hxPt).2.1 ?_
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hxy.1 hz
    · exact hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hcx := hx.2
  have hsx : s ∈ w.R := hcy.1 (hTR hsT)
  obtain ⟨hpos, ⟨g, hg, hgv⟩, hle⟩ := idealNorm_eq_max_toFun_of_span_eq hL hW hw hR₁ hcy hT ⟨s, hsT⟩ hTR hSpanEq
  have hsle : w.v s ≤ idealNorm F.X W w := hle s (by rw [hSpanEq]; exact subset_spanIn _ _ hsT)
  have hgle : w.v g ≤ w.v s := by
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hTs hg)
    rw [w.mul a (hcx.1 ha) s hsx]
    have := toFun_le_one_of_hasCenter hcx ha
    have := w.nonneg s
    have := w.nonneg a
    nlinarith
  have hnorm : idealNorm F.X W w = w.v s := le_antisymm (by rw [hgv]; exact hgle) hsle
  exact ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, hT, hTR, hsT, hSpanEq, hTs, hxy', hnorm,
    isUnitIn_support_of_toFun_pos hsx (hnorm ▸ hpos)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
