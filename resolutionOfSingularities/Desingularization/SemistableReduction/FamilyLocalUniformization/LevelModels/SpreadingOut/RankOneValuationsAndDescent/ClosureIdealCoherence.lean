import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PrimeFiniteSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem mem_span_of_le {A R : Subalgebra g.vE.integer K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R) hx

private theorem mul_mem_span {R : Subalgebra g.vE.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) :
    r * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

theorem isUnitIn_uniformizer_of_exists_valuation_eq_exp_neg_one (ξ : Subalgebra g.vE.integer K)
    (h : ∃ c : g.Eb, ((g.vE c : NNReal) : ℝ) = Real.exp (-1) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap g.Eb K c)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap g.Eb K g.π) := by
  obtain ⟨c, hc, hU⟩ := h
  have hv : g.vE c = g.vE g.π := NNReal.coe_injective (hc.trans g.nrm.symm)
  have hπ0 : g.vE g.π ≠ 0 := (Valuation.ne_zero_iff _).mpr g.π_ne
  have hu : g.vE (c / g.π) ≤ 1 := by rw [map_div₀, hv, div_self hπ0]
  refine ⟨Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one ξ g.π_lt.le, (map_ne_zero _).mpr g.π_ne, ?_⟩
  have hc0 : c ≠ 0 := fun h0 => hU.2.1 (by rw [h0, map_zero])
  have he : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K (c / g.π) * (algebraMap g.Eb K c)⁻¹ := by
    rw [← map_inv₀, ← map_inv₀, ← map_mul]
    congr 1
    field_simp
  rw [he]
  exact ξ.mul_mem (Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one ξ hu) hU.2.2

theorem localizationAt_le_localizationAt_of_le {A : Subalgebra g.vE.integer K} {p q : Ideal A} (h : p ≤ q) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p hx
  · exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal (fun hbp => hb (h hbp))

theorem isCoherentIdealSheaf_closureIdeal_of_isUnitIn (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (ξ : Subalgebra g.vE.integer K) (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) (hξ : ξ ∈ W) (hne : ξ ≠ ⊤)
    (hc : ∃ c : g.Eb, ((g.vE c : NNReal) : ℝ) = Real.exp (-1) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap g.Eb K c)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) := by
  intro A hA hsub
  by_cases hle : A ≤ ξ
  · have hξA : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g).chart_mem hW hsub hξ hle
    obtain ⟨p, hp, hmem, hξeq, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).atPrime hle hξA
    have hπ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_uniformizer_of_exists_valuation_eq_exp_neg_one ξ hc
    obtain ⟨T, hTf, hTp, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finite_span_eq_prime_of_isUnitIn_localizationAt A hA.1 hA.2.1 p hp (hξeq ▸ hπ)
    have hTA : T ⊆ A := fun x hx => (hTp hx).1
    have hpT : ∀ a : A, a ∈ p → (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := fun a ha => by
      rw [← hT]; exact ⟨a.2, ha⟩
    have hNadd : ∀ x y : K, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ → x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
      intro x y hx hy
      rw [hξeq] at hx hy ⊢
      exact Desingularization.SemistableReduction.LevelSubrings.add_mem_nonunitsIn_localizationAt hp hx hy
    refine ⟨T, hTf, hTA, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hne
      have hp0 : ∀ a : A, a ∈ p → (a : K) = 0 := by
        intro a ha
        have := hpT a ha
        have hle0 : Submodule.span A T ≤ ⊥ := Submodule.span_le.mpr (fun t ht => by
          rw [hall t ht]; exact Submodule.zero_mem _)
        exact (Submodule.mem_bot A).mp (hle0 this)
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      have hbp : (⟨b, hb⟩ : A) ∉ p := fun h => hb0 (hp0 _ h)
      have hbi : b⁻¹ ∈ ξ := by rw [hξeq]; exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hbp
      rw [div_eq_mul_inv]
      exact ξ.mul_mem (hle ha) hbi
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, hx⟩
        by_cases hRξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q ≤ ξ
        · obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hq hxR
          have haN : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
            rw [← hab, mul_comm]; exact Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn ξ (hle b.2) (hx hRξ)
          have hap : a ∈ p := (hmem a).mpr haN.2
          have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
            have : b = 0 := Subtype.ext h0
            rw [this]; exact q.zero_mem)
          have hxe : x = (b : K)⁻¹ * a := by rw [← hab, mul_comm x, inv_mul_cancel_left₀ hb0]
          rw [hxe]
          exact mul_mem_span (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hb) (mem_span_of_le hAR T (hpT a hap))
        · have : ∃ t : A, t ∈ p ∧ t ∉ q := by
            by_contra hno
            push Not at hno
            exact hRξ (hξeq ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.localizationAt_le_localizationAt_of_le hno)
          obtain ⟨t, htp, htq⟩ := this
          have ht0 : (t : K) ≠ 0 := fun h0 => htq (by
            have : t = 0 := Subtype.ext h0
            rw [this]; exact q.zero_mem)
          have hxe : x = (x * (t : K)⁻¹) * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
          rw [hxe]
          exact mul_mem_span ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem hxR (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal htq)) (mem_span_of_le hAR T (hpT t htp))
      · intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ⟨hAR (hTA hx), fun _ => ⟨hle (hTA hx), ?_⟩⟩
          exact (hmem ⟨x, hTA hx⟩).mp (hTp hx).2
        | zero => exact ⟨zero_mem _, fun _ => ⟨zero_mem _, fun h => h.2.1 rfl⟩⟩
        | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun h => hNadd x y (hx.2 h) (hy.2 h)⟩
        | smul r x _ hx => exact ⟨mul_mem r.2 hx.1, fun h => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn ξ (h r.2) (hx.2 h)⟩
  · refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, ?_⟩
    · rintro _ rfl; exact A.one_mem
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, -⟩
        have : x = x * 1 := (mul_one x).symm
        rw [this]
        exact mul_mem_span hxR (Submodule.subset_span rfl)
      · intro x hx
        refine ⟨?_, fun h => absurd (hAR.trans h) hle⟩
        induction hx using Submodule.span_induction with
        | mem x hx => rw [hx]; exact one_mem _
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul r x _ hx => exact mul_mem r.2 hx

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
