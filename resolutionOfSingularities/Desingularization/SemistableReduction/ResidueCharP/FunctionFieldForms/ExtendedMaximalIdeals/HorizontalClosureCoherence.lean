import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalPrimeSpan
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem span_mono_subalgebra {A R : Subalgebra g.vE.integer K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ span A T) :
    x ∈ span R T := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R) hy

private theorem mul_mem_span_of_mem_left {R : Subalgebra g.vE.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

theorem isUnitIn_uniformizer_of_exists_valuation_eq (ξ : Subalgebra g.vE.integer K)
    (h : ∃ c : g.Eb, ((g.vE c : NNReal) : ℝ) = Real.exp (-1) ∧ IsUnitIn ξ (algebraMap g.Eb K c)) :
    IsUnitIn ξ (algebraMap g.Eb K g.π) := by
  obtain ⟨c, hc, hU⟩ := h
  have hv : g.vE c = g.vE g.π := NNReal.coe_injective (hc.trans g.nrm.symm)
  have hπ0 : g.vE g.π ≠ 0 := (Valuation.ne_zero_iff _).mpr g.π_ne
  have hu : g.vE (c / g.π) ≤ 1 := by rw [map_div₀, hv, div_self hπ0]
  refine ⟨algebraMap_valuedField_mem_subalgebra_of_valuation_le_one ξ g.π_lt.le, (map_ne_zero _).mpr g.π_ne, ?_⟩
  have hc0 : c ≠ 0 := fun h0 => hU.2.1 (by rw [h0, map_zero])
  have he : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K (c / g.π) * (algebraMap g.Eb K c)⁻¹ := by
    rw [← map_inv₀, ← map_inv₀, ← map_mul]
    congr 1
    field_simp
  rw [he]
  exact ξ.mul_mem (algebraMap_valuedField_mem_subalgebra_of_valuation_le_one ξ hu) hU.2.2

theorem localizationAt_le_of_le {A : Subalgebra g.vE.integer K} {p q : Ideal A} (h : p ≤ q) : localizationAt A q ≤ localizationAt A p := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact mem_localizationAt_of_mem_rankOneBase p hx
  · exact inv_mem_localizationAt_rankOneBase (fun hbp => hb (h hbp))

theorem isCoherentIdealSheaf_closureIdeal_of_isUnitIn (W : ModelSpace g.vE K) (ξ : Subalgebra g.vE.integer K) (hW : IsSeparatedVariety W) (hξ : ξ ∈ W) (hne : ξ ≠ ⊤)
    (hc : ∃ c : g.Eb, ((g.vE c : NNReal) : ℝ) = Real.exp (-1) ∧ IsUnitIn ξ (algebraMap g.Eb K c)) : IsCoherentIdealSheaf W (closureIdeal ξ) := by
  intro A hA hsub
  by_cases hle : A ≤ ξ
  · have hξA : ξ ∈ spec A := (NormalizedBlowupCharts.varietyProperties_rankOneBase g).chart_mem hW hsub hξ hle
    obtain ⟨p, hp, hmem, hξeq, -⟩ := (NormalizedBlowupCharts.specLocalization_rankOneBase g).atPrime hle hξA
    have hπ := isUnitIn_uniformizer_of_exists_valuation_eq ξ hc
    obtain ⟨T, hTf, hTp, hT⟩ := exists_finite_span_eq_prime_of_isUnitIn_uniformizer A hA.1 hA.2.1 p hp (hξeq ▸ hπ)
    have hTA : T ⊆ A := fun x hx => (hTp hx).1
    have hpT : ∀ a : A, a ∈ p → (a : K) ∈ span A T := fun a ha => by
      rw [← hT]; exact ⟨a.2, ha⟩
    have hNadd : ∀ x y : K, x ∈ nonunitsIn ξ → y ∈ nonunitsIn ξ → x + y ∈ nonunitsIn ξ := by
      intro x y hx hy
      rw [hξeq] at hx hy ⊢
      exact add_mem_nonunitsIn_localizationAt_rankOneBase hp hx hy
    refine ⟨T, hTf, hTA, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hne
      have hp0 : ∀ a : A, a ∈ p → (a : K) = 0 := by
        intro a ha
        have hin := hpT a ha
        have hle0 : Submodule.span A T ≤ ⊥ := Submodule.span_le.mpr (fun t ht => by
          rw [hall t ht]; exact Submodule.zero_mem _)
        exact (Submodule.mem_bot A).mp (hle0 hin)
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      have hbp : (⟨b, hb⟩ : A) ∉ p := fun h => hb0 (hp0 _ h)
      have hbi : b⁻¹ ∈ ξ := by rw [hξeq]; exact inv_mem_localizationAt_rankOneBase hbp
      rw [div_eq_mul_inv]
      exact ξ.mul_mem (hle ha) hbi
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ localizationAt A q := fun x hx => mem_localizationAt_of_mem_rankOneBase q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, hx⟩
        by_cases hRξ : localizationAt A q ≤ ξ
        · obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hq hxR
          have haN : (a : K) ∈ nonunitsIn ξ := by
            rw [← hab, mul_comm]; exact mul_mem_nonunitsIn_of_left_mem_of_right_mem_nonunitsIn ξ (hle b.2) (hx hRξ)
          have hap : a ∈ p := (hmem a).mpr haN.2
          have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
            have hb' : b = 0 := Subtype.ext h0
            rw [hb']; exact q.zero_mem)
          have hxe : x = (b : K)⁻¹ * a := by rw [← hab, mul_comm x, inv_mul_cancel_left₀ hb0]
          rw [hxe]
          exact mul_mem_span_of_mem_left (inv_mem_localizationAt_rankOneBase hb) (span_mono_subalgebra hAR T (hpT a hap))
        · have hex : ∃ t : A, t ∈ p ∧ t ∉ q := by
            by_contra hno
            push Not at hno
            exact hRξ (hξeq ▸ localizationAt_le_of_le hno)
          obtain ⟨t, htp, htq⟩ := hex
          have ht0 : (t : K) ≠ 0 := fun h0 => htq (by
            have ht' : t = 0 := Subtype.ext h0
            rw [ht']; exact q.zero_mem)
          have hxe : x = (x * (t : K)⁻¹) * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
          rw [hxe]
          exact mul_mem_span_of_mem_left ((localizationAt A q).mul_mem hxR (inv_mem_localizationAt_rankOneBase htq)) (span_mono_subalgebra hAR T (hpT t htp))
      · intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ⟨hAR (hTA hx), fun _ => ⟨hle (hTA hx), ?_⟩⟩
          exact (hmem ⟨x, hTA hx⟩).mp (hTp hx).2
        | zero => exact ⟨zero_mem _, fun _ => ⟨zero_mem _, fun h => h.2.1 rfl⟩⟩
        | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun h => hNadd x y (hx.2 h) (hy.2 h)⟩
        | smul r x _ hx => exact ⟨mul_mem r.2 hx.1, fun h => mul_mem_nonunitsIn_of_left_mem_of_right_mem_nonunitsIn ξ (h r.2) (hx.2 h)⟩
  · refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, ?_⟩
    · rintro _ rfl; exact A.one_mem
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ localizationAt A q := fun x hx => mem_localizationAt_of_mem_rankOneBase q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, -⟩
        have hx1 : x = x * 1 := (mul_one x).symm
        rw [hx1]
        exact mul_mem_span_of_mem_left hxR (Submodule.subset_span rfl)
      · intro x hx
        refine ⟨?_, fun h => absurd (hAR.trans h) hle⟩
        induction hx using Submodule.span_induction with
        | mem x hx => rw [hx]; exact one_mem _
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul r x _ hx => exact mul_mem r.2 hx

end
end Desingularization.SemistableReduction.LevelIdeals
