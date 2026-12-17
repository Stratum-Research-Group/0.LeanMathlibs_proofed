import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteHomogeneousChartCovers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_idem (R : Subalgebra vk.integer K) (S : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_eq]

section
variable {V : ModelSpace vk K} {J : IdealSheaf vk K}

theorem isCoherentIdealSheaf_extendFrom_of_fg (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) (W : ModelSpace vk K)
    (hfg : ∀ A : Subalgebra vk.integer K, IsAffineChart A → spec A ⊆ W →
      ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A)) :
    IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) := by
  intro A hA hAW
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_affineChart_cover hB hVr hV hA
  obtain ⟨g0, hg0A, hg0ne, hg0Q⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t ∈ J R') (fun t => t ≠ 0)
    (fun B t u hu hQ R' hR' hR'V hle => idealSheaf_mul_mem hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    one_ne_zero (fun t u => mul_ne_zero) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, ⟨x, hxS, hx0⟩, hS⟩ := hJ B hBc hBV
      obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hA.2.1 x
      have e : a = b * x := by
        rw [hxab, div_eq_mul_inv, mul_comm a b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
      refine ⟨a, ha, e ▸ mul_ne_zero hb0 hx0, fun R' hR' _ _ => ?_⟩
      rw [hS R' hR', e]
      exact (Submodule.span R' S).smul_mem ⟨b, le_of_mem_spec hR' (hAB hb)⟩ (subset_span hxS))
  have hg0I : g0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A := ⟨hg0A, fun R' hR' hle => by
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    exact hg0Q B hBs R' hR'B hR' hle⟩
  obtain ⟨T, hTSubsetIdeal, hTf, hTspan⟩ := hB.fin_span (hfg A hA hAW) (fun x (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) => hx.1)
  refine ⟨insert g0 T, hTf.insert g0, Set.insert_subset_iff.2 ⟨hg0A, fun x hx => (hTSubsetIdeal hx).1⟩,
    ⟨g0, Set.mem_insert _ _, hg0ne⟩, fun R hR => ?_⟩
  refine extendFrom_eq_span hVr hV hJ (le_of_mem_spec hR) (Set.insert_subset_iff.2 ⟨hg0I, hTSubsetIdeal⟩) (extendFrom_subset_span_of_mem_spec hB hVr hV hJ hA hR)
    (fun x hx => ?_)
  have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by rw [hTspan]; exact subset_span hx
  exact span_mono (Set.subset_insert _ _) (span_mono_of_le (le_of_mem_spec hR) T h1)

theorem extendFrom_eq_of_mem (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R} (hR : R ∈ V) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R = J R := by
  ext f
  constructor
  · exact fun hf => hf.2 R hR le_rfl
  · intro hf
    refine ⟨idealSheaf_subset hVr hV hJ hR hf, fun R' hR' hle => ?_⟩
    obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_affineChart_idealSheaf_eq_span hVr hV hJ hR
    have hR'A := hB.trans hRA ((hVr.gen hV hR).2 ⟨hR', hle⟩)
    rw [hS R hRA] at hf; rw [hS R' hR'A]; exact span_mono_of_le hle S hf

theorem exists_pow_mem_extendFrom_of_isCosupportedIn (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {W : ModelSpace vk K} {π : IdealSheaf vk K}
    (hcos : IsCosupportedIn V J (pullback W π)) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) {Sπ : Set K}
    (hSπ : ∀ R ∈ spec A, π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R Sπ) {g : K} (hg : g ∈ Sπ) (hgA : g ∈ A) :
    ∃ N : ℕ, g ^ N ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A := by
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_affineChart_cover hB hVr hV hA
  obtain ⟨t, -, ⟨N, rfl⟩, htQ⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t ∈ J R') (fun t => ∃ n : ℕ, t = g ^ n)
    (fun B t u hu hQ R' hR' hR'V hle => idealSheaf_mul_mem hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    ⟨0, (pow_zero g).symm⟩ (fun t u ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by rw [hn, hm, pow_add]⟩) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, -, hS⟩ := hJ B hBc hBV
      have hgB : g ∈ B := hAB hgA
      let c : Ideal B :=
        { carrier := {x | ∃ n : ℕ, (x : K) * g ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S}
          add_mem' := fun {a b} ⟨n, hn⟩ ⟨m, hm⟩ => by
            refine ⟨n + m, ?_⟩
            have e : ((a + b : B) : K) * g ^ (n + m) = g ^ m * ((a : K) * g ^ n) + g ^ n * ((b : K) * g ^ m) := by
              push_cast; ring
            rw [e]
            exact (Submodule.span B S).add_mem ((Submodule.span B S).smul_mem ⟨g ^ m, pow_mem hgB m⟩ hn)
              ((Submodule.span B S).smul_mem ⟨g ^ n, pow_mem hgB n⟩ hm)
          zero_mem' := ⟨0, by
            show ((0 : B) : K) * g ^ 0 ∈ Submodule.span B S
            rw [ZeroMemClass.coe_zero, zero_mul]; exact (Submodule.span B S).zero_mem⟩
          smul_mem' := fun c x ⟨n, hn⟩ => ⟨n, by
            show ((c * x : B) : K) * g ^ n ∈ Submodule.span B S
            rw [Subalgebra.coe_mul, mul_assoc]; exact (Submodule.span B S).smul_mem c hn⟩ }
      have htop : c = ⊤ := by
        by_contra hne
        obtain ⟨q, hq, hcq⟩ := Ideal.exists_le_maximal c hne
        have hR'' : localizationAt B q ∈ spec B := ⟨q, hq.isPrime, rfl⟩
        have hloc := hB.spec_iff.1 hR''
        obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre hloc.1 (hAB.trans hloc.2.1)
        have hgp : g ∈ pullback W π (localizationAt B q) :=
          subset_span ⟨R0, hAW hR0, hdom, by rw [hSπ R0 hR0]; exact subset_span hg⟩
        obtain ⟨-, n, hn⟩ := hcos _ (hBV hR'') hgp
        rw [hS _ hR'', span_idem] at hn
        obtain ⟨y, hy, hyu, hyn⟩ := (hB.span_loc hloc.2).1 hn
        have hyc : (⟨y, hy⟩ : B) ∈ c := ⟨n, hyn⟩
        exact not_isUnitIn_localizationAt_of_mem hq.isPrime (hcq hyc) hyu
      have h1 : (1 : B) ∈ c := by rw [htop]; exact Submodule.mem_top
      obtain ⟨n, hn⟩ := h1
      refine ⟨g ^ n, pow_mem hgA n, ⟨n, rfl⟩, fun R' hR' _ _ => ?_⟩
      rw [OneMemClass.coe_one, one_mul] at hn
      rw [hS R' hR']; exact span_mono_of_le (le_of_mem_spec hR') S hn)
  refine ⟨N, pow_mem hgA N, fun R' hR' hle => ?_⟩
  obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
  exact htQ B hBs R' hR'B hR' hle
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
