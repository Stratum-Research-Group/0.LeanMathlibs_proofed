import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoherenceOfTaylorCoefficientIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermsOfNormalizedBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_normalizedBlowupChart_eq_normalization_adjoin {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (C : LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → k × (Fin C.r → ℤ))
    (haf : ∀ t ∈ T0, af t ∈ C.monoid ∧ (af t).1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm C.e (af t))) :
    ∃ (q : ℕ → k × (Fin C.r → ℤ)) (n : ℕ), (∀ i, q i ∈ C.monoid ∧ (q i).1 ≠ 0) ∧ normalizedBlowupChart R T0 s =
      GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪
        (fun i => monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2)) '' Set.Iic n)) :=
  NormalizedBlowupCharts.chart_eq_normalization_adjoin_monomialTerm C hf hs af haf

theorem dominates_trans {A B C : Subalgebra vk.integer K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R1 R2 S : Subalgebra vk.integer K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pullback_eq_span_of_dominates (hB : SpecLocalizationProperties vk) {W V : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : V ⊆ W) {R S : Subalgebra vk.integer K}
    (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R) (J : IdealSheaf vk K) : pullback V J S = span S (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_isSeparatedVariety hB hW (hVW h1) (hVW hR) hS d1 hd] at hf
  · intro hf; exact ⟨R, hR, hd, hf⟩

theorem isSeparatedVariety_spec (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) : IsSeparatedVariety (spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO d1 d2
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  have hAO : A ≤ O := (hB.spec_iff.1 hR).2.1.trans d1.1
  obtain ⟨R0, -, huniq⟩ := hB.centre hOl hAO
  exact (huniq R ⟨hR, d1⟩).trans (huniq R' ⟨hR', d2⟩).symm

end TaylorCoefficientIdeals

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasLogCoordinates_and_isLogDerivativeClosure_normalizedBlowup (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtension : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hChartPointTaylorReparam : LogBlowupChartPointTaylorReparam vk) {π I : IdealSheaf vk K} {W V : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : V ⊆ W)
    (hVo : ∀ R ∈ V, ∃ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) (hH : ∀ R ∈ V, HasTaylorMap π R)
    (hπsub : ∀ R, π R ⊆ R) (hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Dominates S R → π S = span S (π R))
    {m : IdealSheaf vk K} (hm : IsCoherentIdealSheaf V m) (hmono : ∀ R ∈ V, IsMonomialIdeal π m R) {S : Subalgebra vk.integer K} (hS : S ∈ normalizedBlowup V m) :
    HasLogCoordinates π S ∧ IsLogDerivativeClosure π (pullback V I) (pullback V (taylorCoeffIdeal π I)) S := by
  obtain ⟨R, hRV, jj, hjj, hjj0, A, hAe, hSA', hdom⟩ := hS
  subst hAe
  obtain ⟨chart, hA0, hRA0, hA0V⟩ := hVo R hRV
  have hvar := isSeparatedVariety_spec hB hA0
  have hmI : IsCoherentIdealSheaf (spec chart) m := fun A hA hAs => hm A hA (hAs.trans hA0V)
  have hS' : S ∈ normalizedBlowup (spec chart) m := ⟨R, hRA0, jj, hjj, hjj0, _, rfl, hSA', hdom⟩
  have hptR : IsPoint R := ⟨chart, hA0, hRA0⟩
  have hfin : ∃ T' : Set K, T'.Finite ∧ span R T' = span R (m R ∩ monomials π R) := by
    obtain ⟨S0, hS0f, -, -, hS0⟩ := hm chart hA0 hA0V
    exact ⟨S0, hS0f, (hS0 R hRA0).symm.trans (hmono R hRV)⟩
  obtain ⟨T0, hT0sub, hT0f, hT0⟩ := hB.fin_span hfin
    (show m R ∩ monomials π R ⊆ R from fun x hx => hx.2.1)
  have hmR : m R = span R T0 := by rw [hT0]; exact hmono R hRV
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt (R' := S) hvar hmI hRA0 hmR).1 ⟨hS', hdom.1⟩
  have hptS : IsPoint S := ModelProperties.isPoint_of_isSeparatedVariety (hN.var hvar hmI).1 hS'
  have hSl : IsLocalSubalgebra S := (hB.pt hptS).1
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoeffIdeal_eq_coeffSpan (I := I) (hH R hRV)
  have hmf : ∀ t ∈ T0, ∃ a ∈ c.monoid, a.1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm c.e a) := fun t ht => hMonomialEqUnitMulTerm K π R hptR c t (hT0sub ht).2
  classical
  let af : K → k × (Fin c.r → ℤ) := fun t => if h : ∃ a ∈ c.monoid, a.1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm c.e a) then h.choose else (1, 0)
  have haf : ∀ t ∈ T0, af t ∈ c.monoid ∧ (af t).1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm c.e (af t)) := fun t ht => by
    simp only [af, dif_pos (hmf t ht)]; exact (hmf t ht).choose_spec
  obtain ⟨q, n, hq, hblc⟩ := exists_normalizedBlowupChart_eq_normalization_adjoin c hT0f hsT af haf
  rw [hblc] at hSs
  have hπS := hpull R S hRV hSl hdom
  obtain ⟨C', hrel⟩ := hChartPointTaylorReparam K π R S hptR hptS (hπsub R)
    (fun f hf => by rw [hπS]; exact Submodule.subset_span hf) (by rw [hπS]) c q n hq hSs
  refine ⟨⟨C'⟩, ?_⟩
  obtain ⟨τ', hT'⟩ := exists_isIntegralTaylorMap hTP hptS C'
  obtain ⟨cc, hcc, hf⟩ := hrel τ τ' ⟨hT.1, hT.2.1⟩ ⟨hT'.1, hT'.2.1⟩
  refine ⟨C', τ', hT'.1, hT'.2.1, ?_⟩
  rw [pullback_eq_span_of_dominates hB hW hVW hRV hSl hdom, pullback_eq_span_of_dominates hB hW hVW hRV hSl hdom, he]
  show span S (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R τ (I R)) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S τ' (span S (I R))
  rw [(hSA.coeffSpan_spanIn τ' (R := S) hT'.2.2 le_rfl).1, ← coeffSpan_eq_of_isReparametrization hSA hPowerSeriesExtension hcc hf]
  unfold Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan
  exact span_span_of_le hdom.1 _

end TaylorCoefficientIdeals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
