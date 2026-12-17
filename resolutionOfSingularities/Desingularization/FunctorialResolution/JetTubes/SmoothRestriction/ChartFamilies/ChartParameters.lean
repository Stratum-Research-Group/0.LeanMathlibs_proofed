import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.ChartFamilies.DoubleBlowups
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace ChartFamilies

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

def SupNormEqOnPoints (P : Subalgebra k L) {T' : L} (hT : T' ∈ P) (G : Set L) {δ : L} (hδ : δ ∈ P) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P ⟨T', hT⟩,
    supNorm y (Ideal.span {p : P | (p : L) ∈ G} : Set P) = supNorm y (Ideal.span {(⟨δ, hδ⟩ : P)} : Set P)

def chartParameter (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (i : D.ChartIndex) (dE : L) : L :=
  dE / Ψ (D.fittingGenerator i.1 i.2.1) * (Ψ S.tCoordinate ^ S.M * dE / Ψ (D.mixedGenerator i.1 i.2.2))

variable [Desingularization.PerfectBaseField k]

private theorem chartParameters_ne_zero_of_pow_mem_span {P : Subalgebra k L} {T δ : L} (hT : T ∈ P) (hδ : δ ∈ P)
    (hT0 : T ≠ 0) (h : ∃ n : ℕ, (⟨T, hT⟩ : P) ^ n ∈ Ideal.span {(⟨δ, hδ⟩ : P)}) : δ ≠ 0 := by
  intro h0
  subst h0
  obtain ⟨n, hn⟩ := h
  have hz : (⟨(0 : L), hδ⟩ : P) = 0 := rfl
  rw [hz, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at hn
  have hv := congrArg Subtype.val hn
  simp only [SubmonoidClass.mk_pow, ZeroMemClass.coe_zero] at hv
  exact hT0 (pow_eq_zero_iff'.1 hv).1

theorem generators_mem_chartSubalgebra {D : S.PatchAtlas} (hG : D.IsAdmissible) (i : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] L) {X' : Subalgebra k L}
    (hFG : X'.FG) (hX' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField X') {E : Type u} [CommRing E] (ee : E →+* L) (hEX : ∀ e, ee e ∈ X')
    (dE : E) (hdE : ee dE ≠ 0) (II Jac NNN : Set E) (hdJ : dE ∈ Jac)
    (hTP : Ψ S.tCoordinate ∈ chartSubalgebra D Ψ X' i)
    (hI : SupNormEqOnPoints (chartSubalgebra D Ψ X' i) hTP (insert (Ψ S.tCoordinate ^ S.innerBound) (ee '' II)) (pow_mem hTP S.innerBound))
    (hj₀ : Ψ (D.fittingGenerator i.1 i.2.1) ∈ chartSubalgebra D Ψ X' i) (hn₀ : Ψ (D.mixedGenerator i.1 i.2.2) ∈ chartSubalgebra D Ψ X' i)
    (hJ : SupNormEqOnPoints (chartSubalgebra D Ψ X' i) hTP (ee '' Jac) hj₀)
    (hN : SupNormEqOnPoints (chartSubalgebra D Ψ X' i) hTP (ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac)) hn₀)
    (hJT : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ n ∈
      Ideal.span {p : chartSubalgebra D Ψ X' i | (p : L) ∈ ee '' Jac})
    (hNT : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ n ∈
      Ideal.span {p : chartSubalgebra D Ψ X' i | (p : L) ∈ ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac)})
    (hj₀T : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ n ∈ Ideal.span {(⟨_, hj₀⟩ : chartSubalgebra D Ψ X' i)})
    (hn₀T : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ n ∈ Ideal.span {(⟨_, hn₀⟩ : chartSubalgebra D Ψ X' i)}) :
    chartParameter D Ψ i (ee dE) ∈ chartSubalgebra D Ψ X' i ∧ chartParameter D Ψ i (ee dE) ≠ 0 ∧
      (∀ x ∈ II, ee x / Ψ S.tCoordinate ^ S.innerBound ∈ chartSubalgebra D Ψ X' i) ∧
      (∀ x ∈ Jac, ee x / ee dE ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) (chartParameter D Ψ i (ee dE))) ∧
      (∀ x ∈ NNN, ee x / (Ψ S.tCoordinate ^ S.M * ee dE) ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) (chartParameter D Ψ i (ee dE))) := by
  classical
  have hP := chartSubalgebra_isChart hG i Ψ hFG hX'
  have hXP : X' ≤ chartSubalgebra D Ψ X' i := le_chartSubalgebra D Ψ X' i
  have hT0 : Ψ S.tCoordinate ≠ 0 := by
    intro h
    exact S.parameter_ne_zero ((map_eq_zero_iff Ψ Ψ.toRingHom.injective).1 h)
  have hEP : ∀ e, ee e ∈ chartSubalgebra D Ψ X' i := fun e => hXP (hEX e)
  have hf0 := chartParameters_ne_zero_of_pow_mem_span hTP hj₀ hT0 hj₀T
  have hn0 := chartParameters_ne_zero_of_pow_mem_span hTP hn₀ hT0 hn₀T
  have hJsub : ee '' Jac ⊆ chartSubalgebra D Ψ X' i := by
    rintro _ ⟨e, -, rfl⟩
    exact hEP e
  have hJdiv := div_mem_of_supNorm_eq hP hTP hT0 hJsub hj₀ hJT hj₀T hJ
  have hNsub : ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac) ⊆ chartSubalgebra D Ψ X' i := by
    rintro _ (⟨e, -, rfl⟩ | ⟨_, ⟨e, -, rfl⟩, rfl⟩)
    · exact hEP e
    · exact mul_mem (pow_mem hTP _) (hEP e)
  have hNdiv := div_mem_of_supNorm_eq hP hTP hT0 hNsub hn₀ hNT hn₀T hN
  have hIsub : insert (Ψ S.tCoordinate ^ S.innerBound) (ee '' II) ⊆ chartSubalgebra D Ψ X' i := by
    rintro _ (rfl | ⟨e, -, rfl⟩)
    · exact pow_mem hTP _
    · exact hEP e
  have hIa : ∃ m : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ m ∈
      Ideal.span {p : chartSubalgebra D Ψ X' i | (p : L) ∈ insert (Ψ S.tCoordinate ^ S.innerBound) (ee '' II)} :=
    ⟨S.innerBound, Ideal.subset_span (by simp)⟩
  have hIb : ∃ m : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : chartSubalgebra D Ψ X' i) ^ m ∈
      Ideal.span {(⟨Ψ S.tCoordinate ^ S.innerBound, pow_mem hTP S.innerBound⟩ : chartSubalgebra D Ψ X' i)} :=
    ⟨S.innerBound, Ideal.subset_span (by rw [Set.mem_singleton_iff]; ext; simp)⟩
  have hIdiv := div_mem_of_supNorm_eq hP hTP hT0 hIsub (pow_mem hTP S.innerBound) hIa hIb hI
  have hc : chartParameter D Ψ i (ee dE) = ee dE / Ψ (D.fittingGenerator i.1 i.2.1) *
      (Ψ S.tCoordinate ^ S.M * ee dE / Ψ (D.mixedGenerator i.1 i.2.2)) := rfl
  have hdJ' : ee dE ∈ ee '' Jac := ⟨dE, hdJ, rfl⟩
  have h1 : ee dE / Ψ (D.fittingGenerator i.1 i.2.1) ∈ chartSubalgebra D Ψ X' i := hJdiv _ hdJ'
  have h2 : Ψ S.tCoordinate ^ S.M * ee dE / Ψ (D.mixedGenerator i.1 i.2.2) ∈ chartSubalgebra D Ψ X' i :=
    hNdiv _ (Or.inr ⟨_, hdJ', rfl⟩)
  have hc0 : chartParameter D Ψ i (ee dE) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (div_ne_zero hdE hf0) (div_ne_zero (mul_ne_zero (pow_ne_zero _ hT0) hdE) hn0)
  have hPa : ∀ y ∈ chartSubalgebra D Ψ X' i,
      y ∈ away (chartSubalgebra D Ψ X' i) (chartParameter D Ψ i (ee dE)) := by
    intro y hy
    unfold away
    exact Algebra.subset_adjoin (Set.mem_union_left _ hy)
  have hca : (chartParameter D Ψ i (ee dE))⁻¹ ∈ away (chartSubalgebra D Ψ X' i) (chartParameter D Ψ i (ee dE)) := by
    unfold away
    exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  refine ⟨?_, hc0, ?_, ?_, ?_⟩
  · rw [hc]
    exact mul_mem h1 h2
  · intro x hx
    exact hIdiv _ (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  · intro x hx
    have hx1 : ee x / Ψ (D.fittingGenerator i.1 i.2.1) ∈ chartSubalgebra D Ψ X' i := hJdiv _ ⟨x, hx, rfl⟩
    have heq : ee x / ee dE = ee x / Ψ (D.fittingGenerator i.1 i.2.1) *
        (Ψ S.tCoordinate ^ S.M * ee dE / Ψ (D.mixedGenerator i.1 i.2.2)) * (chartParameter D Ψ i (ee dE))⁻¹ := by
      rw [hc]
      have hTM : Ψ S.tCoordinate ^ S.M ≠ 0 := pow_ne_zero _ hT0
      field_simp
    rw [heq]
    exact mul_mem (mul_mem (hPa _ hx1) (hPa _ h2)) hca
  · intro x hx
    have hx1 : ee x / Ψ (D.mixedGenerator i.1 i.2.2) ∈ chartSubalgebra D Ψ X' i := hNdiv _ (Or.inl ⟨x, hx, rfl⟩)
    have heq : ee x / (Ψ S.tCoordinate ^ S.M * ee dE) = ee x / Ψ (D.mixedGenerator i.1 i.2.2) *
        (ee dE / Ψ (D.fittingGenerator i.1 i.2.1)) * (chartParameter D Ψ i (ee dE))⁻¹ := by
      rw [hc]
      have hTM : Ψ S.tCoordinate ^ S.M ≠ 0 := pow_ne_zero _ hT0
      field_simp
    rw [heq]
    exact mul_mem (mul_mem (hPa _ hx1) (hPa _ h1)) hca

end ChartFamilies

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction
