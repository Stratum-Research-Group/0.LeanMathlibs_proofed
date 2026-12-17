import Foliation.Curves.GlobalStep.VeryGoodPointStatements
import Foliation.Curves.GlobalStep.PhiAndLocalEquations
import Foliation.Curves.GlobalStep.ModelComparisonConclusion
import Foliation.Curves.GlobalStep.LcLocusClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

def lcLocusPoints (D : Derivation k K K) (X : Model k K) : Model k K := {R | R ∈ X ∧ (1 : K) ∈ nonGoodLocusIdeal D X R}

def modelPointsOverLcLocus (D : Derivation k K K) (X W : Model k K) : Model k K :=
  {R' | R' ∈ W ∧ ∃ R ∈ lcLocusPoints D X, Dominates R' R}

theorem inLogCanonicalLocus_of_generisation {D : Derivation k K K} {X : Model k K} {R₀ OX : Subalgebra k K}
    (h1 : (1 : K) ∈ nonGoodLocusIdeal D X R₀) (hOX : OX ∈ X) (hle : R₀ ≤ OX) : InLogCanonicalLocus k D OX := by
  by_contra h
  have := (h1.2 OX hOX hle h).2
  exact this ⟨OX.one_mem, one_ne_zero, by rw [inv_one]; exact OX.one_mem⟩

theorem le_of_dominates_centre {X : Model k K} (hX : IsNormalVariety X) {R₀ OX O : Subalgebra k K}
    (hR₀ : R₀ ∈ X) (hOX : OX ∈ X) (hO : IsValuationSubalgebra O) (hR₀O : R₀ ≤ O) (hd : Dominates O OX) : R₀ ≤ OX := by
  obtain ⟨A, hA, hRA, hAX⟩ := (ChartProperties.normalVarietyProperties k).pt hX hR₀
  have hlocA := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).2
  have hAO : A ≤ O := hlocA.1.trans hR₀O
  have hOloc : IsLocalSubalgebra O := ((ChartProperties.subalgebraSpectrumProperties k).val hO).1
  obtain ⟨R'', ⟨hR''A, hdR''⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hOloc hAO
  have heq : R'' = OX := (ChartProperties.normalVarietyProperties k).dom_eq hX (hAX hR''A) hOX hOloc hdR'' hd
  subst heq
  have hAR'' : A ≤ R'' := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR''A).2.1
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocA.2 x hx
  have hbR : b ∈ R'' := hAR'' hb
  have hbU : IsUnitIn R'' b := by
    by_contra hn
    have h2 : b ∈ nonUnits O := hdR''.2 ⟨hbR, hn⟩
    exact h2.2 ⟨hdR''.1 hbR, hbu.2.1, hR₀O hbu.2.2⟩
  rw [div_eq_mul_inv]
  exact R''.mul_mem (hAR'' ha) hbU.2.2

theorem val_algebraMap_eq_zero_of_isNormalizedValuationOf {E : Subalgebra k K} {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0 := by
  intro c hc
  have h1 : algebraMap k K c ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]; exact E.algebraMap_mem c
  have h2 : algebraMap k K c⁻¹ ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]; exact E.algebraMap_mem c⁻¹
  have h3 : ν (algebraMap k K c * algebraMap k K c⁻¹) = 0 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one, AddValuation.map_one]
  rw [AddValuation.map_mul] at h3
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hne1 : ν (algebraMap k K c) ≠ ⊤ := by
    intro h; rw [h, top_add] at h3; exact WithTop.top_ne_zero h3
  have hne2 : ν (algebraMap k K c⁻¹) ≠ ⊤ := by
    intro h; rw [h, add_top] at h3; exact WithTop.top_ne_zero h3
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne1
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hne2
  rw [← ha, ← hb] at h3; rw [← ha] at h1 ⊢; rw [← hb] at h2
  have e3 : a + b = 0 := by exact_mod_cast h3
  have e1 : 0 ≤ a := by exact_mod_cast h1
  have e2 : 0 ≤ b := by exact_mod_cast h2
  have : a = 0 := by omega
  rw [this]; rfl

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem modelPointsOverLcLocus_preGood_veryGood (D : Derivation k K K) (hD : D ≠ 0) {sX : ℕ} (AX : Fin sX → Subalgebra k K)
    (hXc : IsCompleteModel k AX) (hXs : IsSmoothModel k AX) (W : Model k K)
    (hW : IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W) :
    IsPreGood D (spaceOfAffineCharts AX) W (modelPointsOverLcLocus D (spaceOfAffineCharts AX) W) ∧
      modelPointsOverLcLocus D (spaceOfAffineCharts AX) W ⊆ {y | IsVeryGood D (spaceOfAffineCharts AX) W y} ∧
      ∀ y ∈ W, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates y R₀ → InLogCanonicalLocus k D R₀ → y ∈ modelPointsOverLcLocus D (spaceOfAffineCharts AX) W := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨hXv, hpi, hZ3, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  set X := spaceOfAffineCharts AX with hXdef
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hW
  obtain ⟨J, hJ, -, hWJ, -⟩ := hW
  have hOver : LiesOver W X := by rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).2.1.1
  have hXX : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  have huX : IsOpenSubspace (lcLocusPoints D X) X := ((ChartProperties.idealSheafAxioms k).unit_open hXX hpi).1
  have hvU : IsOpenSubspace (modelPointsOverLcLocus D X W) W := ((ChartProperties.normalVarietyProperties k).preim hWv hXv hOver huX).1
  have hlc : ∀ R₀ ∈ lcLocusPoints D X, InLogCanonicalLocus k D R₀ := fun R₀ h => inLogCanonicalLocus_of_generisation h.2 h.1 le_rfl
  have hlocW : ∀ R ∈ W, IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hR
    exact ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  refine ⟨⟨hvU, 1, one_pos, fun R hR => ⟨1, one_ne_zero, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro E hE hRE ν hν OX hOX hd
    obtain ⟨-, R₀, hR₀, hdR⟩ := hR
    have hk := val_algebraMap_eq_zero_of_isNormalizedValuationOf hν
    have hR₀O : R₀ ≤ nonnegSubalgebraOfAddValuation ν hk := by
      intro x hx
      have hxE : x ∈ E := hRE (hdR.1 hx)
      show 0 ≤ ν x
      have : x ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]; exact hxE
      exact this
    have hle := le_of_dominates_centre hXv hR₀.1 hOX (mem_or_inv_mem_nonnegSubalgebraOfAddValuation ν hk) hR₀O (nonnegSubalgebraOfAddValuation_dominates ν hk hd)
    have hOXlc := inLogCanonicalLocus_of_generisation hR₀.2 hOX hle
    exact ⟨fun _ => AddValuation.map_one ν, fun h => absurd hOXlc h⟩
  · intro μ hμ R hR hc hZ
    exfalso
    obtain ⟨hRW, R₀, hR₀, hdR⟩ := hR
    obtain ⟨-, R₀', hR₀', hdR', hnl⟩ := hZ
    have heq : R₀ = R₀' := (ChartProperties.normalVarietyProperties k).dom_eq hXv hR₀.1 hR₀' (hlocW R hRW) hdR hdR'
    subst heq
    exact hnl (hlc R₀ hR₀)
  · rintro y ⟨hyW, R₀, hR₀, hd⟩
    exact ⟨hyW, R₀, hR₀.1, hd, Or.inl (hlc R₀ hR₀)⟩
  · intro y hy R₀ hR₀ hd hl
    refine ⟨hy, R₀, ⟨hR₀, ?_⟩, hd⟩
    by_contra h1
    exact ((hZ3 R₀ hR₀).2 h1) hl

end

end Foliation.Curves.GlobalStep
