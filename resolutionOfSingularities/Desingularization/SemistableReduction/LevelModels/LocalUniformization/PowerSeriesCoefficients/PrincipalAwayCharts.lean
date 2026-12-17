import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureIdealPow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_union_eq_of_subset {R : Subalgebra vk.integer K} {X Y : Set K} (hXY : X ⊆ Y) (hY : span R Y = Y) :
    span R (X ∪ Y) = Y := by
  rw [Set.union_eq_self_of_subset_left hXY, hY]

theorem setOf_exists_mul_eq_mul (R : Subalgebra vk.integer K) (X Y : Set K) :
    {x | ∃ p ∈ X, ∃ q ∈ Y, x = p * q} = X * Y := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

theorem exists_away_principal_of_eq_span_singleton (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {D0 : Subalgebra vk.integer K}
    (hD0 : GlobalPrincipalization.IsAffineChart D0) (hD0W : spec D0 ⊆ W) {R : Subalgebra vk.integer K} (hR : R ∈ spec D0) {x : K}
    (hx : J R = span R {x}) (hx0 : x ≠ 0) :
    ∃ φ ∈ D0, IsUnitIn R φ ∧ ∃ t, t ≠ 0 ∧ ∀ R' ∈ spec (away D0 φ), J R' = span R' {t} := by
  obtain ⟨S, hSf, hSD, -, hSg⟩ := hJ D0 hD0 hD0W
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hR).1
  have h1 : span R S = span R {x} := by rw [← hSg R hR, hx]
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hRl hx0 h1
  have hT : (fun s => s / t) '' S ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ span R {t} := by rw [← hSt]; exact subset_span _ _ hs
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 this
    field_simp
    exact hr
  obtain ⟨φ, hφ, hφu, hTφ⟩ := hB.spread hR (hSf.image _) hT
  refine ⟨φ, hφ, hφu, t, ht0, fun R' hR' => ?_⟩
  have hspec := (hB.away_chart hD0 hφ hφu.2.1).2
  have hR'0 : R' ∈ spec D0 := by rw [hspec] at hR'; exact hR'.1
  have hle : away D0 φ ≤ R' := ((hB.spec_iff.mp hR').2).1
  rw [hSg R' hR'0]
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    intro s hs
    have e : s = s / t * t := by field_simp
    rw [e]
    exact mul_mem_span (hle (hTφ ⟨s, hs, rfl⟩)) (subset_span _ _ rfl)
  · apply span_subset_span_of_subset_span
    rintro _ rfl
    exact subset_span _ _ htS

end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_pullback_eq_span_singleton_of_mem_wallQuotientOpen (hI : IdealSheafProperties vk) (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) {A : LocalizedFrame vk} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hsI : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b)) {R : Subalgebra vk.integer A.K} (hR : R ∈ wallQuotientOpen A N M a b) :
    (∃ f, f ≠ 0 ∧ pullback A.variety a R = span R {f}) ∧ (∃ g, g ≠ 0 ∧ pullback A.variety b R = span R {g}) := by
  obtain ⟨hRn, hab, hπ⟩ := hR
  have hXv : IsSeparatedVariety A.variety := A.F.var
  obtain ⟨h, hh⟩ := (hN.var hXv hsI).2.2.1 R hRn
  obtain ⟨Rx, hRx, j, hj, hj0, affineChart, -, hsp, hdom⟩ := hRn
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hsp).1
  have hex : ∃ R0 ∈ A.variety, Dominates R R0 := ⟨Rx, hRx, hdom⟩
  have h1 := (hI.pull_ops (I := idealAdd a b) (J := idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) hXv hRl hex).1
  have h2 := (hI.pull_ops (I := a) (J := b) hXv hRl hex).2.1
  have h3 := (hI.pull_ops (I := a) (J := idealMul (idealPow A.boundaryIdeal (N * M)) b) hXv hRl hex).2.1
  have h4 := (hI.pull_ops (I := idealPow A.boundaryIdeal (N * M)) (J := b) hXv hRl hex).1
  have h5 := (hI.pull_ops (I := A.boundaryIdeal) (J := A.boundaryIdeal) hXv hRl hex).2.2 (N * M)
  have h6 : pullback A.variety A.boundaryIdeal R = A.boundaryIdeal R :=
    hI.pull_pull (W := A.F.X) (W' := A.variety) hXv hXv (fun R' hR' => ⟨R', hR', le_rfl, subset_rfl⟩) hRl hex
  have h7 : idealPow (pullback A.variety A.boundaryIdeal) (N * M) R = idealPow A.boundaryIdeal (N * M) R := by unfold idealPow; rw [h6]
  have hm : pullback A.variety (idealMul (idealPow A.boundaryIdeal (N * M)) b) R = idealMul (idealPow A.boundaryIdeal (N * M)) (pullback A.variety b) R := by
    rw [h4]; unfold idealMul; rw [h5, h7]
  have hP : pullback A.variety (idealAdd a b) R = pullback A.variety b R := by
    rw [h2]; exact span_union_eq_of_subset hab span_idem
  have hQ : pullback A.variety (idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) R = pullback A.variety a R := by
    rw [h3]
    show span R (pullback A.variety a R ∪ pullback A.variety (idealMul (idealPow A.boundaryIdeal (N * M)) b) R) = _
    rw [hm, Set.union_eq_self_of_subset_right hπ]
    exact span_idem
  have hs : pullback A.variety (wallQuotientIdeal A N M a b) R = span R {x | ∃ p ∈ pullback A.variety b R, ∃ q ∈ pullback A.variety a R, x = p * q} := by
    unfold wallQuotientIdeal
    rw [h1]
    show span R {f | ∃ a_1 ∈ pullback A.variety (idealAdd a b) R, ∃ b_1 ∈ pullback A.variety (idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) R,
      f = a_1 * b_1} = _
    rw [hP, hQ]
  have hh0 : h ≠ 0 := by
    rintro rfl
    have hjm : j ∈ pullback A.variety (wallQuotientIdeal A N M a b) R := subset_span _ _ ⟨Rx, hRx, hdom, hj⟩
    rw [hh] at hjm
    obtain ⟨r, -, hr⟩ := mem_span_singleton.1 hjm
    exact hj0 (by rw [hr, mul_zero])
  have hsub : Submodule.span R (pullback A.variety b R) * Submodule.span R (pullback A.variety a R) = Submodule.span R {h} := by
    rw [Submodule.span_mul_span]
    apply SetLike.coe_injective
    show span R (pullback A.variety b R * pullback A.variety a R) = span R {h}
    rw [← setOf_exists_mul_eq_mul R, ← hs, hh]
  have hsub' : Submodule.span R (pullback A.variety a R) * Submodule.span R (pullback A.variety b R) = Submodule.span R {h} := by
    rw [mul_comm]; exact hsub
  obtain ⟨β, hβ0, hβ⟩ := hB.princ_factor hRl hh0 hsub
  obtain ⟨α, hα0, hα⟩ := hB.princ_factor hRl hh0 hsub'
  refine ⟨⟨α, hα0, ?_⟩, ⟨β, hβ0, ?_⟩⟩
  · show pullback A.variety a R = ((Submodule.span R {α} : Submodule R A.K) : Set A.K)
    rw [← hα]
    exact span_idem.symm
  · show pullback A.variety b R = ((Submodule.span R {β} : Submodule R A.K) : Set A.K)
    rw [← hβ]
    exact span_idem.symm

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
