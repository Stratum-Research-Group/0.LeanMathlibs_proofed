import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.WallValuations
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_union_of_subset {R : Subalgebra k K} {X Y : Set K} (hXY : X ⊆ Y) (hY : Desingularization.LogRegularModels.spanIn R Y = Y) :
    Desingularization.LogRegularModels.spanIn R (X ∪ Y) = Y := by
  rw [Set.union_eq_self_of_subset_left hXY, hY]

theorem setOf_exists_mul_eq_mul (R : Subalgebra k K) (X Y : Set K) :
    {x | ∃ p ∈ X, ∃ q ∈ Y, x = p * q} = X * Y := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

theorem exists_away_eq_spanIn_singleton_of_stalk (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {D0 : Subalgebra k K}
    (hD0 : Desingularization.LogRegularModels.IsAffineChart D0) (hD0W : Desingularization.LogRegularModels.spec D0 ⊆ W) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec D0) {x : K}
    (hx : J R = Desingularization.LogRegularModels.spanIn R {x}) (hx0 : x ≠ 0) :
    ∃ φ ∈ D0, Desingularization.LogRegularModels.IsUnitIn R φ ∧ ∃ t, t ≠ 0 ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec (away D0 φ), J R' = Desingularization.LogRegularModels.spanIn R' {t} := by
  obtain ⟨S, hSf, hSD, -, hSg⟩ := hJ D0 hD0 hD0W
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hR).1
  have h1 : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {x} := by rw [← hSg R hR, hx]
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hRl hx0 h1
  have hT : (fun s => s / t) '' S ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ Desingularization.LogRegularModels.spanIn R {t} := by
      rw [← hSt]
      exact subset_spanIn _ _ hs
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 this
    field_simp
    exact hr
  obtain ⟨φ, hφ, hφu, hTφ⟩ := hB.spread hR (hSf.image _) hT
  refine ⟨φ, hφ, hφu, t, ht0, fun R' hR' => ?_⟩
  have hspec := (hB.away_chart hD0 hφ hφu.2.1).2
  have hR'0 : R' ∈ Desingularization.LogRegularModels.spec D0 := by
    rw [hspec] at hR'
    exact hR'.1
  have hle : away D0 φ ≤ R' := ((hB.spec_iff.mp hR').2).1
  rw [hSg R' hR'0]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    intro s hs
    have e : s = s / t * t := by field_simp
    rw [e]
    exact mul_mem_spanIn (hle (hTφ ⟨s, hs, rfl⟩)) (subset_spanIn _ _ rfl)
  · apply spanIn_subset_of_subset
    rintro _ rfl
    exact subset_spanIn _ _ htS

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem pull_isPrincipal_of_mem_wallQuotientOpen (hI : CoherentIdealProperties k) (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) {A : LocalizedFrame k} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hsI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (wallQuotientIdeal A N M a b)) {R : Subalgebra k A.K} (hR : R ∈ wallQuotientOpen A N M a b) :
    (∃ f, f ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space a R = Desingularization.LogRegularModels.spanIn R {f}) ∧ (∃ g, g ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space b R = Desingularization.LogRegularModels.spanIn R {g}) := by
  obtain ⟨hRn, hab, hπ⟩ := hR
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨h, hh⟩ := (hN.var hXv hsI).2.2.1 R hRn
  obtain ⟨Rx, hRx, j, hj, hj0, affineChart, -, hsp, hdom⟩ := hRn
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hsp).1
  have hex : ∃ R0 ∈ A.space, Desingularization.LogRegularModels.Dominates R R0 := ⟨Rx, hRx, hdom⟩
  have h1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) hXv hRl hex).1
  have h2 := (hI.pull_ops (I := a) (J := b) hXv hRl hex).2.1
  have h3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b) hXv hRl hex).2.1
  have h4 := (hI.pull_ops (I := powIdeal A.uniformizerIdeal (N * M)) (J := b) hXv hRl hex).1
  have h5 := (hI.pull_ops (I := A.uniformizerIdeal) (J := A.uniformizerIdeal) hXv hRl hex).2.2 (N * M)
  have h6 : Desingularization.LogRegularModels.pullback A.space A.uniformizerIdeal R = A.uniformizerIdeal R :=
    hI.pull_pull (W := A.F.X) (W' := A.space) hXv hXv (fun R' hR' => ⟨R', hR', le_rfl, subset_rfl⟩) hRl hex
  have h7 : powIdeal (Desingularization.LogRegularModels.pullback A.space A.uniformizerIdeal) (N * M) R = powIdeal A.uniformizerIdeal (N * M) R := by
    unfold powIdeal
    rw [h6]
  have hm : Desingularization.LogRegularModels.pullback A.space (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b) R = mulIdeal (powIdeal A.uniformizerIdeal (N * M)) (Desingularization.LogRegularModels.pullback A.space b) R := by
    rw [h4]
    unfold mulIdeal
    rw [h5, h7]
  have hP : Desingularization.LogRegularModels.pullback A.space (addIdeal a b) R = Desingularization.LogRegularModels.pullback A.space b R := by
    rw [h2]
    exact spanIn_union_of_subset hab spanIn_idem
  have hQ : Desingularization.LogRegularModels.pullback A.space (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) R = Desingularization.LogRegularModels.pullback A.space a R := by
    rw [h3]
    show Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback A.space a R ∪ Desingularization.LogRegularModels.pullback A.space (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b) R) = _
    rw [hm, Set.union_eq_self_of_subset_right hπ]
    exact spanIn_idem
  have hs : Desingularization.LogRegularModels.pullback A.space (wallQuotientIdeal A N M a b) R = Desingularization.LogRegularModels.spanIn R {x | ∃ p ∈ Desingularization.LogRegularModels.pullback A.space b R, ∃ q ∈ Desingularization.LogRegularModels.pullback A.space a R, x = p * q} := by
    unfold wallQuotientIdeal
    rw [h1]
    show Desingularization.LogRegularModels.spanIn R {f | ∃ a_1 ∈ Desingularization.LogRegularModels.pullback A.space (addIdeal a b) R, ∃ b_1 ∈ Desingularization.LogRegularModels.pullback A.space (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) R,
      f = a_1 * b_1} = _
    rw [hP, hQ]
  have hh0 : h ≠ 0 := by
    rintro rfl
    have hjm : j ∈ Desingularization.LogRegularModels.pullback A.space (wallQuotientIdeal A N M a b) R := subset_spanIn _ _ ⟨Rx, hRx, hdom, hj⟩
    rw [hh] at hjm
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 hjm
    exact hj0 (by rw [hr, mul_zero])
  have hsub : Submodule.span R (Desingularization.LogRegularModels.pullback A.space b R) * Submodule.span R (Desingularization.LogRegularModels.pullback A.space a R) = Submodule.span R {h} := by
    rw [Submodule.span_mul_span]
    apply SetLike.coe_injective
    show Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback A.space b R * Desingularization.LogRegularModels.pullback A.space a R) = Desingularization.LogRegularModels.spanIn R {h}
    rw [← setOf_exists_mul_eq_mul R, ← hs, hh]
  have hsub' : Submodule.span R (Desingularization.LogRegularModels.pullback A.space a R) * Submodule.span R (Desingularization.LogRegularModels.pullback A.space b R) = Submodule.span R {h} := by
    rw [mul_comm]
    exact hsub
  obtain ⟨β, hβ0, hβ⟩ := hB.princ_factor hRl hh0 hsub
  obtain ⟨α, hα0, hα⟩ := hB.princ_factor hRl hh0 hsub'
  refine ⟨⟨α, hα0, ?_⟩, ⟨β, hβ0, ?_⟩⟩
  · show Desingularization.LogRegularModels.pullback A.space a R = ((Submodule.span R {α} : Submodule R A.K) : Set A.K)
    rw [← hα]
    exact spanIn_idem.symm
  · show Desingularization.LogRegularModels.pullback A.space b R = ((Submodule.span R {β} : Submodule R A.K) : Set A.K)
    rw [← hβ]
    exact spanIn_idem.symm

end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
