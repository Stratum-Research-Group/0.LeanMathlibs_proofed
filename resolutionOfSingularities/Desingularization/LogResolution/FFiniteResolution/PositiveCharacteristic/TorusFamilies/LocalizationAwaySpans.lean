import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegralClosurePowers
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_union_eq_of_subset {R : Subalgebra k K} {X Y : Set K} (hXY : X ⊆ Y) (hY : spanIn R Y = Y) :
    spanIn R (X ∪ Y) = Y := by
  rw [Set.union_eq_self_of_subset_left hXY, hY]

theorem setOf_mul_eq_mul (R : Subalgebra k K) (X Y : Set K) :
    {x | ∃ p ∈ X, ∃ q ∈ Y, x = p * q} = X * Y := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

theorem exists_localizationAway_eq_spanIn_singleton (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {D0 : Subalgebra k K}
    (hD0 : GlobalPresentations.IsAffineChart D0) (hD0W : spec D0 ⊆ W) {R : Subalgebra k K} (hR : R ∈ spec D0) {x : K}
    (hx : J R = spanIn R {x}) (hx0 : x ≠ 0) :
    ∃ φ ∈ D0, IsUnitIn R φ ∧ ∃ t, t ≠ 0 ∧ ∀ R' ∈ spec (localizationAway D0 φ), J R' = spanIn R' {t} := by
  obtain ⟨S, hSf, hSD, -, hSg⟩ := hJ D0 hD0 hD0W
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hR).1
  have h1 : spanIn R S = spanIn R {x} := by rw [← hSg R hR, hx]
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hRl hx0 h1
  have hT : (fun s => s / t) '' S ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ spanIn R {t} := by rw [← hSt]; exact subset_spanIn _ _ hs
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 this
    field_simp
    exact hr
  obtain ⟨φ, hφ, hφu, hTφ⟩ := hB.spread hR (hSf.image _) hT
  refine ⟨φ, hφ, hφu, t, ht0, fun R' hR' => ?_⟩
  have hspec := (hB.away_chart hD0 hφ hφu.2.1).2
  have hR'0 : R' ∈ spec D0 := by rw [hspec] at hR'; exact hR'.1
  have hle : localizationAway D0 φ ≤ R' := ((hB.spec_iff.mp hR').2).1
  rw [hSg R' hR'0]
  apply Set.Subset.antisymm
  · apply spanIn_le
    intro s hs
    have e : s = s / t * t := by field_simp
    rw [e]
    exact mul_mem_spanIn (hle (hTφ ⟨s, hs, rfl⟩)) (subset_spanIn _ _ rfl)
  · apply spanIn_le
    rintro _ rfl
    exact subset_spanIn _ _ htS

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_pullback_eq_spanIn_of_mem_quotientOpen (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) :
    (∃ f, f ≠ 0 ∧ pullback A.space a R = spanIn R {f}) ∧ (∃ g, g ≠ 0 ∧ pullback A.space b R = spanIn R {g}) := by
  obtain ⟨hRn, hab, hπ⟩ := hR
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨h, hh⟩ := (hN.var hXv hsI).2.2.1 R hRn
  obtain ⟨Rx, hRx, j, hj, hj0, affineChart, -, hsp, hdom⟩ := hRn
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hsp).1
  have hex : ∃ R0 ∈ A.space, Dominates R R0 := ⟨Rx, hRx, hdom⟩
  have h1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) hXv hRl hex).1
  have h2 := (hI.pull_ops (I := a) (J := b) hXv hRl hex).2.1
  have h3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) hXv hRl hex).2.1
  have h4 := (hI.pull_ops (I := powIdeal A.boundaryIdeal (N * M)) (J := b) hXv hRl hex).1
  have h5 := (hI.pull_ops (I := A.boundaryIdeal) (J := A.boundaryIdeal) hXv hRl hex).2.2 (N * M)
  have h6 : pullback A.space A.boundaryIdeal R = A.boundaryIdeal R :=
    hI.pull_pull (W := A.F.X) (W' := A.space) hXv hXv (fun R' hR' => ⟨R', hR', le_rfl, subset_rfl⟩) hRl hex
  have h7 : powIdeal (pullback A.space A.boundaryIdeal) (N * M) R = powIdeal A.boundaryIdeal (N * M) R := by unfold powIdeal; rw [h6]
  have hm : pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R = mulIdeal (powIdeal A.boundaryIdeal (N * M)) (pullback A.space b) R := by
    rw [h4]; unfold mulIdeal; rw [h5, h7]
  have hP : pullback A.space (addIdeal a b) R = pullback A.space b R := by
    rw [h2]; exact spanIn_union_eq_of_subset hab spanIn_spanIn
  have hQ : pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R = pullback A.space a R := by
    rw [h3]
    show spanIn R (pullback A.space a R ∪ pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R) = _
    rw [hm, Set.union_eq_self_of_subset_right hπ]
    exact spanIn_spanIn
  have hs : pullback A.space (quotientCenterIdeal A N M a b) R = spanIn R {x | ∃ p ∈ pullback A.space b R, ∃ q ∈ pullback A.space a R, x = p * q} := by
    unfold quotientCenterIdeal
    rw [h1]
    show spanIn R {f | ∃ a_1 ∈ pullback A.space (addIdeal a b) R, ∃ b_1 ∈ pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R,
      f = a_1 * b_1} = _
    rw [hP, hQ]
  have hh0 : h ≠ 0 := by
    rintro rfl
    have hjm : j ∈ pullback A.space (quotientCenterIdeal A N M a b) R := subset_spanIn _ _ ⟨Rx, hRx, hdom, hj⟩
    rw [hh] at hjm
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 hjm
    exact hj0 (by rw [hr, mul_zero])
  have hsub : Submodule.span R (pullback A.space b R) * Submodule.span R (pullback A.space a R) = Submodule.span R {h} := by
    rw [Submodule.span_mul_span]
    apply SetLike.coe_injective
    show spanIn R (pullback A.space b R * pullback A.space a R) = spanIn R {h}
    rw [← setOf_mul_eq_mul R, ← hs, hh]
  have hsub' : Submodule.span R (pullback A.space a R) * Submodule.span R (pullback A.space b R) = Submodule.span R {h} := by
    rw [mul_comm]; exact hsub
  obtain ⟨β, hβ0, hβ⟩ := hB.princ_factor hRl hh0 hsub
  obtain ⟨α, hα0, hα⟩ := hB.princ_factor hRl hh0 hsub'
  refine ⟨⟨α, hα0, ?_⟩, ⟨β, hβ0, ?_⟩⟩
  · show pullback A.space a R = ((Submodule.span R {α} : Submodule R A.K) : Set A.K)
    rw [← hα]
    exact spanIn_spanIn.symm
  · show pullback A.space b R = ((Submodule.span R {β} : Submodule R A.K) : Set A.K)
    rw [← hβ]
    exact spanIn_spanIn.symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
