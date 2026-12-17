import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizationMonotonicity
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ BirationalSubalgebras.IsLocalSubalgebra R' ∧ ∃ j ∈ J R, j ≠ 0 := by
  obtain ⟨R, hR, j, hj, hj0, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1, j, hj, hj0⟩

lemma spanIn_pullback {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} : spanIn R (pullback W J R) = pullback W J R := by
  unfold pullback
  exact spanIn_spanIn le_rfl

lemma spanIn_union_eq_right_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : spanIn R Y = Y) (hX : X ⊆ Y) :
    spanIn R (X ∪ Y) = Y := by
  apply Set.Subset.antisymm
  · have hYs : Y ⊆ spanIn R Y := subset_spanIn
    have h := spanIn_union_subset (R := R) (U := Y) (hX.trans hYs) hYs
    rw [hY] at h
    exact h
  · exact fun y hy => spanIn_mono Set.subset_union_right (subset_spanIn hy)

lemma spanIn_union_eq_left_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : spanIn R Y = Y) (hX : X ⊆ Y) :
    spanIn R (Y ∪ X) = Y := by
  rw [Set.union_comm]
  exact spanIn_union_eq_right_of_subset hY hX

lemma spanIn_products_eq_span_mul {R : Subalgebra k K} {I J : Set K} :
    spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} =
      ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold spanIn
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma exists_spanIn_eq_singleton_of_products_principal (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {I J : Set K} {g : K} (hg : g ≠ 0)
    (h : spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = spanIn R {g}) :
    ∃ a, a ≠ 0 ∧ spanIn R I = spanIn R {a} := by
  rw [spanIn_products_eq_span_mul] at h
  have h' : (Submodule.span R I * Submodule.span R J : Submodule R K) = Submodule.span R {g} :=
    SetLike.coe_set_eq.mp h
  obtain ⟨a, ha, hI⟩ := hB.princ_factor hR hg h'
  exact ⟨a, ha, by unfold spanIn; rw [hI]⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_pullback_eq_spanIn_singleton_of_mem_quotientOpen (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hs : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ quotientOpen A N M a b) :
    ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ pullback A.space a R₀ = spanIn R₀ {f₀} ∧ pullback A.space b R₀ = spanIn R₀ {g₀} := by
  obtain ⟨hnbl, hab, hπ⟩ := hR₀
  obtain ⟨R, hR, hd, hl, j, hj, hj0⟩ := exists_of_mem_normalizedBlowup hB hnbl
  obtain ⟨-, -, hpr, -⟩ := hN.var A.F.var hs
  obtain ⟨t, ht⟩ := hpr R₀ hnbl
  have hex : ∃ R ∈ A.space, Dominates R₀ R := ⟨R, hR, hd⟩
  have hjp : j ∈ pullback A.space (quotientCenterIdeal A N M a b) R₀ := subset_spanIn ⟨R, hR, hd, hj⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ht] at hjp
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.mp hjp
    exact hj0 (by rw [hr, mul_zero])
  have e1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) A.F.var hl hex).1
  have e2 := (hI.pull_ops (I := a) (J := b) A.F.var hl hex).2.1
  have e3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) A.F.var hl hex).2.1
  have e4 := (hI.pull_ops (I := powIdeal A.boundaryIdeal (N * M)) (J := b) A.F.var hl hex).1
  have e5 := (hI.pull_ops (I := A.boundaryIdeal) (J := b) A.F.var hl hex).2.2 (N * M)
  have e6 : pullback A.space A.boundaryIdeal R₀ = A.boundaryIdeal R₀ :=
    hI.pull_pull A.F.var A.F.var (fun R' hR' => ⟨R', hR', dominates_refl R'⟩) hl hex
  have hP1 : pullback A.space (addIdeal a b) R₀ = pullback A.space b R₀ := by
    rw [e2]
    unfold addIdeal
    exact spanIn_union_eq_right_of_subset spanIn_pullback hab
  have hmul : pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R₀ = mulIdeal (powIdeal A.boundaryIdeal (N * M)) (pullback A.space b) R₀ := by
    rw [e4]
    unfold mulIdeal
    rw [e5]
    unfold powIdeal
    rw [e6]
  have hP2 : pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R₀ = pullback A.space a R₀ := by
    rw [e3]
    unfold addIdeal
    rw [hmul]
    exact spanIn_union_eq_left_of_subset spanIn_pullback hπ
  have hs0 : pullback A.space (quotientCenterIdeal A N M a b) R₀ =
      spanIn R₀ {f | ∃ x ∈ pullback A.space b R₀, ∃ y ∈ pullback A.space a R₀, f = x * y} := by
    unfold quotientCenterIdeal
    rw [e1]
    change spanIn R₀ {f | ∃ x ∈ pullback A.space (addIdeal a b) R₀,
      ∃ y ∈ pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R₀, f = x * y} = _
    rw [hP1, hP2]
  rw [hs0] at ht
  obtain ⟨g₀, hg0, hgb⟩ := exists_spanIn_eq_singleton_of_products_principal hB hl ht0 ht
  have ht' : spanIn R₀ {f | ∃ x ∈ pullback A.space a R₀, ∃ y ∈ pullback A.space b R₀, f = x * y} = spanIn R₀ {t} := by
    rw [← ht]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
  obtain ⟨f₀, hf0, hfa⟩ := exists_spanIn_eq_singleton_of_products_principal hB hl ht0 ht'
  refine ⟨f₀, g₀, hf0, hg0, ?_, ?_⟩
  · rw [← hfa]
    exact spanIn_pullback.symm
  · rw [← hgb]
    exact spanIn_pullback.symm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
