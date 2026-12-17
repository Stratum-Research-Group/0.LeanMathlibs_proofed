import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DominatesPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem dominates_refl (R : Subalgebra vk.integer A.K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem isLocalSubalgebra_of_mem (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R}
    (h : R ∈ X) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem isOpenSubspace_self (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => L.var.pt hW hR⟩

theorem isCoherentIdealSheaf_apply_subset (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J}
    (hJ : IsCoherentIdealSheaf W J) {R} (h : R ∈ W) : J R ⊆ R :=
  (L.idls.at_pt (isOpenSubspace_self L hW) hJ h).1

theorem exists_dominates_map_of_isCube (hc : IsCube A B i v N) {R₁} (h₁ : R₁ ∈ B.variety) : ∃ R₀ ∈ A.variety, Dominates R₁ (R₀.map (i.restrictScalars vk.integer)) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_pullbackIdeal_apply_of_isCube (L : AlgebraicLemmas vk) (hc : IsCube A B i v N) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.variety) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.variety) (hd0 : Dominates z (R₀.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk A.K) :
    pullback B.variety (pullbackIdeal i A.variety J) z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' J R₀) := by
  obtain ⟨R₀', h₀', d₀'⟩ := exists_dominates_map_of_isCube hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullbackIdeal_apply_of_dominates i L.var A.F.var h₀' (isLocalSubalgebra_of_mem L B.F.var h₁) d₀',
    span_span_of_le hd.1]
  have := L.var.dom_eq A.F.var h₀' h₀ (isLocalSubalgebra_comap i hz) (dominates_comap_of_dominates_map i (dominates_trans hd d₀')) (dominates_comap_of_dominates_map i hd0)
  subst this; rfl

theorem boundaryIdeal_eq_span_image_of_isCube (L : AlgebraicLemmas vk) (hc : IsCube A B i v N) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.variety) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.variety) (hd0 : Dominates z (R₀.map (i.restrictScalars vk.integer))) :
    B.boundaryIdeal z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' A.F.π R₀) := by
  have e : (B.boundaryIdeal : IdealSheaf vk B.K) = pullback B.variety (pullbackIdeal i A.variety A.F.π) := by
    funext S
    show pullback B.F.X B.F.π S = pullback B.F.X _ S
    unfold pullback; congr 1; ext f
    constructor <;> rintro ⟨R, hR, hd, hf⟩ <;> refine ⟨R, hR, hd, ?_⟩
    · simpa [hc.π_eq R hR] using hf
    · simpa [hc.π_eq R hR] using hf
  rw [e]; exact pullback_pullbackIdeal_apply_of_isCube L hc hz h₁ hd h₀ hd0 _

theorem boundaryIdeal_subset (L : AlgebraicLemmas vk) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.variety)
    (hd : Dominates z R₁) : B.boundaryIdeal z ⊆ z := by
  rw [show B.boundaryIdeal z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hd]
  exact span_subset_of_subset (fun f hf => hd.1 (isCoherentIdealSheaf_apply_subset L B.F.var B.F.idl h₁ hf))

theorem map_mem_monomials_of_isCube (L : AlgebraicLemmas vk) (hc : IsCube A B i v N) {y : Subalgebra vk.integer A.K} (hy : CommutativeAlgebra.IsLocalSubalgebra y) {R₀}
    (h₀ : R₀ ∈ A.variety) (hy0 : Dominates y R₀) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.variety)
    (hz1 : Dominates z R₁) (hzy : Dominates z (y.map (i.restrictScalars vk.integer))) {a : A.K} (ha : a ∈ monomials A.boundaryIdeal y) : i a ∈ monomials B.boundaryIdeal z := by
  have hd0 : Dominates z (R₀.map (i.restrictScalars vk.integer)) := dominates_trans hzy (dominates_map i hy0)
  have hia : i a ∈ z := hzy.1 ⟨a, ha.1, rfl⟩
  refine ⟨hia, by simpa using ha.2.1, ?_⟩
  rw [boundaryIdeal_eq_span_image_of_isCube L hc hz h₁ hz1 h₀ hd0]
  apply span_subset_radical_singleton hia
  rintro _ ⟨p, hp, rfl⟩
  have hpy : p ∈ A.boundaryIdeal y := by
    show p ∈ pullback A.F.X A.F.π y
    rw [L.idls.pull_at A.F.var h₀ hy hy0]; exact mem_span_of_mem hp
  obtain ⟨hpR, n, hn⟩ := ha.2.2 hpy
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff_exists_eq_mul.1 hn
  refine ⟨hzy.1 ⟨p, hpR, rfl⟩, n, mem_span_singleton_iff_exists_eq_mul.2 ⟨i r, hzy.1 ⟨r, hr, rfl⟩, ?_⟩⟩
  rw [← map_pow, e, map_mul]

theorem variable_mem_monomials (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCube A B i v N) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.variety) (hz1 : Dominates z R₁) (a : ι) : v a ∈ monomials B.boundaryIdeal z := by
  have hm := ((Fm.cube_properties A B i ι v N hc).2.2.2.2.2.1 a).2 R₁ h₁
  refine ⟨hz1.1 hm.1, hm.2.1, ?_⟩
  rw [show B.boundaryIdeal z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hz1]
  exact span_subset_radical_singleton (hz1.1 hm.1) (fun f hf => radical_subset_radical_of_le hz1.1 (hm.2.2 hf))

theorem prod_pow_mem_monomials (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCube A B i v N) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.variety) (hz1 : Dominates z R₁) (e : ι → ℕ) : (∏ t, v t ^ e t) ∈ monomials B.boundaryIdeal z := by
  have h1 := one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
  exact Finset.prod_induction _ (· ∈ monomials B.boundaryIdeal z) (fun _ _ => mul_mem_monomials) h1
    (fun t _ => pow_mem_monomials (variable_mem_monomials L Fm hc hz h₁ hz1 t) h1 (e t))

theorem isStableIdeal_principalIdeal_mul (C : LogTaylorCalculus vk) {a b : B.K} (ha : B.IsStableIdeal (principalIdeal a)) (hb : B.IsStableIdeal (principalIdeal b)) : B.IsStableIdeal (principalIdeal (a * b)) := by
  rw [principalIdeal_mul]; exact ((C.see.st B).2.2 _ _ ha hb).1

theorem isStableIdeal_principalIdeal_one (C : LogTaylorCalculus vk) : B.IsStableIdeal (principalIdeal (1 : B.K)) := by
  rw [principalIdeal_one]; exact (C.see.st B).1

theorem isStableIdeal_principalIdeal_pow (C : LogTaylorCalculus vk) {a : B.K} (ha : B.IsStableIdeal (principalIdeal a)) (n : ℕ) : B.IsStableIdeal (principalIdeal (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact isStableIdeal_principalIdeal_one C
  | succ n ih => rw [pow_succ]; exact isStableIdeal_principalIdeal_mul C ih ha

theorem isStableIdeal_principalIdeal_prod_pow (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hc : IsCube A B i v N) (e : ι → ℕ) : B.IsStableIdeal (principalIdeal (∏ t, v t ^ e t)) :=
  Finset.prod_induction _ (fun x => B.IsStableIdeal (principalIdeal x)) (fun _ _ => isStableIdeal_principalIdeal_mul C) (isStableIdeal_principalIdeal_one C)
    (fun t _ => isStableIdeal_principalIdeal_pow C ((Fm.cube_properties A B i ι v N hc).2.2.2.2.2.1 t).1 (e t))

theorem mem_monomials_of_pullback_eq_span_singleton (L : AlgebraicLemmas vk) {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) {y : Subalgebra vk.integer A.K} (hy : CommutativeAlgebra.IsLocalSubalgebra y)
    {R₀} (h₀ : R₀ ∈ A.variety) (hy0 : Dominates y R₀) {b : A.K} (hb : pullback A.variety J y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {b}) (hb0 : b ≠ 0) :
    b ∈ monomials A.boundaryIdeal y := by
  have e := L.idls.pull_at (J := J) A.F.var h₀ hy hy0
  have hby : b ∈ y := by
    have : b ∈ pullback A.variety J y := by rw [hb]; exact mem_span_singleton_self y b
    rw [e] at this
    exact span_subset_of_subset (fun f hf => hy0.1 (isCoherentIdealSheaf_apply_subset L A.F.var hJ.1 h₀ hf)) this
  refine ⟨hby, hb0, ?_⟩
  show pullback A.F.X A.F.π y ⊆ _
  rw [L.idls.pull_at A.F.var h₀ hy hy0]
  apply span_subset_radical_singleton hby
  intro p hp
  have hp' : p ∈ A.boundaryIdeal R₀ := mem_span_of_mem ⟨R₀, h₀, dominates_refl R₀, hp⟩
  obtain ⟨hpR, n, hn⟩ := hJ.2.2 R₀ h₀ hp'
  refine ⟨hy0.1 hpR, n, ?_⟩
  have : p ^ n ∈ pullback A.variety J y := by rw [e]; exact span_subset_span_of_le hy0.1 hn
  rwa [hb] at this
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
