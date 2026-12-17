import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PrincipalIdealPullback
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem dominates_refl (R : Subalgebra k A.K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem isLocalSubalgebra_of_mem (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R}
    (h : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem isOpenIn_self (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => L.var.pt hW hR⟩

theorem apply_subset_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J}
    (hJ : IsCoherentIdeal W J) {R} (h : R ∈ W) : J R ⊆ R :=
  (L.idls.at_pt (isOpenIn_self L hW) hJ h).1

theorem exists_dominates_map_of_isCube (hc : IsCube A B i v N) {R₁} (h₁ : R₁ ∈ B.space) : ∃ R₀ ∈ A.space, Dominates R₁ (R₀.map i) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_pullbackIdeal_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Dominates z (R₀.map i)) (J : IdealSheaf k A.K) :
    pullback B.space (pullbackIdeal i A.space J) z = spanIn z (i '' J R₀) := by
  obtain ⟨R₀', h₀', d₀'⟩ := exists_dominates_map_of_isCube hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullbackIdeal_apply_eq_spanIn_image i L.var A.F.var h₀' (isLocalSubalgebra_of_mem L B.F.var h₁) d₀',
    spanIn_spanIn_of_le hd.1]
  have := L.var.dom_eq A.F.var h₀' h₀ (isLocalSubalgebra_comap i hz) (dominates_comap i (dominates_trans hd d₀')) (dominates_comap i hd0)
  subst this; rfl

theorem boundaryIdeal_eq_spanIn_image_of_isCube (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Dominates z (R₀.map i)) :
    B.boundaryIdeal z = spanIn z (i '' A.F.π R₀) := by
  have e : (B.boundaryIdeal : IdealSheaf k B.K) = pullback B.space (pullbackIdeal i A.space A.F.π) := by
    funext S
    show pullback B.F.X B.F.π S = pullback B.F.X _ S
    unfold pullback; congr 1; ext f
    constructor <;> rintro ⟨R, hR, hd, hf⟩ <;> refine ⟨R, hR, hd, ?_⟩
    · simpa [hc.π_eq R hR] using hf
    · simpa [hc.π_eq R hR] using hf
  rw [e]; exact pullback_pullbackIdeal_eq_spanIn_image L hc hz h₁ hd h₀ hd0 _

theorem boundaryIdeal_subset (L : CommutativeAlgebraHypotheses k) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hd : Dominates z R₁) : B.boundaryIdeal z ⊆ z := by
  rw [show B.boundaryIdeal z = spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hd]
  exact spanIn_subset_of_subset (fun f hf => hd.1 (apply_subset_of_isCoherentIdeal L B.F.var B.F.idl h₁ hf))

theorem map_mem_monomials_of_isCube (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {y : Subalgebra k A.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y) {R₀}
    (h₀ : R₀ ∈ A.space) (hy0 : Dominates y R₀) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hz1 : Dominates z R₁) (hzy : Dominates z (y.map i)) {a : A.K} (ha : a ∈ monomials A.boundaryIdeal y) : i a ∈ monomials B.boundaryIdeal z := by
  have hd0 : Dominates z (R₀.map i) := dominates_trans hzy (dominates_map i hy0)
  have hia : i a ∈ z := hzy.1 ⟨a, ha.1, rfl⟩
  refine ⟨hia, by simpa using ha.2.1, ?_⟩
  rw [boundaryIdeal_eq_spanIn_image_of_isCube L hc hz h₁ hz1 h₀ hd0]
  apply spanIn_subset_radicalIn hia
  rintro _ ⟨p, hp, rfl⟩
  have hpy : p ∈ A.boundaryIdeal y := by
    show p ∈ pullback A.F.X A.F.π y
    rw [L.idls.pull_at A.F.var h₀ hy hy0]; exact mem_spanIn_of_mem hp
  obtain ⟨hpR, n, hn⟩ := ha.2.2 hpy
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine ⟨hzy.1 ⟨p, hpR, rfl⟩, n, mem_spanIn_singleton_iff.2 ⟨i r, hzy.1 ⟨r, hr, rfl⟩, ?_⟩⟩
  rw [← map_pow, e, map_mul]

theorem var_mem_monomials (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Dominates z R₁) (a : ι) : v a ∈ monomials B.boundaryIdeal z := by
  have hm := ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2 R₁ h₁
  refine ⟨hz1.1 hm.1, hm.2.1, ?_⟩
  rw [show B.boundaryIdeal z = spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hz1]
  exact spanIn_subset_radicalIn (hz1.1 hm.1) (fun f hf => radicalIn_subset_of_le hz1.1 (hm.2.2 hf))

theorem prod_pow_vars_mem_monomials (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Dominates z R₁) (e : ι → ℕ) : (∏ t, v t ^ e t) ∈ monomials B.boundaryIdeal z := by
  have h1 := one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
  exact Finset.prod_induction _ (· ∈ monomials B.boundaryIdeal z) (fun _ _ => mul_mem_monomials) h1
    (fun t _ => pow_mem_monomials (var_mem_monomials L Fm hc hz h₁ hz1 t) h1 (e t))

theorem isStable_principalIdeal_mul (C : OrderCalculus k) {a b : B.K} (ha : B.IsStable (principalIdeal a)) (hb : B.IsStable (principalIdeal b)) : B.IsStable (principalIdeal (a * b)) := by
  rw [principalIdeal_mul]; exact ((C.see.st B).2.2 _ _ ha hb).1

theorem isStable_principalIdeal_one (C : OrderCalculus k) : B.IsStable (principalIdeal (1 : B.K)) := by
  rw [principalIdeal_one]; exact (C.see.st B).1

theorem isStable_principalIdeal_pow (C : OrderCalculus k) {a : B.K} (ha : B.IsStable (principalIdeal a)) (n : ℕ) : B.IsStable (principalIdeal (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact isStable_principalIdeal_one C
  | succ n ih => rw [pow_succ]; exact isStable_principalIdeal_mul C ih ha

theorem isStable_principalIdeal_prod_pow_vars (Fm : FamilyProperties k) (C : OrderCalculus k) (hc : IsCube A B i v N) (e : ι → ℕ) : B.IsStable (principalIdeal (∏ t, v t ^ e t)) :=
  Finset.prod_induction _ (fun x => B.IsStable (principalIdeal x)) (fun _ _ => isStable_principalIdeal_mul C) (isStable_principalIdeal_one C)
    (fun t _ => isStable_principalIdeal_pow C ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 t).1 (e t))

theorem mem_monomials_of_pullback_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {y : Subalgebra k A.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y)
    {R₀} (h₀ : R₀ ∈ A.space) (hy0 : Dominates y R₀) {b : A.K} (hb : pullback A.space J y = spanIn y {b}) (hb0 : b ≠ 0) :
    b ∈ monomials A.boundaryIdeal y := by
  have e := L.idls.pull_at (J := J) A.F.var h₀ hy hy0
  have hby : b ∈ y := by
    have : b ∈ pullback A.space J y := by rw [hb]; exact mem_spanIn_singleton_self y b
    rw [e] at this
    exact spanIn_subset_of_subset (fun f hf => hy0.1 (apply_subset_of_isCoherentIdeal L A.F.var hJ.1 h₀ hf)) this
  refine ⟨hby, hb0, ?_⟩
  show pullback A.F.X A.F.π y ⊆ _
  rw [L.idls.pull_at A.F.var h₀ hy hy0]
  apply spanIn_subset_radicalIn hby
  intro p hp
  have hp' : p ∈ A.boundaryIdeal R₀ := mem_spanIn_of_mem ⟨R₀, h₀, dominates_refl R₀, hp⟩
  obtain ⟨hpR, n, hn⟩ := hJ.2.2 R₀ h₀ hp'
  refine ⟨hy0.1 hpR, n, ?_⟩
  have : p ^ n ∈ pullback A.space J y := by rw [e]; exact spanIn_subset_of_le hy0.1 hn
  rwa [hb] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
