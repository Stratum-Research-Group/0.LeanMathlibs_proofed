import Desingularization.SemistableReduction.PolydiscInvariance.StablePrincipalIdeals
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.dominates_refl (R : Subalgebra k A.K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R}
    (h : R ∈ X) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isOpenSubspace_self (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => L.var.pt hW hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.apply_subset_of_isCoherentIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (h : R ∈ W) : J R ⊆ R :=
  (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isOpenSubspace_self L hW) hJ h).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_dominates_map_of_isCube (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {R₁} (h₁ : R₁ ∈ B.space) : ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R₁ (R₀.map i) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.pullback_pullAlong_apply_eq_spanIn_image (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Desingularization.LogRegularModels.Dominates z (R₀.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) :
    Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) z = Desingularization.LogRegularModels.spanIn z (i '' J R₀) := by
  obtain ⟨R₀', h₀', d₀'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_dominates_map_of_isCube hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullAlong_apply_eq_spanIn_image i L.var A.F.var h₀' (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem L B.F.var h₁) d₀',
    spanIn_spanIn_of_le hd.1]
  have := L.var.dom_eq A.F.var h₀' h₀ (isLocalSubalgebra_comap i hz) (dominates_comap i (dominates_trans hd d₀')) (dominates_comap i hd0)
  subst this; rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.uniformizerIdeal_apply_eq_spanIn_image (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Desingularization.LogRegularModels.Dominates z (R₀.map i)) :
    B.uniformizerIdeal z = Desingularization.LogRegularModels.spanIn z (i '' A.F.π R₀) := by
  have e : (B.uniformizerIdeal : Desingularization.LogRegularModels.IdealSheaf k B.K) = Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space A.F.π) := by
    funext S
    show Desingularization.LogRegularModels.pullback B.F.X B.F.π S = Desingularization.LogRegularModels.pullback B.F.X _ S
    unfold Desingularization.LogRegularModels.pullback; congr 1; ext f
    constructor <;> rintro ⟨R, hR, hd, hf⟩ <;> refine ⟨R, hR, hd, ?_⟩
    · simpa [hc.π_eq R hR] using hf
    · simpa [hc.π_eq R hR] using hf
  rw [e]; exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.pullback_pullAlong_apply_eq_spanIn_image L hc hz h₁ hd h₀ hd0 _

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.uniformizerIdeal_apply_subset (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hd : Desingularization.LogRegularModels.Dominates z R₁) : B.uniformizerIdeal z ⊆ z := by
  rw [show B.uniformizerIdeal z = Desingularization.LogRegularModels.spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hd]
  exact spanIn_subset_of_subset (fun f hf => hd.1 (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.apply_subset_of_isCoherentIdeal L B.F.var B.F.idl h₁ hf))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.map_mem_monomials_of_isCube (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {y : Subalgebra k A.K} (hy : BirationalAlgebra.IsLocalSubalgebra y) {R₀}
    (h₀ : R₀ ∈ A.space) (hy0 : Desingularization.LogRegularModels.Dominates y R₀) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hz1 : Desingularization.LogRegularModels.Dominates z R₁) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i)) {a : A.K} (ha : a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y) : i a ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z := by
  have hd0 : Desingularization.LogRegularModels.Dominates z (R₀.map i) := dominates_trans hzy (dominates_map i hy0)
  have hia : i a ∈ z := hzy.1 ⟨a, ha.1, rfl⟩
  refine ⟨hia, by simpa using ha.2.1, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.uniformizerIdeal_apply_eq_spanIn_image L hc hz h₁ hz1 h₀ hd0]
  apply spanIn_subset_radical_singleton hia
  rintro _ ⟨p, hp, rfl⟩
  have hpy : p ∈ A.uniformizerIdeal y := by
    show p ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π y
    rw [L.idls.pull_at A.F.var h₀ hy hy0]; exact mem_spanIn_of_mem hp
  obtain ⟨hpR, n, hn⟩ := ha.2.2 hpy
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine ⟨hzy.1 ⟨p, hpR, rfl⟩, n, mem_spanIn_singleton_iff.2 ⟨i r, hzy.1 ⟨r, hr, rfl⟩, ?_⟩⟩
  rw [← map_pow, e, map_mul]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.var_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Desingularization.LogRegularModels.Dominates z R₁) (a : ι) : v a ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z := by
  have hm := ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2 R₁ h₁
  refine ⟨hz1.1 hm.1, hm.2.1, ?_⟩
  rw [show B.uniformizerIdeal z = Desingularization.LogRegularModels.spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hz1]
  exact spanIn_subset_radical_singleton (hz1.1 hm.1) (fun f hf => radical_subset_radical_of_le hz1.1 (hm.2.2 hf))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.prod_pow_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Desingularization.LogRegularModels.Dominates z R₁) (e : ι → ℕ) : (∏ t, v t ^ e t) ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z := by
  have h1 := one_mem_monomials (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.uniformizerIdeal_apply_subset L hz h₁ hz1)
  exact Finset.prod_induction _ (· ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z) (fun _ _ => mul_mem_monomials) h1
    (fun t _ => pow_mem_monomials (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.var_mem_monomials L Fm hc hz h₁ hz1 t) h1 (e t))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_mul (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a b : B.K} (ha : B.IsStable (principalIdeal a)) (hb : B.IsStable (principalIdeal b)) : B.IsStable (principalIdeal (a * b)) := by
  rw [principalIdeal_mul]; exact ((C.see.st B).2.2 _ _ ha hb).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_one (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : B.IsStable (principalIdeal (1 : B.K)) := by
  rw [principalIdeal_one]; exact (C.see.st B).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_pow (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a : B.K} (ha : B.IsStable (principalIdeal a)) (n : ℕ) : B.IsStable (principalIdeal (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_one C
  | succ n ih => rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_mul C ih ha

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_prod_pow (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (e : ι → ℕ) : B.IsStable (principalIdeal (∏ t, v t ^ e t)) :=
  Finset.prod_induction _ (fun x => B.IsStable (principalIdeal x)) (fun _ _ => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_mul C) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_one C)
    (fun t _ => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_pow C ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 t).1 (e t))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mem_monomials_of_pullback_eq_spanIn_singleton (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {y : Subalgebra k A.K} (hy : BirationalAlgebra.IsLocalSubalgebra y)
    {R₀} (h₀ : R₀ ∈ A.space) (hy0 : Desingularization.LogRegularModels.Dominates y R₀) {b : A.K} (hb : Desingularization.LogRegularModels.pullback A.space J y = Desingularization.LogRegularModels.spanIn y {b}) (hb0 : b ≠ 0) :
    b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y := by
  have e := L.idls.pull_at (J := J) A.F.var h₀ hy hy0
  have hby : b ∈ y := by
    have : b ∈ Desingularization.LogRegularModels.pullback A.space J y := by rw [hb]; exact mem_spanIn_singleton_self y b
    rw [e] at this
    exact spanIn_subset_of_subset (fun f hf => hy0.1 (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.apply_subset_of_isCoherentIdeal L A.F.var hJ.1 h₀ hf)) this
  refine ⟨hby, hb0, ?_⟩
  show Desingularization.LogRegularModels.pullback A.F.X A.F.π y ⊆ _
  rw [L.idls.pull_at A.F.var h₀ hy hy0]
  apply spanIn_subset_radical_singleton hby
  intro p hp
  have hp' : p ∈ A.uniformizerIdeal R₀ := mem_spanIn_of_mem ⟨R₀, h₀, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.dominates_refl R₀, hp⟩
  obtain ⟨hpR, n, hn⟩ := hJ.2.2 R₀ h₀ hp'
  refine ⟨hy0.1 hpR, n, ?_⟩
  have : p ^ n ∈ Desingularization.LogRegularModels.pullback A.space J y := by rw [e]; exact spanIn_subset_spanIn_of_le hy0.1 hn
  rwa [hb] at this
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
