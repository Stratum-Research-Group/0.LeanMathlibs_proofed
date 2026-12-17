import Desingularization.SemistableReduction.PolydiscInvariance.StablePullbackOfPair
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.StablePrincipalIdeals
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isStable_pullback_eq_spanIn_pair (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hMonomialIsQuotientOfStable : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialIsQuotientOfStable k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N)
    {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {y : Subalgebra k A.K} (hy : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) {f f' : B.K}
    (hf : ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (hf' : ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ n : ι → ℤ, f' = i a / i b * ∏ t, v t ^ n t) :
    ∃ P, B.IsStable P ∧ ∀ z : Subalgebra k B.K, BirationalAlgebra.IsLocalSubalgebra z → (∃ R ∈ B.space, Desingularization.LogRegularModels.Dominates z R) → Desingularization.LogRegularModels.Dominates z (y.map i) →
      ∃ g h, g ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z ∧ h ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal z ∧ Desingularization.LogRegularModels.pullback B.space P z = Desingularization.LogRegularModels.spanIn z {g, h} ∧
        (∀ r ∈ z, h = r * g → f' / f ∈ z) ∧ (∀ r ∈ z, g = r * h → f / f' ∈ z) := by
  obtain ⟨a, ha, b, hb, n, rfl⟩ := hf
  obtain ⟨a', ha', b', hb', n', rfl⟩ := hf'
  obtain ⟨R₀, h₀, j, -, -, Ay, -, hAy, hy0⟩ := id hy
  have hyl : BirationalAlgebra.IsLocalSubalgebra y := (L.base.spec_iff.1 hAy).1
  have hm1 := mul_mem_monomials ha hb'
  have hm2 := mul_mem_monomials hb ha'
  obtain ⟨I1, J1, c1, hI1, hJ1, hc1, eI1, eJ1⟩ := hMonomialIsQuotientOfStable A s hs y hy _ hm1
  obtain ⟨I2, J2, c2, hI2, hJ2, hc2, eI2, eJ2⟩ := hMonomialIsQuotientOfStable A s hs y hy _ hm2
  have mc1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mem_monomials_of_pullback_eq_spanIn_singleton L hJ1.1 hyl h₀ hy0 eJ1 hc1
  have mc2 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mem_monomials_of_pullback_eq_spanIn_singleton L hJ2.1 hyl h₀ hy0 eJ2 hc2
  have popsA := L.idls.pull_ops (I := I1) (J := J2) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have popsA' := L.idls.pull_ops (I := I2) (J := J1) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have eIa : Desingularization.LogRegularModels.pullback A.space (mulIdeal I1 J2) y = Desingularization.LogRegularModels.spanIn y {a * b' * c1 * c2} := by
    rw [popsA.1, mulIdeal_apply_eq_spanIn_mul eI1 eJ2, Set.singleton_mul_singleton]
  have eIb : Desingularization.LogRegularModels.pullback A.space (mulIdeal I2 J1) y = Desingularization.LogRegularModels.spanIn y {b * a' * c2 * c1} := by
    rw [popsA'.1, mulIdeal_apply_eq_spanIn_mul eI2 eJ1, Set.singleton_mul_singleton]
  have hα : a * b' * c1 * c2 ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y := mul_mem_monomials (mul_mem_monomials hm1 mc1) mc2
  have hβ : b * a' * c2 * c1 ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y := mul_mem_monomials (mul_mem_monomials hm2 mc2) mc1
  have stA := C.see.st A
  have stB := C.see.st B
  have cf := Fm.cubeProperties A B i ι v N hc
  set ep : ι → ℕ := fun t => (n t - n' t).toNat
  set em : ι → ℕ := fun t => (-(n t - n' t)).toNat
  have pIa : B.IsStable (pullAlong i A.space (mulIdeal I1 J2)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI1 hJ2).1
  have pIb : B.IsStable (pullAlong i A.space (mulIdeal I2 J1)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI2 hJ1).1
  refine ⟨addIdeal (mulIdeal (pullAlong i A.space (mulIdeal I1 J2)) (principalIdeal (∏ t, v t ^ ep t)))
    (mulIdeal (pullAlong i A.space (mulIdeal I2 J1)) (principalIdeal (∏ t, v t ^ em t))),
    (stB.2.2 _ _ (stB.2.2 _ _ pIa (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_prod_pow Fm C hc ep)).1 (stB.2.2 _ _ pIb (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_prod_pow Fm C hc em)).1).2.1, ?_⟩
  rintro z hz ⟨R₁, h₁, hz1⟩ hzy
  have hd0 : Desingularization.LogRegularModels.Dominates z (R₀.map i) := dominates_trans hzy (dominates_map i hy0)
  have pops := fun I J => L.idls.pull_ops (W := B.space) (I := I) (J := J) B.F.var hz ⟨R₁, h₁, hz1⟩
  have e1 : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal I1 J2)) z = Desingularization.LogRegularModels.spanIn z {i (a * b' * c1 * c2)} := by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.pullback_pullAlong_apply_eq_spanIn_image L hc hz h₁ hz1 h₀ hd0]
    exact spanIn_image_eq_singleton_of_spanIn_eq_singleton i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIa)
  have e2 : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal I2 J1)) z = Desingularization.LogRegularModels.spanIn z {i (b * a' * c2 * c1)} := by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.pullback_pullAlong_apply_eq_spanIn_image L hc hz h₁ hz1 h₀ hd0]
    exact spanIn_image_eq_singleton_of_spanIn_eq_singleton i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIb)
  refine ⟨i (a * b' * c1 * c2) * ∏ t, v t ^ ep t, i (b * a' * c2 * c1) * ∏ t, v t ^ em t,
    mul_mem_monomials (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hα) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.prod_pow_mem_monomials L Fm hc hz h₁ hz1 ep),
    mul_mem_monomials (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hβ) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.prod_pow_mem_monomials L Fm hc hz h₁ hz1 em), ?_, ?_⟩
  · rw [(pops _ _).2.1, addIdeal_apply_eq_spanIn_union (G := {i (a * b' * c1 * c2) * ∏ t, v t ^ ep t}) (H := {i (b * a' * c2 * c1) * ∏ t, v t ^ em t})]
    · rfl
    · rw [(pops _ _).1, mulIdeal_apply_eq_spanIn_mul e1 (pullback_principalIdeal_apply h₁ hz1 _), Set.singleton_mul_singleton]
    · rw [(pops _ _).1, mulIdeal_apply_eq_spanIn_mul e2 (pullback_principalIdeal_apply h₁ hz1 _), Set.singleton_mul_singleton]
  · have vt : ∀ t, v t ≠ 0 := fun t => (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.var_mem_monomials L Fm hc hz h₁ hz1 t).2.1
    have nz : ∀ x ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, i x ≠ 0 := fun x hx => by simpa using hx.2.1
    have na := nz a ha; have nb := nz b hb; have na' := nz a' ha'; have nb' := nz b' hb'
    have nc1 := nz c1 mc1; have nc2 := nz c2 mc2
    have nP : ∀ m : ι → ℤ, (∏ t, v t ^ m t) ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 (fun t _ => zpow_ne_zero _ (vt t))
    have nQ : ∀ m : ι → ℕ, (∏ t, v t ^ m t) ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 (fun t _ => pow_ne_zero _ (vt t))
    have hsw := prod_zpow_mul_prod_pow_toNat_neg_sub vt n n'
    set F := i a / i b * ∏ t, v t ^ n t with hF
    set F' := i a' / i b' * ∏ t, v t ^ n' t with hF'
    set g := i (a * b' * c1 * c2) * ∏ t, v t ^ ep t with hg
    set h := i (b * a' * c2 * c1) * ∏ t, v t ^ em t with hh
    have key : F * h = F' * g := by
      have l1 : F * h = (i a * i a' * i c1 * i c2) * ((∏ t, v t ^ n t) * ∏ t, v t ^ em t) := by
        rw [hF, hh]; simp only [map_mul]; field_simp
      have l2 : F' * g = (i a * i a' * i c1 * i c2) * ((∏ t, v t ^ n' t) * ∏ t, v t ^ ep t) := by
        rw [hF', hg]; simp only [map_mul]; field_simp
      rw [l1, l2, hsw]
    have nF : F ≠ 0 := mul_ne_zero (div_ne_zero na nb) (nP n)
    have nF' : F' ≠ 0 := mul_ne_zero (div_ne_zero na' nb') (nP n')
    have ng : g ≠ 0 := mul_ne_zero (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero na nb') nc1) nc2) (nQ ep)
    have nh : h ≠ 0 := mul_ne_zero (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero nb na') nc2) nc1) (nQ em)
    refine ⟨fun r hr e => ?_, fun r hr e => ?_⟩
    · have : F' = r * F := by
        apply mul_right_cancel₀ ng
        rw [← key, e]; ring
      rw [this, mul_div_assoc, div_self nF, mul_one]; exact hr
    · have : F = r * F' := by
        apply mul_right_cancel₀ nh
        rw [key, e]; ring
      rw [this, mul_div_assoc, div_self nF', mul_one]; exact hr
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
