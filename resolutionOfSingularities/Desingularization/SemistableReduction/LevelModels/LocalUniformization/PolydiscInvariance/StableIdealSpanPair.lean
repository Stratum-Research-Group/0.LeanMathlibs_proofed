import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

theorem zpow_mul_pow_toNat_neg_sub {K : Type u} [Field K] {x : K} (hx : x ≠ 0) (n n' : ℤ) :
    x ^ n * x ^ (-(n - n')).toNat = x ^ n' * x ^ (n - n').toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 1
  rcases le_total n n' with h | h
  · rw [Int.toNat_of_nonneg (by omega), Int.toNat_eq_zero.2 (by omega)]
    push_cast
    ring
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ n - n'),
      Int.toNat_eq_zero.2 (by omega : -(n - n') ≤ 0)]
    push_cast
    ring

theorem prod_zpow_mul_prod_pow_toNat_neg_sub {K : Type u} [Field K] {ι : Type} [Fintype ι] {x : ι → K} (hx : ∀ t, x t ≠ 0) (n n' : ι → ℤ) :
    (∏ t, x t ^ n t) * (∏ t, x t ^ (-(n t - n' t)).toNat) = (∏ t, x t ^ n' t) * ∏ t, x t ^ (n t - n' t).toNat := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun t _ => zpow_mul_pow_toNat_neg_sub (hx t) (n t) (n' t))

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_isStableIdeal_pullback_eq_span_pair (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hMonomialQuotientStableIdeals : BallFamilies.MonomialIsQuotientOfStableIdeals vk) (hc : IsCube A B i v N)
    {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {y : Subalgebra vk.integer A.K} (hy : y ∈ normalizedBlowup A.variety s) {f f' : B.K}
    (hf : ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (hf' : ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f' = i a / i b * ∏ t, v t ^ n t) :
    ∃ P, B.IsStableIdeal P ∧ ∀ z : Subalgebra vk.integer B.K, CommutativeAlgebra.IsLocalSubalgebra z → (∃ R ∈ B.variety, Dominates z R) → Dominates z (y.map (i.restrictScalars vk.integer)) →
      ∃ g h, g ∈ monomials B.boundaryIdeal z ∧ h ∈ monomials B.boundaryIdeal z ∧ pullback B.variety P z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {g, h} ∧
        (∀ r ∈ z, h = r * g → f' / f ∈ z) ∧ (∀ r ∈ z, g = r * h → f / f' ∈ z) := by
  obtain ⟨a, ha, b, hb, n, rfl⟩ := hf
  obtain ⟨a', ha', b', hb', n', rfl⟩ := hf'
  obtain ⟨R₀, h₀, j, -, -, Ay, -, hAy, hy0⟩ := id hy
  have hyl : CommutativeAlgebra.IsLocalSubalgebra y := (L.base.spec_iff.1 hAy).1
  have hm1 := mul_mem_monomials ha hb'
  have hm2 := mul_mem_monomials hb ha'
  obtain ⟨I1, J1, c1, hI1, hJ1, hc1, eI1, eJ1⟩ := hMonomialQuotientStableIdeals A s hs y hy _ hm1
  obtain ⟨I2, J2, c2, hI2, hJ2, hc2, eI2, eJ2⟩ := hMonomialQuotientStableIdeals A s hs y hy _ hm2
  have mc1 := mem_monomials_of_pullback_eq_span_singleton L hJ1.1 hyl h₀ hy0 eJ1 hc1
  have mc2 := mem_monomials_of_pullback_eq_span_singleton L hJ2.1 hyl h₀ hy0 eJ2 hc2
  have popsA := L.idls.pull_ops (I := I1) (J := J2) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have popsA' := L.idls.pull_ops (I := I2) (J := J1) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have eIa : pullback A.variety (idealMul I1 J2) y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {a * b' * c1 * c2} := by
    rw [popsA.1, idealMul_apply_of_eq_span eI1 eJ2, Set.singleton_mul_singleton]
  have eIb : pullback A.variety (idealMul I2 J1) y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {b * a' * c2 * c1} := by
    rw [popsA'.1, idealMul_apply_of_eq_span eI2 eJ1, Set.singleton_mul_singleton]
  have hα : a * b' * c1 * c2 ∈ monomials A.boundaryIdeal y := mul_mem_monomials (mul_mem_monomials hm1 mc1) mc2
  have hβ : b * a' * c2 * c1 ∈ monomials A.boundaryIdeal y := mul_mem_monomials (mul_mem_monomials hm2 mc2) mc1
  have stA := C.see.st A
  have stB := C.see.st B
  have cf := Fm.cube_properties A B i ι v N hc
  set ep : ι → ℕ := fun t => (n t - n' t).toNat
  set em : ι → ℕ := fun t => (-(n t - n' t)).toNat
  have pIa : B.IsStableIdeal (pullbackIdeal i A.variety (idealMul I1 J2)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI1 hJ2).1
  have pIb : B.IsStableIdeal (pullbackIdeal i A.variety (idealMul I2 J1)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI2 hJ1).1
  refine ⟨idealAdd (idealMul (pullbackIdeal i A.variety (idealMul I1 J2)) (principalIdeal (∏ t, v t ^ ep t)))
    (idealMul (pullbackIdeal i A.variety (idealMul I2 J1)) (principalIdeal (∏ t, v t ^ em t))),
    (stB.2.2 _ _ (stB.2.2 _ _ pIa (isStableIdeal_principalIdeal_prod_pow Fm C hc ep)).1 (stB.2.2 _ _ pIb (isStableIdeal_principalIdeal_prod_pow Fm C hc em)).1).2.1, ?_⟩
  rintro z hz ⟨R₁, h₁, hz1⟩ hzy
  have hd0 : Dominates z (R₀.map (i.restrictScalars vk.integer)) := dominates_trans hzy (dominates_map i hy0)
  have pops := fun I J => L.idls.pull_ops (W := B.variety) (I := I) (J := J) B.F.var hz ⟨R₁, h₁, hz1⟩
  have e1 : pullback B.variety (pullbackIdeal i A.variety (idealMul I1 J2)) z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {i (a * b' * c1 * c2)} := by
    rw [pullback_pullbackIdeal_apply_of_isCube L hc hz h₁ hz1 h₀ hd0]
    exact span_image_eq_span_singleton_of_eq i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIa)
  have e2 : pullback B.variety (pullbackIdeal i A.variety (idealMul I2 J1)) z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {i (b * a' * c2 * c1)} := by
    rw [pullback_pullbackIdeal_apply_of_isCube L hc hz h₁ hz1 h₀ hd0]
    exact span_image_eq_span_singleton_of_eq i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIb)
  refine ⟨i (a * b' * c1 * c2) * ∏ t, v t ^ ep t, i (b * a' * c2 * c1) * ∏ t, v t ^ em t,
    mul_mem_monomials (map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hα) (prod_pow_mem_monomials L Fm hc hz h₁ hz1 ep),
    mul_mem_monomials (map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hβ) (prod_pow_mem_monomials L Fm hc hz h₁ hz1 em), ?_, ?_⟩
  · rw [(pops _ _).2.1, idealAdd_apply_of_eq_span (G := {i (a * b' * c1 * c2) * ∏ t, v t ^ ep t})
      (H := {i (b * a' * c2 * c1) * ∏ t, v t ^ em t})]
    · rfl
    · rw [(pops _ _).1, idealMul_apply_of_eq_span e1 (pullback_principalIdeal_of_dominates h₁ hz1 _), Set.singleton_mul_singleton]
    · rw [(pops _ _).1, idealMul_apply_of_eq_span e2 (pullback_principalIdeal_of_dominates h₁ hz1 _), Set.singleton_mul_singleton]
  · have vt : ∀ t, v t ≠ 0 := fun t => (variable_mem_monomials L Fm hc hz h₁ hz1 t).2.1
    have nz : ∀ x ∈ monomials A.boundaryIdeal y, i x ≠ 0 := fun x hx => by simpa using hx.2.1
    have na := nz a ha
    have nb := nz b hb
    have na' := nz a' ha'
    have nb' := nz b' hb'
    have nc1 := nz c1 mc1
    have nc2 := nz c2 mc2
    have nP : ∀ m : ι → ℤ, (∏ t, v t ^ m t) ≠ 0 :=
      fun m => Finset.prod_ne_zero_iff.2 (fun t _ => zpow_ne_zero _ (vt t))
    have nQ : ∀ m : ι → ℕ, (∏ t, v t ^ m t) ≠ 0 :=
      fun m => Finset.prod_ne_zero_iff.2 (fun t _ => pow_ne_zero _ (vt t))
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
    have ng : g ≠ 0 := mul_ne_zero (by
      simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero na nb') nc1) nc2) (nQ ep)
    have nh : h ≠ 0 := mul_ne_zero (by
      simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero nb na') nc2) nc1) (nQ em)
    refine ⟨fun r hr e => ?_, fun r hr e => ?_⟩
    · have : F' = r * F := by
        apply mul_right_cancel₀ ng
        rw [← key, e]; ring
      rw [this, mul_div_assoc, div_self nF, mul_one]
      exact hr
    · have : F = r * F' := by
        apply mul_right_cancel₀ nh
        rw [key, e]; ring
      rw [this, mul_div_assoc, div_self nF', mul_one]
      exact hr
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
