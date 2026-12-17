import Desingularization.SemistableReduction.SeriesFamilies.FiniteAdjoinUnion
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem addMonoidHom_eq_sum_smul_single {n : ℕ} {G : Type*} [AddCommGroup G] (F : (Fin n → ℤ) →+ G) (a : Fin n → ℤ) :
    F a = ∑ j, a j • F (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_zsmul]
  congr 1
  ext l
  by_cases h : l = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem rank_add_eq_of_ker_equiv {r c r₀ f : ℕ} (wt : ExponentLattice r c →+ ℤ) (m₁ : ExponentLattice r c) (hm : wt m₁ = 1)
    (ψ : wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ)) : r₀ + f = r + c := by
  let e1 : ExponentLattice r c ≃+ wt.ker × ℤ :=
    { toFun := fun x => (⟨x - wt x • m₁, by
          rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hm, smul_eq_mul, mul_one, sub_self]⟩, wt x)
      invFun := fun p => (p.1 : ExponentLattice r c) + p.2 • m₁
      left_inv := fun x => by
        show x - wt x • m₁ + wt x • m₁ = x
        abel
      right_inv := fun p => by
        have hp : wt (p.1 : ExponentLattice r c) = 0 := p.1.2
        have hw : wt ((p.1 : ExponentLattice r c) + p.2 • m₁) = p.2 := by
          rw [map_add, map_zsmul, hp, hm, smul_eq_mul, mul_one, zero_add]
        refine Prod.ext (Subtype.ext ?_) hw
        show (p.1 : ExponentLattice r c) + p.2 • m₁ - wt ((p.1 : ExponentLattice r c) + p.2 • m₁) • m₁ = p.1
        rw [hw]
        abel
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (map_add wt x y)
        show (x + y) - wt (x + y) • m₁ = (x - wt x • m₁) + (y - wt y • m₁)
        rw [map_add, add_smul]
        abel }
  let L : ExponentLattice r c ≃ₗ[ℤ] (((Fin r₀ → ℤ) × (Fin f → ℤ)) × ℤ) :=
    (e1.trans (AddEquiv.prodCongr ψ (AddEquiv.refl ℤ))).toIntLinearEquiv
  have h := L.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
  omega

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem inj (i : K →ₐ[k] K') : Function.Injective i := fun _ _ h => i.toRingHom.injective h

noncomputable def weightZeroCharacter (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : K :=
  Classical.choose (D.hwt (x : ExponentLattice D.r D.c))

theorem apply_weightZeroCharacter (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : i (weightZeroCharacter D x) = D.χ x := by
  have h : D.χ x = i (weightZeroCharacter D x) * μ ^ D.wt (x : ExponentLattice D.r D.c) :=
    Classical.choose_spec (D.hwt (x : ExponentLattice D.r D.c))
  have hx : D.wt (x : ExponentLattice D.r D.c) = 0 := x.2
  rw [hx, zpow_zero, mul_one] at h
  exact h.symm

theorem weightZeroCharacter_zero (D : HomogeneousLogCoordinates i μ M g R') : weightZeroCharacter D 0 = 1 := by
  apply inj i
  rw [apply_weightZeroCharacter, map_one]
  simpa using D.char.1

theorem weightZeroCharacter_add (D : HomogeneousLogCoordinates i μ M g R') (x y : D.wt.ker) :
    weightZeroCharacter D (x + y) = weightZeroCharacter D x * weightZeroCharacter D y := by
  apply inj i
  rw [apply_weightZeroCharacter, map_mul, apply_weightZeroCharacter, apply_weightZeroCharacter]
  simpa using D.char.2.1 x y

theorem weightZeroCharacter_ne_zero (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : weightZeroCharacter D x ≠ 0 := by
  intro h
  have := weightZeroCharacter_add D x (-x)
  rw [add_neg_cancel, weightZeroCharacter_zero, h, zero_mul] at this
  exact one_ne_zero this

noncomputable def weightZeroCharacterUnits (D : HomogeneousLogCoordinates i μ M g R') : D.wt.ker →+ Additive Kˣ where
  toFun x := Additive.ofMul (Units.mk0 (weightZeroCharacter D x) (weightZeroCharacter_ne_zero D x))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [weightZeroCharacter_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    ext
    simp [weightZeroCharacter_add]

noncomputable def unitCoord (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin r₀) : Kˣ :=
  Units.mk0 (weightZeroCharacter D (ψ.symm (Pi.single j 1, 0))) (weightZeroCharacter_ne_zero D _)

noncomputable def regularCoord (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin f) : K :=
  weightZeroCharacter D (ψ.symm (0, Pi.single j 1))

theorem weightZeroCharacter_symm_fst (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) : weightZeroCharacter D (ψ.symm (a, 0)) = LogCharts.laurentMonomial (unitCoord D ψ) a := by
  let F : (Fin r₀ → ℤ) →+ Additive Kˣ :=
    (weightZeroCharacterUnits D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have h1 : weightZeroCharacter D (ψ.symm (a, 0)) = ((Additive.toMul (F a) : Kˣ) : K) := rfl
  rw [h1, addMonoidHom_eq_sum_smul_single F a, toMul_sum]
  unfold LogCharts.laurentMonomial
  congr 1

theorem weightZeroCharacter_symm_snd (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (n : Fin f → ℕ) : weightZeroCharacter D (ψ.symm (0, fun j => (n j : ℤ))) = ∏ j, regularCoord D ψ j ^ n j := by
  let F : (Fin f → ℤ) →+ Additive Kˣ :=
    (weightZeroCharacterUnits D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  have h1 : weightZeroCharacter D (ψ.symm (0, fun j => (n j : ℤ))) =
      ((Additive.toMul (F (fun j => (n j : ℤ))) : Kˣ) : K) := rfl
  rw [h1, addMonoidHom_eq_sum_smul_single F, toMul_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toMul_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem weightZeroCharacter_symm_mk (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) (n : Fin f → ℕ) :
    weightZeroCharacter D (ψ.symm (a, fun j => (n j : ℤ))) = LogCharts.laurentMonomial (unitCoord D ψ) a * ∏ j, regularCoord D ψ j ^ n j := by
  have : ((a, fun j => (n j : ℤ)) : (Fin r₀ → ℤ) × (Fin f → ℤ)) =
      (a, 0) + (0, fun j => (n j : ℤ)) := by
    simp
  rw [this, map_add, weightZeroCharacter_add, weightZeroCharacter_symm_fst, weightZeroCharacter_symm_snd]
end
end Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
