import Desingularization.LogResolution.TorusFamilies.FiniteSubsetAdjoin
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificQuotientUnramified
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification
universe u

theorem addMonoidHom_apply_eq_sum_single {n : ℕ} {G : Type*} [AddCommGroup G] (F : (Fin n → ℤ) →+ G) (a : Fin n → ℤ) :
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

theorem add_eq_add_of_ker_addEquiv {r c r₀ f : ℕ} (wt : ExponentLattice r c →+ ℤ) (m₁ : ExponentLattice r c) (hm : wt m₁ = 1)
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

noncomputable def kernelCharacter (D : HomogeneousLogCoords i μ M g R') (x : D.wt.ker) : K :=
  Classical.choose (D.hwt (x : ExponentLattice D.r D.c))

theorem map_kernelCharacter_eq_character (D : HomogeneousLogCoords i μ M g R') (x : D.wt.ker) : i (kernelCharacter D x) = D.χ x := by
  have h : D.χ x = i (kernelCharacter D x) * μ ^ D.wt (x : ExponentLattice D.r D.c) :=
    Classical.choose_spec (D.hwt (x : ExponentLattice D.r D.c))
  have hx : D.wt (x : ExponentLattice D.r D.c) = 0 := x.2
  rw [hx, zpow_zero, mul_one] at h
  exact h.symm

theorem kernelCharacter_zero (D : HomogeneousLogCoords i μ M g R') : kernelCharacter D 0 = 1 := by
  apply inj i
  rw [map_kernelCharacter_eq_character, map_one]
  simpa using D.char.1

theorem kernelCharacter_add (D : HomogeneousLogCoords i μ M g R') (x y : D.wt.ker) :
    kernelCharacter D (x + y) = kernelCharacter D x * kernelCharacter D y := by
  apply inj i
  rw [map_kernelCharacter_eq_character, map_mul, map_kernelCharacter_eq_character, map_kernelCharacter_eq_character]
  simpa using D.char.2.1 x y

theorem kernelCharacter_ne_zero (D : HomogeneousLogCoords i μ M g R') (x : D.wt.ker) : kernelCharacter D x ≠ 0 := by
  intro h
  have := kernelCharacter_add D x (-x)
  rw [add_neg_cancel, kernelCharacter_zero, h, zero_mul] at this
  exact one_ne_zero this

noncomputable def kernelCharacterHom (D : HomogeneousLogCoords i μ M g R') : D.wt.ker →+ Additive Kˣ where
  toFun x := Additive.ofMul (Units.mk0 (kernelCharacter D x) (kernelCharacter_ne_zero D x))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [kernelCharacter_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    ext
    simp [kernelCharacter_add]

noncomputable def torusUnit (D : HomogeneousLogCoords i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin r₀) : Kˣ :=
  Units.mk0 (kernelCharacter D (ψ.symm (Pi.single j 1, 0))) (kernelCharacter_ne_zero D _)

noncomputable def freeCoordinate (D : HomogeneousLogCoords i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin f) : K :=
  kernelCharacter D (ψ.symm (0, Pi.single j 1))

theorem kernelCharacter_symm_inl (D : HomogeneousLogCoords i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) : kernelCharacter D (ψ.symm (a, 0)) = LogCharts.laurentMonomial (torusUnit D ψ) a := by
  let F : (Fin r₀ → ℤ) →+ Additive Kˣ :=
    (kernelCharacterHom D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have h1 : kernelCharacter D (ψ.symm (a, 0)) = ((Additive.toMul (F a) : Kˣ) : K) := rfl
  rw [h1, addMonoidHom_apply_eq_sum_single F a, toMul_sum]
  unfold LogCharts.laurentMonomial
  congr 1

theorem kernelCharacter_symm_inr (D : HomogeneousLogCoords i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (n : Fin f → ℕ) : kernelCharacter D (ψ.symm (0, fun j => (n j : ℤ))) = ∏ j, freeCoordinate D ψ j ^ n j := by
  let F : (Fin f → ℤ) →+ Additive Kˣ :=
    (kernelCharacterHom D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  have h1 : kernelCharacter D (ψ.symm (0, fun j => (n j : ℤ))) =
      ((Additive.toMul (F (fun j => (n j : ℤ))) : Kˣ) : K) := rfl
  rw [h1, addMonoidHom_apply_eq_sum_single F, toMul_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toMul_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem kernelCharacter_symm_eq_mul (D : HomogeneousLogCoords i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) (n : Fin f → ℕ) :
    kernelCharacter D (ψ.symm (a, fun j => (n j : ℤ))) = LogCharts.laurentMonomial (torusUnit D ψ) a * ∏ j, freeCoordinate D ψ j ^ n j := by
  have : ((a, fun j => (n j : ℤ)) : (Fin r₀ → ℤ) × (Fin f → ℤ)) =
      (a, 0) + (0, fun j => (n j : ℤ)) := by
    simp
  rw [this, map_add, kernelCharacter_add, kernelCharacter_symm_inl, kernelCharacter_symm_inr]
end
end Desingularization.LogResolution.Torification.TorificQuotientUnramified
