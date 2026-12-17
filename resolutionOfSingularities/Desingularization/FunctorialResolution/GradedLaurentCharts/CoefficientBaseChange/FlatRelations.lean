import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.FlatRelations
section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.linearMap_finsupp_apply {A S : Type*} [CommRing A] [AddCommGroup S] [Module A S] {n : ℕ}
    (y : (Fin n →₀ A) →ₗ[A] S) (v : Fin n →₀ A) : y v = ∑ l, v l • y (Finsupp.single l 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finsupp.smul_single_one, map_smul]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.flat_linear_relations {A S : Type*} [CommRing A] [CommRing S] (ψ : A →+* S) (hfl : ψ.Flat)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → A) (a' : ι → S)
    (hrel : ∀ i j, ψ (G j) * a' i = ψ (G i) * a' j) :
    ∃ (n : ℕ) (M : Fin n → ι → A) (y : Fin n → S), (∀ l i j, G j * M l i = G i * M l j) ∧
      ∀ i, a' i = ∑ l, ψ (M l i) * y l := by
  letI : Algebra A S := ψ.toAlgebra
  haveI : Module.Flat A S := hfl
  have hsm : ∀ (c : A) (s : S), c • s = ψ c * s := fun c s => by rw [Algebra.smul_def]; rfl
  let f : (ι × ι → A) →ₗ[A] (ι → A) := Fintype.linearCombination A
    (fun p : ι × ι => G p.2 • Pi.single p.1 (1 : A) - G p.1 • Pi.single p.2 1)
  let x : (ι → A) →ₗ[A] S := Fintype.linearCombination A a'
  have hf : ∀ p c, f (Pi.single p c) =
      c • (G p.2 • Pi.single p.1 (1 : A) - G p.1 • Pi.single p.2 1) :=
    fun p c => Fintype.linearCombination_apply_single _ _ _ _
  have hxs : ∀ i c, x (Pi.single i c) = c • a' i :=
    fun i c => Fintype.linearCombination_apply_single _ _ _ _
  have hx : x ∘ₗ f = 0 := by
    refine LinearMap.pi_ext fun p c => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hf, map_smul, map_sub, map_smul, map_smul,
      hxs, hxs, one_smul, one_smul, hsm (G p.2), hsm (G p.1), hrel, sub_self, smul_zero]
  have h := Module.Flat.exists_factorization_of_comp_eq_zero_of_free (R := A) (M := S) hx
  refine h.elim fun n hn => hn.elim fun a ha => ha.elim fun y hy => ?_
  refine ⟨n, fun l i => a (Pi.single i 1) l, fun l => y (Finsupp.single l 1), ?_, ?_⟩
  · intro l i j
    have h0 := congrArg (fun v : Fin n →₀ A => v l)
      (LinearMap.congr_fun hy.2 (Pi.single (i, j) 1))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hf, one_smul, map_sub, map_smul,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact sub_eq_zero.mp h0
  · intro i
    have h1 := LinearMap.congr_fun hy.1 (Pi.single i 1)
    rw [hxs, one_smul, LinearMap.comp_apply, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.linearMap_finsupp_apply] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun l _ => hsm _ _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.FlatRelations
