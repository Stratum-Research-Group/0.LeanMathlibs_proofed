import Desingularization.SemistableReduction.LogChartAlgebra.SaturationAddSubmonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.SaturationSubmonoid
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  have h : laurentMonomial e (a - b) * laurentMonomial e b = laurentMonomial e a := by rw [← laurentMonomial_add, sub_add_cancel]
  have hb : laurentMonomial e b ≠ 0 := by unfold laurentMonomial; exact Units.ne_zero _
  rw [eq_div_iff hb, h]

theorem laurentMonomial_nsmul (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem isIntegral_of_mem {S : Subalgebra k K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (A := K) (x := ⟨x, hx⟩)

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.SaturationSubmonoid

namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.SaturationSubmonoid
universe u

theorem normalizedBlowupChartEqAdjoinSaturation_of_saturated (k : Type u) [Field k] (hCS : LogChartSaturatedExtension k) : NormalizedBlowupChartEqAdjoinSaturation k := by
  intro K _ _ π A r c d e Q y W a₀ Γ j hlog hΓ hΓQ hj
  refine ⟨saturationAddSubmonoid Q Γ j, rfl, saturationAddSubmonoid_fg Q Γ j hlog.2.1 hΓ, ?_⟩
  set B0 : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / laurentMonomial e j) '' (laurentMonomial e '' Γ)) with hB0
  set B : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ saturationAddSubmonoid Q Γ j, f = laurentMonomial e a}) with hB
  have hN : IsNormal B := (hCS K π (fun _ => {laurentMonomial e a₀}) A r c d e Q (saturationAddSubmonoid Q Γ j) y W a₀ hlog (le_saturationAddSubmonoid _ _ _)
    (saturationAddSubmonoid_fg Q Γ j hlog.2.1 hΓ) (mem_saturationAddSubmonoid_of_nsmul_mem _ _ _) (fun _ _ => rfl)).1
  have hB0B : B0 ≤ B := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)) ?_)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨g - j, sub_mem_saturationAddSubmonoid Q j hg, (laurentMonomial_sub e g j).symm⟩)
  have hQA : ∀ a ∈ Q, laurentMonomial e a ∈ A := by
    intro a ha
    obtain ⟨hPA, -⟩ := hlog.2.2.2.2.1
    exact hPA (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨a, ha, rfl⟩)))
  have hclos : ∀ b ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ), laurentMonomial e b ∈ B0 := by
    intro b hb
    induction hb using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨g, hg, rfl⟩
      · exact Algebra.subset_adjoin (Set.mem_union_left _ (hQA x hx))
      · rw [laurentMonomial_sub]
        exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨laurentMonomial e g, Set.mem_image_of_mem _ hg, rfl⟩)
    | zero => rw [laurentMonomial_zero]; exact one_mem _
    | add x y _ _ hx hy => rw [laurentMonomial_add]; exact mul_mem hx hy
  show Desingularization.LogRegularModels.normalization B0 = B
  apply le_antisymm
  · exact Algebra.adjoin_le fun x hx => hN x (isIntegral_of_le hB0B hx)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx
      exact Algebra.subset_adjoin (isIntegral_of_mem (Algebra.subset_adjoin (Set.mem_union_left _ hx)))
    · rintro _ ⟨a, haM, rfl⟩
      obtain ⟨n, hn, ha⟩ : a ∈ saturationAddDifferences Q Γ j := haM
      apply Algebra.subset_adjoin
      have h1 : laurentMonomial e a ^ n ∈ B0 := by rw [← laurentMonomial_nsmul]; exact hclos _ ha
      exact IsIntegral.of_pow hn (isIntegral_of_mem h1)

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
