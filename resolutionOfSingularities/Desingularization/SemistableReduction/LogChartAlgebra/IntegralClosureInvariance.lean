import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureNormBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_integralClosure_iff_div_mem_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {S : Set K} (hSf : S.Finite)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) {x : K} : x ∈ Desingularization.LogRegularModels.integralClosureIdeal A S ↔ ∀ s ∈ S, x / s ∈ normalizedBlowupChart A S s := by
  constructor
  · intro hx s hs
    refine mem_normalization_iff.2 (hB.normal_val.2 fun O hO hAO => ?_)
    have hA : A ≤ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inl hy))
    have hSs : ∀ y ∈ S, y / s ∈ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩))
    have hall : ∀ y ∈ Submodule.span O S, y / s ∈ O := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hSs y hy
      | zero => simp
      | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
      | smul r a _ ha =>
        show (r : K) * a / s ∈ O
        rw [mul_div_assoc]; exact mul_mem r.2 ha
    exact hall x (mem_span_of_mem_integralClosure_of_le hx hO hA)
  · intro h
    refine (mem_integralClosure_iff_forall_valuation hB).2 fun O hO hAO => ?_
    obtain ⟨g, hgS, hg⟩ := (hB.val hO).2.2 S hSf hne
    have g0 := hnz g hgS
    have hSg : ∀ y ∈ S, y / g ∈ O := fun y hy => by
      have hy' : y ∈ Desingularization.LogRegularModels.spanIn O S := Submodule.subset_span hy
      rw [hg] at hy'
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
      rw [← ha, smul_eq_mul, mul_div_cancel_right₀ _ g0]; exact a.2
    have hA' : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O :=
      Algebra.adjoin_le (Set.union_subset hAO (by rintro _ ⟨y, hy, rfl⟩; exact hSg y hy))
    have hxg : x / g ∈ O := hB.normal_val.1 (mem_normalization_iff.1 (h g hgS)) O hO hA'
    show x ∈ Desingularization.LogRegularModels.spanIn O S
    rw [hg]
    exact Submodule.mem_span_singleton.2 ⟨⟨x / g, hxg⟩, by rw [smul_eq_mul, div_mul_cancel₀ _ g0]⟩

theorem homogeneousComponent_mem_integralClosure (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupChartDescription k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K}
    {S : Set K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hinv : G.IsInvariant A) (hSf : S.Finite) (hhom : ∀ f ∈ S, IsHomogeneous G f)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K)
    (hc : ∀ l, c l ∈ G.pc l) (hsum : ∑ l ∈ t, c l ∈ Desingularization.LogRegularModels.integralClosureIdeal A S) : ∀ l ∈ t, c l ∈ Desingularization.LogRegularModels.integralClosureIdeal A S := by
  intro l hl
  rw [mem_integralClosure_iff_div_mem_normalizedBlowupChart hB hSf hnz hne] at hsum ⊢
  intro s hs
  obtain ⟨d, hd⟩ := hhom s hs
  have hinvB := (hN.blc_chart hA hSf).2 G hinv hhom ⟨d, hd⟩
  have hcomp := hG.comp (A := normalizedBlowupChart A S s) (S := {1}) (t.image fun l => l - d)
    (fun l => c (l + d) * s⁻¹) hinvB (by rintro f rfl; exact ⟨0, G.one⟩)
    (fun l => by
      have := G.mul _ _ _ _ (hc (l + d)) (G.inv d s hd)
      rwa [add_neg_cancel_right] at this)
    (by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h), spanIn_singleton_one]
      simp only [sub_add_cancel]
      rw [← Finset.sum_mul]
      have := hsum s hs
      rw [div_eq_mul_inv] at this
      exact this)
    (l - d) (Finset.mem_image_of_mem _ hl)
  rw [spanIn_singleton_one] at hcomp
  simp only [sub_add_cancel] at hcomp
  rw [div_eq_mul_inv]
  exact hcomp

end Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties

namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
universe u

theorem integralClosureInvariant_of_normalizedBlowupChartDescription (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) :
    IntegralClosureInvariant k := by
  intro K _ _ j G W J hJ hJinv A hA hinv hAW
  obtain ⟨S, hSf, ⟨hSA, hgen⟩, hhom, hnz, hne⟩ := hI.inv_fin hJ hJinv hA hinv hAW
  have hNA : IsNormal A := hA.2.2
  have hsub : Desingularization.LogRegularModels.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosure_subset_radical_of_isNormal hB hNA hSA hx).1
  have key : Desingularization.LogRegularModels.integralClosureIdeal A S ⊆ Desingularization.LogRegularModels.spanIn A {f | f ∈ Desingularization.LogRegularModels.integralClosureIdeal A S ∧ IsHomogeneous G f} := by
    intro f hf
    obtain ⟨t, c, hc, rfl⟩ := hG.decomp hinv (hsub hf)
    have hc' := homogeneousComponent_mem_integralClosure hB hG hN hA hinv hSf hhom hnz hne t c (fun l => (hc l).1) hf
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hc' l hl, l, (hc l).1⟩
  refine ⟨{f | f ∈ Desingularization.LogRegularModels.integralClosureIdeal A S ∧ IsHomogeneous G f}, fun f hf => hsub hf.1, fun f hf => hf.2, fun R hR => ?_⟩
  have hloc := (hB.spec_iff.1 hR).2
  show Desingularization.LogRegularModels.integralClosureIdeal R (J R) = Desingularization.LogRegularModels.spanIn R _
  rw [hgen R hR, (span_integralClosure_eq hB).2.1, integralClosure_eq_span_of_isLocalizationOf hB hloc]
  refine Set.Subset.antisymm ?_ (Submodule.span_mono fun f hf => hf.1)
  exact Submodule.span_le.2 fun f hf => mem_of_mem_span_of_le hloc.1 Submodule.subset_span f (key hf)

end Desingularization.SemistableReduction.BirationalAlgebra
