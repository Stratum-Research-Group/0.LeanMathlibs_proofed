import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IntegralClosureCoherence
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_idealIntegralClosure_iff_div_mem_normalizedBlowupChart (hB : SpecAxioms k) {A : Subalgebra k K} {S : Set K} (hSf : S.Finite)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) {x : K} : x ∈ idealIntegralClosure A S ↔ ∀ s ∈ S, x / s ∈ normalizedBlowupChart A S s := by
  constructor
  · intro hx s hs
    refine mem_normalization_iff_isIntegral.2 (hB.normal_val.2 fun O hO hAO => ?_)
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
    exact hall x (mem_spanIn_of_mem_idealIntegralClosure hx hO hA)
  · intro h
    refine (mem_idealIntegralClosure_iff_forall_valuation hB).2 fun O hO hAO => ?_
    obtain ⟨g, hgS, hg⟩ := (hB.val hO).2.2 S hSf hne
    have g0 := hnz g hgS
    have hSg : ∀ y ∈ S, y / g ∈ O := fun y hy => by
      have hy' : y ∈ spanIn O S := Submodule.subset_span hy
      rw [hg] at hy'
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
      rw [← ha, smul_eq_mul, mul_div_cancel_right₀ _ g0]; exact a.2
    have hA' : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O :=
      Algebra.adjoin_le (Set.union_subset hAO (by rintro _ ⟨y, hy, rfl⟩; exact hSg y hy))
    have hxg : x / g ∈ O := hB.normal_val.1 (mem_normalization_iff_isIntegral.1 (h g hgS)) O hO hA'
    show x ∈ spanIn O S
    rw [hg]
    exact Submodule.mem_span_singleton.2 ⟨⟨x / g, hxg⟩, by rw [smul_eq_mul, div_mul_cancel₀ _ g0]⟩

theorem piece_mem_idealIntegralClosure_of_sum_mem (hB : SpecAxioms k) (hG : TorusGradingAxioms k) (hN : NormalizedBlowupProperties k) {j : ℕ} {G : TorusGrading k K j} {A : Subalgebra k K}
    {S : Set K} (hA : IsNormalAffineChart A) (hinv : G.IsHomogeneous A) (hSf : S.Finite) (hhom : ∀ f ∈ S, IsHomogeneous G f)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K)
    (hc : ∀ l, c l ∈ G.pc l) (hsum : ∑ l ∈ t, c l ∈ idealIntegralClosure A S) : ∀ l ∈ t, c l ∈ idealIntegralClosure A S := by
  intro l hl
  rw [mem_idealIntegralClosure_iff_div_mem_normalizedBlowupChart hB hSf hnz hne] at hsum ⊢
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

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms
universe u

theorem integralClosureIdealIsHomogeneous_of_axioms (k : Type u) [CommRing k] (hB : SpecAxioms k) (hG : TorusGradingAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) :
    IntegralClosureIdealIsHomogeneous k := by
  intro K _ _ j G W J hJ hJinv A hA hinv hAW
  obtain ⟨S, hSf, ⟨hSA, hgen⟩, hhom, hnz, hne⟩ := hI.inv_fin hJ hJinv hA hinv hAW
  have hNA : IsNormal A := hA.2.2
  have hsub : idealIntegralClosure A S ⊆ A := fun x hx => (idealIntegralClosure_subset_radicalIn_of_isNormal hB hNA hSA hx).1
  have key : idealIntegralClosure A S ⊆ spanIn A {f | f ∈ idealIntegralClosure A S ∧ IsHomogeneous G f} := by
    intro f hf
    obtain ⟨t, c, hc, rfl⟩ := hG.decomp hinv (hsub hf)
    have hc' := piece_mem_idealIntegralClosure_of_sum_mem hB hG hN hA hinv hSf hhom hnz hne t c (fun l => (hc l).1) hf
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hc' l hl, l, (hc l).1⟩
  refine ⟨{f | f ∈ idealIntegralClosure A S ∧ IsHomogeneous G f}, fun f hf => hsub hf.1, fun f hf => hf.2, fun R hR => ?_⟩
  have hloc := (hB.spec_iff.1 hR).2
  show idealIntegralClosure R (J R) = spanIn R _
  rw [hgen R hR, (spanIn_idealIntegralClosure_eq_and_idempotent hB).2.1, idealIntegralClosure_eq_spanIn_of_isLocalizationOf hB hloc]
  refine Set.Subset.antisymm ?_ (Submodule.span_mono fun f hf => hf.1)
  exact Submodule.span_le.2 fun f hf => mem_of_mem_span_of_subset hloc.1 Submodule.subset_span f (key hf)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
