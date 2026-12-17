import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul {τ : Fin r → K} {m : Fin r → ℤ} (h : ∀ D, τ D ≠ 0 ∨ m D = 0) :
    (∏ D : Fin r, τ D ^ (-((-m) D))) * ∏ D : Fin r, τ D ^ (-(m D)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun D _ => ?_
  rcases h D with h | h
  · rw [Pi.neg_apply, neg_neg, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ h)]
  · simp [h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G, (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X} := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨hx, hRX x.2⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact Submodule.smul_mem _ (⟨a, hRX a.2⟩ : X) hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hg : AddMonoidAlgebra.single n c ∈ X)
    (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X c n G),
      ∃ N : ℕ, (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single n c ^ N ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X} := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, N, y, hy, he⟩ := hx
    exact ⟨N, he ▸ hy⟩
  | zero => exact ⟨0, by rw [Subalgebra.coe_zero, zero_mul]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨N1 + N2, ?_⟩
    have e : ((x + y : X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single n c ^ (N1 + N2) =
        (AddMonoidAlgebra.single n c ^ N2) * ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single n c ^ N1) +
          (AddMonoidAlgebra.single n c ^ N1) * ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single n c ^ N2) := by
      rw [Subalgebra.coe_add, pow_add]; ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨_, X.pow_mem hg N2⟩ : X) h1)
      (Submodule.smul_mem _ (⟨_, X.pow_mem hg N1⟩ : X) h2)
  | smul a x _ hx =>
    obtain ⟨N, h⟩ := hx
    refine ⟨N, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    exact Submodule.smul_mem _ a h

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_span_degreeZeroPart {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C C' : Subalgebra A (FractionRing A)}
    (hle : C ≤ C') (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X)
    {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cπ : FractionRing A} {nπ : Fin r → ℤ}
    {τ : Fin r → FractionRing A} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    (hCX : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C' : Set _))
    {D' : Fin r} (hD' : D' ∉ Dset) (Q' : Ideal C') [hQ : Q'.IsPrime]
    (hJ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D')).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx)) ≤ Q'.comap (Subalgebra.inclusion hle)) :
    ∀ v ∈ Submodule.span X {w | w ∈ dG D' ∧ w ∈ X}, ∀ a ∈ X,
      ∃ q : C', q ∈ Q' ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a * v) 0 = AddMonoidAlgebra.single 0 (q : FractionRing A) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem d hd =>
    intro a ha
    have hdR : d ∈ R := hI.2.2.2.2.2.2.1 D' hD' hd.1
    have hdJ : (⟨d, hdR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D') := Ideal.subset_span hd.1
    have hterm : ∀ μ ∈ d.coeff.support, ∃ q : C', q ∈ Q' ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ = AddMonoidAlgebra.single 0 (q : FractionRing A) := by
      intro μ hμ
      have hμ0 : d.coeff μ ≠ 0 := Finsupp.mem_support_iff.1 hμ
      have hcd : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ ∈ R := hI.1 d hdR μ
      have hwμ : ∀ D ∉ Dset, μ D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem hI hμ0 hcd
      have hwμ' : ∀ D ∉ Dset, (-μ) D = 0 := fun D hD => by rw [Pi.neg_apply, hwμ D hD, neg_zero]
      have hca : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ) ∈ X := hX a ha (0 - μ)
      have hs : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ = AddMonoidAlgebra.single 0 (a.coeff (-μ) * d.coeff μ) := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component; rw [single_mul_single, zero_sub, neg_add_cancel]
      have hsC : a.coeff (-μ) * d.coeff μ ∈ C' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCX (hs ▸ X.mul_mem hca (hRX hcd))
      have hα : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ)) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-μ) =
          AddMonoidAlgebra.single 0 (a.coeff (-μ) ^ 2 * ∏ D : Fin r, τ D ^ (-((-μ) D))) := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component; rw [zero_sub, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
      have hαC : a.coeff (-μ) ^ 2 * ∏ D : Fin r, τ D ^ (-((-μ) D)) ∈ C' :=
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCX (hα ▸ X.mul_mem (X.pow_mem hca 2) (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hwμ')))
      have hβ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ = AddMonoidAlgebra.single 0 (d.coeff μ ^ 2 * ∏ D : Fin r, τ D ^ (-(μ D))) := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
      have hβR : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ ∈ R := R.mul_mem (R.pow_mem hcd 2) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hwμ)
      have hβC : d.coeff μ ^ 2 * ∏ D : Fin r, τ D ^ (-(μ D)) ∈ C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hC (hβ ▸ hβR)
      have hβJ : (⟨_, hβC⟩ : C) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D')).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx)) := by
        rw [Ideal.mem_comap]
        have h1 : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ, hcd⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D') := hI.2.2.2.2.1 D' hD' _ hdJ μ hcd
        have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx) (⟨_, hβC⟩ : C) =
            (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ, hcd⟩ : R) * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ, R.mul_mem hcd (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hwμ)⟩ := by
          apply Subtype.ext
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero_apply, Subalgebra.coe_mul, ← hβ]; ring
        rw [e]; exact Ideal.mul_mem_right _ _ h1
      have hβQ := hJ hβJ
      rw [Ideal.mem_comap] at hβQ
      refine ⟨⟨_, hsC⟩, ?_, by rw [hs]⟩
      have hsq : (⟨_, hsC⟩ : C') ^ 2 = ⟨_, hαC⟩ * Subalgebra.inclusion hle ⟨_, hβC⟩ := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
        have hp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul (τ := τ) (m := μ) (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero hI hwμ D)
        linear_combination (a.coeff (-μ) ^ 2 * d.coeff μ ^ 2) * hp.symm
      exact hQ.mem_of_pow_mem 2 (hsq ▸ Q'.mul_mem_left _ hβQ)
    have hsum : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a * d) 0 = ∑ μ ∈ d.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ := by
      conv_lhs => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components d, Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
      exact Finset.sum_congr rfl fun μ _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous a _ μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component d μ) 0
    rw [hsum]
    have hall : ∀ t : Finset (Fin r → ℤ), t ⊆ d.coeff.support → ∃ q : C', q ∈ Q' ∧
        ∑ μ ∈ t, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (0 - μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component d μ = AddMonoidAlgebra.single 0 (q : FractionRing A) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨0, Q'.zero_mem, by simp⟩
      | insert μ t hμt ih =>
        intro ht
        rw [Finset.sum_insert hμt]
        obtain ⟨q1, hq1, e1⟩ := hterm μ (ht (Finset.mem_insert_self μ t))
        obtain ⟨q2, hq2, e2⟩ := ih (fun μ' hμ' => ht (Finset.mem_insert_of_mem hμ'))
        exact ⟨q1 + q2, Q'.add_mem hq1 hq2, by rw [e1, e2, Subalgebra.coe_add, single_add]⟩
    exact hall _ subset_rfl
  | zero => intro a _; exact ⟨0, Q'.zero_mem, by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component]⟩
  | add x y _ _ hx hy =>
    intro a ha
    obtain ⟨q1, hq1, e1⟩ := hx a ha
    obtain ⟨q2, hq2, e2⟩ := hy a ha
    exact ⟨q1 + q2, Q'.add_mem hq1 hq2, by rw [mul_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add, e1, e2, Subalgebra.coe_add, single_add]⟩
  | smul b x _ hx =>
    intro a ha
    obtain ⟨q, hq, e⟩ := hx (a * b) (X.mul_mem ha b.2)
    refine ⟨q, hq, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc]; exact e

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
