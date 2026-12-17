import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) {m : Fin r → ℤ} (hm : ∀ D ∉ Dset, m D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m ∈ R := by
  classical
  have hτ' : ∀ D', (fun D => if D ∈ Dset then τ D else 1) D' ≠ 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · simp only [if_pos hD']
      exact (hu D' hD').1
    · simp only [if_neg hD']
      exact one_ne_zero
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ' R (· ∈ Dset) (fun D hD => by
    simp only [if_pos hD]
    exact ⟨(hu D hD).2.1, (hu D hD).2.2.1⟩) m hm
  have he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => if D ∈ Dset then τ D else 1) m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ m hm]
  rwa [he] at ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg {τ : Fin r → K} {m : Fin r → ℤ} (h : ∀ D, τ D ≠ 0 ∨ m D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
  rw [single_mul_single, ← Finset.prod_mul_distrib, AddMonoidAlgebra.one_def]
  have e : -(2 • m) + -(2 • -m) = 0 := by rw [smul_neg, neg_neg, neg_add_cancel]
  rw [e]
  congr 1
  refine Finset.prod_eq_one fun D _ => ?_
  rcases h D with h | h
  · simp only [Pi.neg_apply, neg_neg]
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ h)]
  · simp [h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.eq_single_augmentation {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f 0) : f = AddMonoidAlgebra.single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K r f) := by
  have e : f = AddMonoidAlgebra.single 0 (f.coeff 0) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f 0 h
  have e2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K r f = f.coeff 0 := by
    conv_lhs => rw [e]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single _ _
  rw [e2]
  exact e

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.IsSquareDecomposable (X R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  t ∈ X ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree t 0 ∧ ∃ α β : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, α ∈ X ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree α 0 ∧ ∃ hβ : β ∈ R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree β 0 ∧
    (⟨β, hβ⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G ∧ t ^ 2 = α * β

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.isSquareDecomposable_term {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G))
    {a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ X) {w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hwG : w ∈ G) {μ : Fin r → ℤ} (hμ : μ ∈ w.coeff.support) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.IsSquareDecomposable X R G (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) 0) := by
  have hwR : w ∈ R := hGR hwG
  have hcw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ ∈ R := hR w hwR μ
  have hcw0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ ≠ 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero (Finsupp.mem_support_iff.1 hμ)
  have hμD : ∀ D ∉ Dset, μ D = 0 := hw _ hcw μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component w μ) hcw0
  have hμD' : ∀ D ∉ Dset, (-μ) D = 0 := fun D hD => by simp [hμD D hD]
  have hτμ : ∀ D, τ D ≠ 0 ∨ μ D = 0 := fun D => by
    by_cases hD : D ∈ Dset
    · exact Or.inl (hu D hD).1
    · exact Or.inr (hμD D hD)
  have hcwI : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ, hcw⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G :=
    hG ⟨w, hwR⟩ (Ideal.subset_span hwG) μ hcw
  have he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) 0 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (-μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous a (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component w μ) 0, zero_sub]
  have hca : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (-μ) ∈ X := hX a ha (-μ)
  refine ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ 0, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (-μ)) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-μ), (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ, ?_, ?_,
    R.mul_mem (R.pow_mem hcw 2) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hμD), ?_, ?_, ?_⟩
  · rw [he]
    exact X.mul_mem hca (hRX hcw)
  · exact X.mul_mem (X.pow_mem hca 2) (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hμD'))
  · have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component a (-μ)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component a (-μ)))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single (-(2 • -μ)) (∏ D, τ D ^ (-((-μ) D))))
    rw [pow_two]
    have e : -μ + -μ + -(2 • -μ) = 0 := by rw [two_smul]; abel
    rw [e] at h1
    exact h1
  · have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component w μ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component w μ))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single (-(2 • μ)) (∏ D, τ D ^ (-(μ D))))
    rw [pow_two]
    have e : μ + μ + -(2 • μ) = 0 := by rw [two_smul]; abel
    rw [e] at h1
    exact h1
  · have htp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ ∈ R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hμD
    have key := Ideal.mul_mem_right ((⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ, hcw⟩ : R) * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ, htp⟩) _ hcwI
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ, R.mul_mem (R.pow_mem hcw 2) htp⟩ : R) =
        (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ, hcw⟩ : R) * ((⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ, hcw⟩ : R) * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ, htp⟩) :=
      Subtype.ext (by simp only [Subalgebra.coe_mul]; ring)
    exact e ▸ key
  · rw [he]
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg hτμ
    calc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (-μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) ^ 2
        = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component a (-μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component w μ) ^ 2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ μ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-μ)) := by rw [h1, mul_one]
      _ = _ := by ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_square_decomposition {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G))
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : z ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}) (hz0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree z 0) :
    z ∈ AddSubmonoid.closure {t | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.IsSquareDecomposable X R G t} := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous z 0 hz0, ← hfg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  have hgi : ((g i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∈ G := (g i).2.1
  rw [Subalgebra.smul_def, smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components ((g i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure ?_
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.isSquareDecomposable_term hRX hX hR hu hw hGR hG (f i).2 hgi hμ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
