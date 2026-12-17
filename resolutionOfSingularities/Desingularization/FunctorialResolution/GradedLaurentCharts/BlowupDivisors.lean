import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformComparison
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtPrime (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Q : Ideal C) [Q.IsPrime] : Prop :=
  IsRegularLocalRing (Localization.AtPrime Q) ∧
    ∃ (d : ℕ) (y : Fin d → C), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
      ∃ σ : {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (zG i) ≤ Q} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (dG D) ≤ Q} → Fin d,
        Function.Injective σ ∧
        (∀ i, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (zG i.1)).map (algebraMap C (Localization.AtPrime Q)) =
          Ideal.span {algebraMap C (Localization.AtPrime Q) (y (σ (Sum.inl i)))}) ∧
        ∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (dG D.1)).map (algebraMap C (Localization.AtPrime Q)) =
          Ideal.span {algebraMap C (Localization.AtPrime Q) (y (σ (Sum.inr D)))}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    Fin (s + 1) → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Fin.snoc (α := fun _ => Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (zG i)) {single n c}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG (Fin.last s) = {single n c} :=
  Fin.snoc_last _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (j : Fin s) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG j.castSucc = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (zG j) := Fin.snoc_castSucc _ _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.hasNormalCrossingsAtPrime_blowupDivisors (h : R ≤ C) {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)}
    {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGood : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes R zG Dset dG) (hzG : ∀ i, zG i ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))
    (hdG : ∀ D ∉ Dset, dG D ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hden : ∀ x ∈ C, ∃ N : ℕ, x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R) (Q : Ideal C) [Q.IsPrime]
    (hQh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C Q) (hzQ : (⟨single n c, h hzR⟩ : C) ∉ Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtPrime C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG) Dset (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (dG D)) Q := by
  classical
  set P := Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)
  obtain ⟨hreg, d, y, hyh, ⟨hspan, hdim⟩, σ, hσi, hσz, hσd⟩ := hGood P (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_comap_chartInclusion h Q hQh)
  set E := RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_injective h Q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_surjective h Q hzR hden hzQ⟩
  have hE : ∀ a, E a = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q a := fun a => rfl
  have hne : ∀ i : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG i) ≤ Q}, i.1 ≠ Fin.last s := by
    rintro ⟨i, hi⟩ rfl
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last] at hi
    exact hzQ (hi (Ideal.subset_span rfl))
  have hzle : ∀ i : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG i) ≤ Q},
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG (i.1.castPred (hne i))) ≤ P := by
    intro i
    have hi := i.2
    rw [show i.1 = (i.1.castPred (hne i)).castSucc from (Fin.castSucc_castPred _ _).symm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc] at hi
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_strictTransformSet_le_iff h Q (h hzR) hzQ (hzG _)).mp hi
  have hdle : ∀ D : {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (dG D)) ≤ Q},
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D.1) ≤ P := fun D => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_strictTransformSet_le_iff h Q (h hzR) hzQ (hdG D.1 D.2.1)).mp D.2.2
  let τ : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG i) ≤ Q} ⊕
      {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (dG D)) ≤ Q} →
      {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D) ≤ P} :=
    Sum.map (fun i => ⟨_, hzle i⟩) (fun D => ⟨D.1, D.2.1, hdle D⟩)
  have hτ : Function.Injective τ := by
    rintro (⟨i₁, h₁⟩ | ⟨D₁, h₁⟩) (⟨i₂, h₂⟩ | ⟨D₂, h₂⟩) h12 <;> simp only [τ, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Subtype.mk.injEq] at h12
    · congr 1; exact Subtype.ext (Fin.castPred_inj.mp h12)
    · congr 1; exact Subtype.ext h12
  refine ⟨IsRegularLocalRing.of_ringEquiv E, d, fun j => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h (y j), hyh, ⟨?_, ?_⟩, σ ∘ τ, hσi.comp hτ, ?_, ?_⟩
  · have h2 : (fun j => algebraMap C (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h (y j))) =
        fun j => E (algebraMap R (Localization.AtPrime P) (y j)) := by
      funext j; rw [hE, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap]
    rw [h2, show (Set.range fun j => E (algebraMap R (Localization.AtPrime P) (y j))) =
        E '' Set.range (fun j => algebraMap R (Localization.AtPrime P) (y j)) by rw [← Set.range_comp]; rfl,
      ← Ideal.map_span, hspan, map_ringEquiv_maximalIdeal]
  · rw [← hdim]; exact (ringKrullDim_eq_of_ringEquiv E).symm
  · intro i
    have hc' : i.1 = (i.1.castPred (hne i)).castSucc := (Fin.castSucc_castPred _ _).symm
    rw [show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors C c n zG i.1 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n (zG (i.1.castPred (hne i))) by
        conv_lhs => rw [hc']
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc zG _,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_idealOfSet_strictTransformSet h Q (h hzR) hzQ (hzG _)]
    change _ = Ideal.span {algebraMap C (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h (y (σ (Sum.inl ⟨_, hzle i⟩))))}
    rw [hσz ⟨_, hzle i⟩, Ideal.map_span, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap]
  · intro D
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_idealOfSet_strictTransformSet h Q (h hzR) hzQ (hdG D.1 D.2.1)]
    change _ = Ideal.span {algebraMap C (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h (y (σ (Sum.inr ⟨D.1, D.2.1, hdle D⟩))))}
    rw [hσd ⟨D.1, D.2.1, hdle D⟩, Ideal.map_span, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap]

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
