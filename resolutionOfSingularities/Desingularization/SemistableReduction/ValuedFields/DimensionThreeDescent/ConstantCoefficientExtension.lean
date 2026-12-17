import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.RestrictedTranslation
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
lemma isSphericallyComplete_of_iso {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B)
    (hf : Isometry f) (hs : Function.Surjective f) (hA : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
  intro S hS hpair
  choose g hg using hs
  let S' : Set (A × ℝ) := (fun q : B × ℝ => (g q.1, q.2)) '' S
  have hball : ∀ (a : A) (q : B × ℝ), a ∈ Metric.closedBall (g q.1) q.2 ↔
      f a ∈ Metric.closedBall q.1 q.2 := by
    intro a q
    simp only [Metric.mem_closedBall]
    rw [← hf.dist_eq, hg]
  obtain ⟨a, ha⟩ := hA S' (hS.image _) (by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    obtain ⟨b, hb1, hb2⟩ := hpair q hq q' hq'
    refine ⟨g b, ?_, ?_⟩
    · rw [hball, hg]; exact hb1
    · rw [hball, hg]; exact hb2)
  refine ⟨f a, ?_⟩
  simp only [Set.mem_iInter] at ha ⊢
  intro q hq
  exact (hball a q).1 (ha (g q.1, q.2) ⟨q, hq, rfl⟩)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (tay' : T.K' →+* series j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x)

include htc in
lemma taylor_constant (x : T.K') (hx : (x : P) ∈ T.P₀) : tay' x = C (x : P) := by
  apply AgreementUpToOrder.eq_of_agrees hp.out.one_lt
  intro N
  induction N generalizing x with
  | zero =>
    intro I hI
    have : I = 0 := by ext s; have := hI s; simp at this; simp [this]
    subst this
    rw [coeff_zero_eq_constantCoeff_apply, htc, coeff_zero_C]
  | succ N ih =>
    obtain ⟨y, hy, hyx⟩ := T.P₀_perf _ hx
    have hyK : y ∈ T.K' := T.le₁ hy
    have e : x = (⟨y, hyK⟩ : T.K') ^ p := Subtype.ext (by simp [hyx])
    have := AgreementUpToOrder.AgreesUpTo.frobenius (ih ⟨y, hyK⟩ hy)
    rw [e, map_pow]
    convert this using 1
    rw [← map_pow]
    simp [hyx]

noncomputable def constantCoeff : P →+* firstExtensionField T G G' := (firstBasisVector T G G').comp (G'.ψ.comp (algebraMap P G'.O))

lemma const_coe (c : P) : ((constantCoeff T G G' c : firstExtensionField T G G') : G.E) = G.ψ (algebraMap P G.O c) := by
  change chartMap T G G' (G'.ψ (algebraMap P G'.O c)) = _
  rw [evalHom_comp_sectionHom, evalHomZero_apply]
  congr 1
  apply Subtype.ext
  change renormalization n (subst T.st (algebraMap P (series j P) c)) = algebraMap P (series n P) c
  rw [algebraMap_powerSeries, algebraMap_powerSeries, subst_C]
  unfold renormalization
  exact rename_C _ c

lemma norm_const (c : P) : ‖constantCoeff T G G' c‖ = ‖c‖ := by
  change ‖((constantCoeff T G G' c : firstExtensionField T G G') : G.E)‖ = _
  rw [const_coe, sectionHom_C]

include hte htc in
lemma restrictedTranslation_constant (x : T.K') (hx : (x : P) ∈ T.P₀) : reducedThetaSeries T G G' tay' htl x = constantCoeff T G G' (x : P) := by
  rw [restrictedTranslation_apply, constantCoeff]
  simp only [RingHom.comp_apply]
  congr 2
  apply Subtype.ext
  change tay' x = algebraMap P (series j P) (x : P)
  rw [taylor_constant T tay' htc x hx, algebraMap_powerSeries]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)

noncomputable def firstPolynomial : Subfield (firstExtensionField T G G') := (constantCoeff T G G').fieldRange

lemma const_mem (c : P) : constantCoeff T G G' c ∈ firstPolynomial T G G' := ⟨c, rfl⟩

lemma perfectField_residueField (hroot : ∀ x : P, ∃ y, y ^ p = x) :
    ∀ x ∈ firstPolynomial T G G', ∃ y ∈ firstPolynomial T G G', y ^ p = x := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨y, hy⟩ := hroot c
  exact ⟨constantCoeff T G G' y, const_mem T G G' y, by rw [← map_pow, hy]⟩

lemma valuation_surjective (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ firstPolynomial T G G', ‖x‖ = ρ := by
  intro ρ hρ
  obtain ⟨a, ha⟩ := honto ρ hρ
  exact ⟨constantCoeff T G G' a, const_mem T G G' a, by rw [norm_const, ha]⟩

noncomputable def constantCoeffExtension : P ≃+* firstPolynomial T G G' :=
  RingEquiv.ofBijective (constantCoeff T G G').rangeRestrictField (constantCoeff T G G').rangeRestrictField_bijective

lemma constExt_coe (c : P) : ((constantCoeffExtension T G G' c : firstPolynomial T G G') : firstExtensionField T G G') = constantCoeff T G G' c := rfl

lemma isSphericallyComplete (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete (firstPolynomial T G G') := by
  refine isSphericallyComplete_of_iso (constantCoeffExtension T G G') ?_ (constantCoeffExtension T G G').surjective hsph
  refine AddMonoidHomClass.isometry_of_norm (constantCoeffExtension T G G').toRingHom fun c => ?_
  change ‖constantCoeff T G G' c‖ = ‖c‖
  exact norm_const T G G' c

lemma isAlgClosed_residueField [IsAlgClosed P] : IsAlgClosed (firstPolynomial T G G') :=
  IsAlgClosed.of_ringEquiv P _ (constantCoeffExtension T G G')
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
