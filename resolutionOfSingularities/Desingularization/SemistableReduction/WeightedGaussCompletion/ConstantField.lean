import Desingularization.SemistableReduction.WeightedGaussCompletion.CoefficientFieldImage
import Desingularization.OrthogonalPBasis.PthPowerExpansion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
lemma sphericallyComplete_of_isometry_surjective {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B)
    (hf : Isometry f) (hs : Function.Surjective f) (hA : Desingularization.AbsorbingWords.SphericallyComplete A) :
    Desingularization.AbsorbingWords.SphericallyComplete B := by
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
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x)

include htc in
lemma taylor_eq_C_of_mem_perfectField (x : T.K') (hx : (x : P) ∈ T.P₀) : tay' x = C (x : P) := by
  apply Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.eq_of_coeffEqBelowPow hp.out.one_lt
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
    have := Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.CoeffEqBelowPow.frobenius (ih ⟨y, hyK⟩ hy)
    rw [e, map_pow]
    convert this using 1
    rw [← map_pow]
    simp [hyx]

noncomputable def constMap : P →+* extensionHomRange T G G' := (toImageField T G G').comp (G'.ψ.comp (algebraMap P G'.O))

lemma coe_constMap (c : P) : ((constMap T G G' c : extensionHomRange T G G') : G.E) = G.ψ (algebraMap P G.O c) := by
  change extensionHom T G G' (G'.ψ (algebraMap P G'.O c)) = _
  rw [extensionHom_apply_psi, substHom_apply]
  congr 1
  apply Subtype.ext
  change renameSumEmpty n (subst T.st (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c)) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, subst_C]
  unfold renameSumEmpty
  exact rename_C _ c

lemma norm_constMap (c : P) : ‖constMap T G G' c‖ = ‖c‖ := by
  change ‖((constMap T G G' c : extensionHomRange T G G') : G.E)‖ = _
  rw [coe_constMap, norm_psi_algebraMap]

include hte htc in
lemma thetaCoeffField_of_mem_perfectField (x : T.K') (hx : (x : P) ∈ T.P₀) : thetaCoeffField T G G' tay' htl x = constMap T G G' (x : P) := by
  rw [thetaCoeffField_apply, constMap]
  simp only [RingHom.comp_apply]
  congr 2
  apply Subtype.ext
  change tay' x = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : P)
  rw [taylor_eq_C_of_mem_perfectField T tay' htc x hx, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def constField : Subfield (extensionHomRange T G G') := (constMap T G G').fieldRange

lemma constMap_mem_constField (c : P) : constMap T G G' c ∈ constField T G G' := ⟨c, rfl⟩

lemma exists_pow_eq_of_mem_constField (hroot : ∀ x : P, ∃ y, y ^ p = x) :
    ∀ x ∈ constField T G G', ∃ y ∈ constField T G G', y ^ p = x := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨y, hy⟩ := hroot c
  exact ⟨constMap T G G' y, constMap_mem_constField T G G' y, by rw [← map_pow, hy]⟩

lemma exists_mem_constField_norm_eq (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ constField T G G', ‖x‖ = ρ := by
  intro ρ hρ
  obtain ⟨a, ha⟩ := honto ρ hρ
  exact ⟨constMap T G G' a, constMap_mem_constField T G G' a, by rw [norm_constMap, ha]⟩

noncomputable def constFieldEquiv : P ≃+* constField T G G' :=
  RingEquiv.ofBijective (constMap T G G').rangeRestrictField (constMap T G G').rangeRestrictField_bijective

lemma coe_constFieldEquiv (c : P) : ((constFieldEquiv T G G' c : constField T G G') : extensionHomRange T G G') = constMap T G G' c := rfl

lemma sphericallyComplete_constField (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) : Desingularization.AbsorbingWords.SphericallyComplete (constField T G G') := by
  refine sphericallyComplete_of_isometry_surjective (constFieldEquiv T G G') ?_ (constFieldEquiv T G G').surjective hsph
  refine AddMonoidHomClass.isometry_of_norm (constFieldEquiv T G G').toRingHom fun c => ?_
  change ‖constMap T G G' c‖ = ‖c‖
  exact norm_constMap T G G' c

lemma isAlgClosed_constField [IsAlgClosed P] : IsAlgClosed (constField T G G') :=
  IsAlgClosed.of_ringEquiv P _ (constFieldEquiv T G G')
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
