import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormEvaluation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
universe u

theorem gaussNorm_eq_gaussNorm_const_one {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K)
    (F : MvPowerSeries σ K) : BallPresentations.gaussNorm w F = Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation.gaussNorm w (fun _ => 1) F := by
  unfold BallPresentations.gaussNorm Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation.gaussNorm gaussNormTerm
  congr 1
  funext d
  rw [radiusPow_const, one_pow, mul_one]

variable (k : Type u) [Field k]

theorem toFun_eq_gaussNorm_rescaleSeries (hWeightedBoundProperties : WeightedBoundProperties k) (hGE : GaussExtensionProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (b : Fin s) (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K)
    (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K') (q : SeriesAlgHom k K σ) (q' ψ : SeriesAlgHom k K' σ) (R : Subalgebra k K) (R' : Subalgebra k K'), IsPureTranscendentalExtension i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → IsGaussExtension i v c η₁ η₁' → IsDeformation q → SpansFractionField R → R ≤ η.R → IsGaussPointOfBall η q R (c b) η₁ →
    ExtendsFixing i v q q' → (∀ f, ψ f = rescaleSeries (fun _ => v b) q' f) → η'.HasCenter R' → IsNoetherianRing R' → PreservesCoeffs ψ R' →
    ∀ f ∈ R', η₁'.v f = BallPresentations.gaussNorm η' (ψ f) := by
  intro K _ _ K' _ _ σ _ s i v c b η η₁ η' η₁' q q' ψ R R' hV hc hG hG1 _ hfr _ hP hE hψ hcen _ hkeep f hf
  have hfη : f ∈ η'.R := hcen.1 hf
  have htop1' : η₁'.R = ⊤ := ((hGE.top hV hG1 hc).1).2 hP.1
  obtain ⟨a, ha, d, hd, hdU, rfl⟩ := hG.2.1.2 f hfη
  obtain ⟨Ba, hBa, hBa0, hBaA⟩ := exists_mul_mem_adjoin_of_mem_adjoin i v R η.R hfr a ha
  obtain ⟨Bd', hBd, hBd0, hBdA⟩ := exists_mul_mem_adjoin_of_mem_adjoin i v R η.R hfr d hd
  set A := Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v) with hA
  have hiA : ∀ g ∈ R, i g ∈ A := fun g hg => Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩)
  have hP'A : i Bd' * (i Ba * a) ∈ A := A.mul_mem (hiA _ hBd) hBaA
  have hQ'A : i Ba * (i Bd' * d) ∈ A := A.mul_mem (hiA _ hBa) hBdA
  have hia : i Ba ≠ 0 := (map_ne_zero i).2 hBa0
  have hid : i Bd' ≠ 0 := (map_ne_zero i).2 hBd0
  have hQ0 : i Ba * (i Bd' * d) ≠ 0 := mul_ne_zero hia (mul_ne_zero hid hdU.2.1)
  have e : a / d * (i Ba * (i Bd' * d)) = i Bd' * (i Ba * a) := by
    field_simp [hdU.2.1]
  obtain ⟨P, hPR, hPe⟩ := exists_mvPolynomial_of_mem_adjoin i v R _ hP'A
  obtain ⟨Q, hQR, hQe⟩ := exists_mvPolynomial_of_mem_adjoin i v R _ hQ'A
  have gp := gaussNorm_eval₂_eq hGE i v c b η η₁ η' η₁' q q' ψ R hV hc hG hG1 hP hE hψ P hPR
  have gq := gaussNorm_eval₂_eq hGE i v c b η η₁ η' η₁' q q' ψ R hV hc hG hG1 hP hE hψ Q hQR
  rw [← hPe] at gp
  rw [← hQe] at gq
  have hρ : ∀ _ : σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have bf : IsBoundedOnPolydisc η' (fun _ => 1) (ψ (a / d)) 1 :=
    hWeightedBoundProperties.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep _ hf)
  have bq : IsBoundedOnPolydisc η' (fun _ => 1) (ψ (i Ba * (i Bd' * d))) (η₁'.v (i Ba * (i Bd' * d))) :=
    ⟨fun d' => (gq.1 d').1, fun d' => by rw [radiusPow_const, one_pow, mul_one]; exact (gq.1 d').2⟩
  have hmul : BallPresentations.gaussNorm η' (ψ (i Bd' * (i Ba * a))) =
      BallPresentations.gaussNorm η' (ψ (a / d)) * BallPresentations.gaussNorm η' (ψ (i Ba * (i Bd' * d))) := by
    rw [← e, map_mul, gaussNorm_eq_gaussNorm_const_one, gaussNorm_eq_gaussNorm_const_one, gaussNorm_eq_gaussNorm_const_one]
    exact gaussNorm_mul hWeightedBoundProperties hρ bf bq
  have hv1 : η₁'.v (i Bd' * (i Ba * a)) = η₁'.v (a / d) * η₁'.v (i Ba * (i Bd' * d)) := by
    rw [← e, toFun_mul_of_ring_eq_top htop1']
  have hpos : 0 < η₁'.v (i Ba * (i Bd' * d)) := toFun_pos_of_ring_eq_top htop1' hQ0
  rw [gp.2, gq.2, hv1] at hmul
  exact mul_right_cancel₀ hpos.ne' hmul

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
