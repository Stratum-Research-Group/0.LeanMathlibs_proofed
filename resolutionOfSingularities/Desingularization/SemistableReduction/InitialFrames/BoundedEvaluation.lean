import Desingularization.SemistableReduction.InitialFrames.TateAlgebra
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (f : E →+* F)
  (hf : ∀ x, ‖f x‖ = ‖x‖)
include hf

lemma supNorm_map (c : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (map f c) = Desingularization.NonarchimedeanAnalysis.supNorm c := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp only [coeff_map, hf]

lemma isBounded_map {c : MvPowerSeries σ E} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f c) := by
  obtain ⟨C, hC⟩ := hc; exact ⟨C, fun I => by rw [coeff_map, hf]; exact hC I⟩

lemma isRestricted_map {c : MvPowerSeries σ E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map f c) := by
  intro ε hε; simpa only [coeff_map, hf] using hc ε hε

end

lemma map_coe_mvPolynomial {E F : Type u} [NormedField E] [NormedField F] {m : ℕ} (f : E →+* F)
    (p : MvPolynomial (Fin m) E) :
    map f (p : MvPowerSeries (Fin m) E) = ((MvPolynomial.map f p : MvPolynomial (Fin m) F) :
      MvPowerSeries (Fin m) F) := by
  ext I; simp [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

section
variable {Q H : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))

noncomputable def evalBounded (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : H := ζ ⟨f, (hO f).2 hf⟩

noncomputable def constHom : Q →+* O :=
  (MvPowerSeries.C (σ := Fin m) (R := Q)).codRestrict O (fun a => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a))

noncomputable def constEmbedding : Q →+* H := ζ.comp (constHom hO)

include hζ in
lemma norm_constEmbedding (a : Q) : ‖constEmbedding hO ζ a‖ = ‖a‖ := by
  rw [constEmbedding, RingHom.comp_apply, hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

include hζ in
lemma norm_evalBounded (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖evalBounded hO ζ f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := hζ _

lemma evalBounded_add {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    evalBounded hO ζ (f + g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg) = evalBounded hO ζ f hf + evalBounded hO ζ g hg := by
  rw [evalBounded, evalBounded, evalBounded, ← map_add]; rfl

lemma evalBounded_sub {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    evalBounded hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = evalBounded hO ζ f hf - evalBounded hO ζ g hg := by
  rw [evalBounded, evalBounded, evalBounded, ← map_sub]; rfl

lemma evalBounded_mul {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    evalBounded hO ζ (f * g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg) = evalBounded hO ζ f hf * evalBounded hO ζ g hg := by
  rw [evalBounded, evalBounded, evalBounded, ← map_mul]; rfl

lemma evalBounded_C (a : Q) : evalBounded hO ζ (MvPowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) = constEmbedding hO ζ a := rfl

lemma evalBounded_congr {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : f = g) :
    evalBounded hO ζ f hf = evalBounded hO ζ g (h ▸ hf) := by subst h; rfl

include hζ in
lemma eq_of_evalBounded_eq {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g)
    (h : evalBounded hO ζ f hf = evalBounded hO ζ g hg) : f = g := by
  have h0 : evalBounded hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = 0 := by rw [evalBounded_sub hO ζ hf hg, h, sub_self]
  have := norm_evalBounded hO ζ hζ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) this.symm)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))

noncomputable def substSeriesImage (l : Fin m) : H := evalBounded hO ζ (τ l) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (hτR l))

include hζ hτ in
lemma norm_substSeriesImage_le_one (l : Fin m) : ‖substSeriesImage hO ζ hτR l‖ ≤ 1 := by
  rw [substSeriesImage, norm_evalBounded hO ζ hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hτ l)

lemma evalBounded_aeval (p : MvPolynomial (Fin m) Q) :
    evalBounded hO ζ (MvPolynomial.aeval τ p) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_aeval hτR p)) =
      MvPolynomial.eval₂ (constEmbedding hO ζ) (substSeriesImage hO ζ hτR) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rfl
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, ← hp, ← hq, ← evalBounded_add]
    exact evalBounded_congr hO ζ _ (map_add _ _ _)
  | mul_X p l hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    have := evalBounded_mul hO ζ (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_aeval hτR p))
      (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (hτR l))
    rw [substSeriesImage, ← this]
    exact evalBounded_congr hO ζ _ (by rw [map_mul, MvPolynomial.aeval_X])

include hζ hτ in
theorem evalBounded_comp {c : MvPowerSeries (Fin m) Q} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    evalBounded hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_comp hτ hτR hc)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (substSeriesImage hO ζ hτR) (map (constEmbedding hO ζ) c) := by
  have hw := norm_substSeriesImage_le_one hO ζ hζ hτ hτR
  have hι := norm_constEmbedding hO ζ hζ
  refine sub_eq_zero.1 (UniversalPolydiscs.TateAlgebraEvaluation.eq_zero_of_norm_le_mul (B := 1) fun ε hε => ?_)
  obtain ⟨p, hp, -⟩ := UniversalPolydiscs.TateAlgebraEvaluation.exists_mvPolynomial_approx hc hε
  set pp : MvPowerSeries (Fin m) Q := (p : MvPowerSeries (Fin m) Q) with hpp
  have hpr : Desingularization.NonarchimedeanAnalysis.IsRestricted pp := UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe p
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (c - pp) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (hp I).le
  have hcp : Desingularization.NonarchimedeanAnalysis.IsRestricted (c - pp) := UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_sub hc hpr
  have b1 := UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_comp hτ hτR hcp)
  have b2 := UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_aeval hτR p)
  have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp) + MvPolynomial.aeval τ p := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← UniversalPolydiscs.TateAlgebraEvaluation.comp_add hτ hcp hpr, sub_add_cancel]
  have e2 : evalBounded hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_comp hτ hτR hc)) =
      evalBounded hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp)) b1 + MvPolynomial.eval₂ (constEmbedding hO ζ) (substSeriesImage hO ζ hτR) p := by
    rw [evalBounded_congr hO ζ _ e1, evalBounded_add hO ζ b1 b2, evalBounded_aeval]
  have e3 : Desingularization.NonarchimedeanAnalysis.evalTsum (substSeriesImage hO ζ hτR) (map (constEmbedding hO ζ) c) = Desingularization.NonarchimedeanAnalysis.evalTsum (substSeriesImage hO ζ hτR) (map (constEmbedding hO ζ) (c - pp)) +
      MvPolynomial.eval₂ (constEmbedding hO ζ) (substSeriesImage hO ζ hτR) p := by
    rw [map_sub, Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_sub_of_isRestricted hw (isRestricted_map _ hι hc) (isRestricted_map _ hι hpr), hpp,
      map_coe_mvPolynomial, UniversalPolydiscs.TateAlgebraEvaluation.evalAt_coe, MvPolynomial.eval_map]
    ring
  rw [e2, e3, add_sub_add_right_eq_sub, mul_one]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_evalBounded hO ζ hζ]
    exact (UniversalPolydiscs.TateAlgebraEvaluation.supNorm_comp_le hτ (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded hcp)).trans hle
  · refine (UniversalPolydiscs.TateAlgebraEvaluation.norm_eval_le_supNorm hw (isBounded_map _ hι (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded hcp))).trans ?_
    rw [supNorm_map _ hι]; exact hle

end
end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
