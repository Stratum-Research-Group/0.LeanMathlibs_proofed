import Desingularization.LogResolution.OrthonormalFrames.TateAlgebraUnitBall
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (f : E →+* F)
  (hf : ∀ x, ‖f x‖ = ‖x‖)
include hf

lemma supNorm_map (c : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (map f c) = Desingularization.NonarchimedeanAnalysis.supNorm c := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp only [coeff_map, hf]

lemma hasBoundedCoeffs_map {c : MvPowerSeries σ E} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f c) := by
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

noncomputable def boundedSeriesHom (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : H := ζ ⟨f, (hO f).2 hf⟩

noncomputable def constHom : Q →+* O :=
  (MvPowerSeries.C (σ := Fin m) (R := Q)).codRestrict O (fun a => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a))

noncomputable def carrierEmbedding : Q →+* H := ζ.comp (constHom hO)

include hζ in
lemma norm_carrierEmbedding (a : Q) : ‖carrierEmbedding hO ζ a‖ = ‖a‖ := by
  rw [carrierEmbedding, RingHom.comp_apply, hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

include hζ in
lemma norm_boundedSeriesHom (f : MvPowerSeries (Fin m) Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖boundedSeriesHom hO ζ f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := hζ _

lemma boundedSeriesHom_add {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f + g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg) = boundedSeriesHom hO ζ f hf + boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_add]; rfl

lemma boundedSeriesHom_sub {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = boundedSeriesHom hO ζ f hf - boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_sub]; rfl

lemma boundedSeriesHom_mul {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedSeriesHom hO ζ (f * g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg) = boundedSeriesHom hO ζ f hf * boundedSeriesHom hO ζ g hg := by
  rw [boundedSeriesHom, boundedSeriesHom, boundedSeriesHom, ← map_mul]; rfl

lemma boundedSeriesHom_C (a : Q) : boundedSeriesHom hO ζ (MvPowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) = carrierEmbedding hO ζ a := rfl

lemma boundedSeriesHom_congr {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : f = g) :
    boundedSeriesHom hO ζ f hf = boundedSeriesHom hO ζ g (h ▸ hf) := by subst h; rfl

include hζ in
lemma eq_of_boundedSeriesHom_eq {f g : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g)
    (h : boundedSeriesHom hO ζ f hf = boundedSeriesHom hO ζ g hg) : f = g := by
  have h0 : boundedSeriesHom hO ζ (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = 0 := by rw [boundedSeriesHom_sub hO ζ hf hg, h, sub_self]
  have := norm_boundedSeriesHom hO ζ hζ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) this.symm)

variable {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))

noncomputable def basisSeriesImage (l : Fin m) : H := boundedSeriesHom hO ζ (τ l) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (hτR l))

include hζ hτ in
lemma norm_basisSeriesImage_le_one (l : Fin m) : ‖basisSeriesImage hO ζ hτR l‖ ≤ 1 := by
  rw [basisSeriesImage, norm_boundedSeriesHom hO ζ hζ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hτ l)

lemma boundedSeriesHom_aeval (p : MvPolynomial (Fin m) Q) :
    boundedSeriesHom hO ζ (MvPolynomial.aeval τ p) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p)) =
      MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rfl
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, ← hp, ← hq, ← boundedSeriesHom_add]
    exact boundedSeriesHom_congr hO ζ _ (map_add _ _ _)
  | mul_X p l hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    have := boundedSeriesHom_mul hO ζ (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p))
      (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (hτR l))
    rw [basisSeriesImage, ← this]
    exact boundedSeriesHom_congr hO ζ _ (by rw [map_mul, MvPolynomial.aeval_X])

include hζ hτ in
theorem boundedSeriesHom_comp {c : MvPowerSeries (Fin m) Q} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hc)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) c) := by
  have hw := norm_basisSeriesImage_le_one hO ζ hζ hτ hτR
  have hι := norm_carrierEmbedding hO ζ hζ
  refine sub_eq_zero.1 (FiberSystems.TranslationComposition.eq_zero_of_forall_norm_le_mul (B := 1) fun ε hε => ?_)
  obtain ⟨p, hp, -⟩ := FiberSystems.TranslationComposition.exists_mvPolynomial_norm_coeff_sub_lt hc hε
  set pp : MvPowerSeries (Fin m) Q := (p : MvPowerSeries (Fin m) Q) with hpp
  have hpr : Desingularization.NonarchimedeanAnalysis.IsRestricted pp := FiberSystems.TranslationComposition.isRestricted_coe p
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (c - pp) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (hp I).le
  have hcp : Desingularization.NonarchimedeanAnalysis.IsRestricted (c - pp) := FiberSystems.TranslationComposition.isRestricted_sub hc hpr
  have b1 := FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hcp)
  have b2 := FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_aeval hτR p)
  have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp) + MvPolynomial.aeval τ p := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← FiberSystems.TranslationComposition.comp_add hτ hcp hpr, sub_add_cancel]
  have e2 : boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c) (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (FiberSystems.TranslationComposition.isRestricted_comp hτ hτR hc)) =
      boundedSeriesHom hO ζ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c - pp)) b1 + MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
    rw [boundedSeriesHom_congr hO ζ _ e1, boundedSeriesHom_add hO ζ b1 b2, boundedSeriesHom_aeval]
  have e3 : Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) c) = Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ hτR) (map (carrierEmbedding hO ζ) (c - pp)) +
      MvPolynomial.eval₂ (carrierEmbedding hO ζ) (basisSeriesImage hO ζ hτR) p := by
    rw [map_sub, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hw (isRestricted_map _ hι hc) (isRestricted_map _ hι hpr), hpp,
      map_coe_mvPolynomial, FiberSystems.TranslationComposition.evalTsum_coe, MvPolynomial.eval_map]
    ring
  rw [e2, e3, add_sub_add_right_eq_sub, mul_one]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_boundedSeriesHom hO ζ hζ]
    exact (FiberSystems.TranslationComposition.supNorm_comp_le hτ (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs hcp)).trans hle
  · refine (FiberSystems.TranslationComposition.norm_evalTsum_le hw (hasBoundedCoeffs_map _ hι (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs hcp))).trans ?_
    rw [supNorm_map _ hι]; exact hle

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
