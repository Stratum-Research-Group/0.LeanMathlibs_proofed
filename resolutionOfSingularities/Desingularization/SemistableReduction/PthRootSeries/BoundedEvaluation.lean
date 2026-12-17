import Desingularization.SemistableReduction.PthRootSeries.RescaledTwist
open scoped NNReal
open MvPowerSeries (map map_C map_X)

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries (coeff C X)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N)
  {A : Type u} [NormedField A] [IsUltrametricDist A] (ι : A →+* N₀) (hι : ∀ x, ‖ι x‖ = ‖x‖)

noncomputable def boundedEval : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A →+* Q where
  toFun f := Z.ζ ⟨map ι f.1, isBounded_map_of_isometry ι hι f.2⟩
  map_one' := by
    have := Z.cst 1 ⟨map ι (1 : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).1, isBounded_map_of_isometry ι hι (1 : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).2⟩ (by
      show map ι (1 : PowerSeries A) = _; rw [map_one]; rfl)
    simpa using this
  map_mul' f g := Z.mul _ _ _ (by show map ι (f.1 * g.1) = _; rw [map_mul])
  map_zero' := by
    have := Z.cst 0 ⟨map ι (0 : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).1, isBounded_map_of_isometry ι hι (0 : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).2⟩ (by
      show map ι (0 : PowerSeries A) = _; rw [map_zero, map_zero])
    simpa using this
  map_add' f g := Z.add _ _ _ (by show map ι (f.1 + g.1) = _; rw [map_add])

lemma boundedEval_apply (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : boundedEval Z ι hι f = Z.ζ ⟨map ι f.1, isBounded_map_of_isometry ι hι f.2⟩ := rfl

lemma norm_boundedEval (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : ‖boundedEval Z ι hι f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A) :=
  (Z.iso _).trans (supNorm_map_of_isometry ι hι _)

lemma boundedEval_boundedC (a : A) : boundedEval Z ι hι (boundedC A a) = ι a := Z.cst (ι a) _ (map_C ι a)

noncomputable def boundedX (A : Type u) [NormedField A] [IsUltrametricDist A] : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A := ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩

lemma boundedEval_boundedX : boundedEval Z ι hι (boundedX A) = Z.ζ ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩ := by
  rw [boundedEval_apply]; congr 1; exact Subtype.ext (map_X ι ())

lemma boundedEval_mem (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : boundedEval Z ι hι f ∈ N := Z.mem _

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def boundedMonomial (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A :=
  boundedC A (basisMonomial z fun i => I (Sum.inl i)) * boundedX A ^ (I (Sum.inr 0) : ℕ)

lemma coe_boundedMonomial (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : (boundedMonomial z I : PowerSeries A) = seriesMonomial z I := rfl

lemma supNorm_boundedX : Desingularization.NonarchimedeanAnalysis.supNorm ((boundedX A : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X _

variable [CharP A p]

theorem isAlmostOrthogonalPBasis_of_boundedEval [CompleteSpace Q] [CharP Q p] (z : σ → A) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (θ : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A →+* _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) (hθ : ∀ f, Desingularization.NonarchimedeanAnalysis.supNorm (θ f : PowerSeries A) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A))
    (hθs : Function.Surjective θ) (F : Subfield Q) (hFc : IsClosed (F : Set Q))
    (hRF : ∀ f, boundedEval Z ι hι f ∈ F)
    (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ f g, ‖x - boundedEval Z ι hι f / boundedEval Z ι hι g‖ < ε)
    (w : σ ⊕ Fin 1 → F) (hwl : ∀ i, (w (Sum.inl i) : Q) = boundedEval Z ι hι (θ (boundedC A (z i))))
    (hwr : ∀ a, (w (Sum.inr a) : Q) = boundedEval Z ι hι (θ (boundedX A))) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  set ρ := boundedEval Z ι hι
  have hmon : ∀ I : σ ⊕ Fin 1 → Fin p, targetMonomial (fun m => (w m : Q)) I = ρ (θ (boundedMonomial z I)) := by
    intro I
    rw [targetMonomial, Fintype.prod_sum_type, Fin.prod_univ_one]
    simp only [hwl, hwr, boundedMonomial, basisMonomial, map_mul, map_pow, map_prod]
  have hsub : ∀ f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A, ((f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = (_root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).subtype f := fun _ => rfl
  apply isAlmostOrthogonalPBasis_of_dense_subring ρ.range F hFc (by rintro _ ⟨f, rfl⟩; exact hRF f)
    (fun x hx ε hε => by
      obtain ⟨f, g, h⟩ := hFd x hx ε hε
      exact ⟨ρ f, ⟨f, rfl⟩, ρ g, ⟨g, rfl⟩, h⟩) w
  · intro m
    rcases m with i | a
    · show ‖(w (Sum.inl i) : Q)‖ ≤ 1
      rw [hwl, norm_boundedEval, hθ, boundedC]
      show Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.C (z i) : MvPowerSeries Unit A) ≤ 1
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
      exact (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i
    · show ‖(w (Sum.inr a) : Q)‖ ≤ 1
      rw [hwr, norm_boundedEval, hθ, supNorm_boundedX]
  · rintro _ ⟨f, rfl⟩
    obtain ⟨f0, rfl⟩ := hθs f
    obtain ⟨c, hc, hf0⟩ := exists_eq_sum_seriesMonomial_mul_pow z hz f0.1 f0.2
    refine ⟨fun I => ρ (θ ⟨c I, by exact hc I⟩), fun I => ⟨_, rfl⟩, ?_⟩
    have e1 : f0 = ∑ I, boundedMonomial z I * (⟨c I, by exact hc I⟩ : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) ^ p := by
      apply Subtype.ext
      show (f0 : PowerSeries A) = (_root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).subtype _
      rw [map_sum]
      simpa [map_mul, map_pow, coe_boundedMonomial] using hf0
    rw [e1]
    simp only [map_sum, map_mul, map_pow, hmon]
  · intro c hc J
    choose g hg using hc
    choose g0 hg0 using fun I => hθs (g I)
    have e1 : ∑ I, targetMonomial (fun m => (w m : Q)) I * c I ^ p = ρ (θ (∑ I, boundedMonomial z I * g0 I ^ p)) := by
      simp only [map_sum, map_mul, map_pow, hmon, hg0, hg]
    rw [e1, norm_boundedEval, hθ, ← hg J, norm_boundedEval, ← hg0 J, hθ]
    have e2 : ((∑ I, boundedMonomial z I * g0 I ^ p : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = ∑ I, seriesMonomial z I * (g0 I : PowerSeries A) ^ p := by
      rw [hsub, map_sum]; simp [map_mul, map_pow, coe_boundedMonomial]
    rw [e2]
    exact supNorm_pow_le_supNorm_sum_seriesMonomial z hz (fun I => (g0 I : PowerSeries A)) (fun I => (g0 I).2) J
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
