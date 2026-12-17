import Desingularization.LogResolution.ContractionFlows.TwistRescaling
open scoped NNReal
open MvPowerSeries (map map_C map_X)

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries (coeff C X)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {N₀ N : Subfield Q} (Z : BoundedSeriesField N₀ N)
  {A : Type u} [NormedField A] [IsUltrametricDist A] (ι : A →+* N₀) (hι : ∀ x, ‖ι x‖ = ‖x‖)

noncomputable def boundedPowerSeriesRingHom : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A →+* Q where
  toFun f := Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩
  map_one' := by
    have := Z.cst 1 ⟨map ι (1 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).1, hasBoundedCoeffs_map ι hι (1 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).2⟩ (by
      show map ι (1 : PowerSeries A) = _; rw [map_one]; rfl)
    simpa using this
  map_mul' f g := Z.mul _ _ _ (by show map ι (f.1 * g.1) = _; rw [map_mul])
  map_zero' := by
    have := Z.cst 0 ⟨map ι (0 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).1, hasBoundedCoeffs_map ι hι (0 : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).2⟩ (by
      show map ι (0 : PowerSeries A) = _; rw [map_zero, map_zero])
    simpa using this
  map_add' f g := Z.add _ _ _ (by show map ι (f.1 + g.1) = _; rw [map_add])

lemma boundedPowerSeriesRingHom_apply (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : boundedPowerSeriesRingHom Z ι hι f = Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩ := rfl

lemma norm_boundedPowerSeriesRingHom (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : ‖boundedPowerSeriesRingHom Z ι hι f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A) :=
  (Z.iso _).trans (supNorm_map ι hι _)

lemma boundedPowerSeriesRingHom_boundedConst (a : A) : boundedPowerSeriesRingHom Z ι hι (boundedConst A a) = ι a := Z.cst (ι a) _ (map_C ι a)

noncomputable def boundedX (A : Type u) [NormedField A] [IsUltrametricDist A] : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A := ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩

lemma boundedPowerSeriesRingHom_boundedX : boundedPowerSeriesRingHom Z ι hι (boundedX A) = Z.ζ ⟨X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩ := by
  rw [boundedPowerSeriesRingHom_apply]; congr 1; exact Subtype.ext (map_X ι ())

lemma boundedPowerSeriesRingHom_mem (f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : boundedPowerSeriesRingHom Z ι hι f ∈ N := Z.mem _

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def boundedMonomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A :=
  boundedConst A (evalMonomial z fun i => I (Sum.inl i)) * boundedX A ^ (I (Sum.inr 0) : ℕ)

lemma coe_boundedMonomialSeries (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : (boundedMonomialSeries z I : PowerSeries A) = monomialSeries z I := rfl

lemma supNorm_boundedX : Desingularization.NonarchimedeanAnalysis.supNorm ((boundedX A : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X _

variable [CharP A p]

theorem isOrthonormalPBasis_boundedPowerSeriesRingHom [CompleteSpace Q] [CharP Q p] (z : σ → A) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (θ : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A →+* _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) (hθ : ∀ f, Desingularization.NonarchimedeanAnalysis.supNorm (θ f : PowerSeries A) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A))
    (hθs : Function.Surjective θ) (F : Subfield Q) (hFc : IsClosed (F : Set Q))
    (hRF : ∀ f, boundedPowerSeriesRingHom Z ι hι f ∈ F)
    (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ f g, ‖x - boundedPowerSeriesRingHom Z ι hι f / boundedPowerSeriesRingHom Z ι hι g‖ < ε)
    (w : σ ⊕ Fin 1 → F) (hwl : ∀ i, (w (Sum.inl i) : Q) = boundedPowerSeriesRingHom Z ι hι (θ (boundedConst A (z i))))
    (hwr : ∀ a, (w (Sum.inr a) : Q) = boundedPowerSeriesRingHom Z ι hι (θ (boundedX A))) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  set ρ := boundedPowerSeriesRingHom Z ι hι
  have hmon : ∀ I : σ ⊕ Fin 1 → Fin p, evalMonomialField (fun m => (w m : Q)) I = ρ (θ (boundedMonomialSeries z I)) := by
    intro I
    rw [evalMonomialField, Fintype.prod_sum_type, Fin.prod_univ_one]
    simp only [hwl, hwr, boundedMonomialSeries, evalMonomial, map_mul, map_pow, map_prod]
  have hsub : ∀ f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A, ((f : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).subtype f := fun _ => rfl
  apply isOrthonormalPBasis_of_dense_subring ρ.range F hFc (by rintro _ ⟨f, rfl⟩; exact hRF f)
    (fun x hx ε hε => by
      obtain ⟨f, g, h⟩ := hFd x hx ε hε
      exact ⟨ρ f, ⟨f, rfl⟩, ρ g, ⟨g, rfl⟩, h⟩) w
  · intro m
    rcases m with i | a
    · show ‖(w (Sum.inl i) : Q)‖ ≤ 1
      rw [hwl, norm_boundedPowerSeriesRingHom, hθ, boundedConst]
      show Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.C (z i) : MvPowerSeries Unit A) ≤ 1
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
      exact (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i
    · show ‖(w (Sum.inr a) : Q)‖ ≤ 1
      rw [hwr, norm_boundedPowerSeriesRingHom, hθ, supNorm_boundedX]
  · rintro _ ⟨f, rfl⟩
    obtain ⟨f0, rfl⟩ := hθs f
    obtain ⟨c, hc, hf0⟩ := exists_eq_sum_monomialSeries_mul_pow z hz f0.1 f0.2
    refine ⟨fun I => ρ (θ ⟨c I, by exact hc I⟩), fun I => ⟨_, rfl⟩, ?_⟩
    have e1 : f0 = ∑ I, boundedMonomialSeries z I * (⟨c I, by exact hc I⟩ : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) ^ p := by
      apply Subtype.ext
      show (f0 : PowerSeries A) = (_root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A).subtype _
      rw [map_sum]
      simpa [map_mul, map_pow, coe_boundedMonomialSeries] using hf0
    rw [e1]
    simp only [map_sum, map_mul, map_pow, hmon]
  · intro c hc J
    choose g hg using hc
    choose g0 hg0 using fun I => hθs (g I)
    have e1 : ∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p = ρ (θ (∑ I, boundedMonomialSeries z I * g0 I ^ p)) := by
      simp only [map_sum, map_mul, map_pow, hmon, hg0, hg]
    rw [e1, norm_boundedPowerSeriesRingHom, hθ, ← hg J, norm_boundedPowerSeriesRingHom, ← hg0 J, hθ]
    have e2 : ((∑ I, boundedMonomialSeries z I * g0 I ^ p : _root_.Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.boundedSeries A) : PowerSeries A) = ∑ I, monomialSeries z I * (g0 I : PowerSeries A) ^ p := by
      rw [hsub, map_sum]; simp [map_mul, map_pow, coe_boundedMonomialSeries]
    rw [e2]
    exact supNorm_pow_le_supNorm_sum_monomialSeries z hz (fun I => (g0 I : PowerSeries A)) (fun I => (g0 I).2) J
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
