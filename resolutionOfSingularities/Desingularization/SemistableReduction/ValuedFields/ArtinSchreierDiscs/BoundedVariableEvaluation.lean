import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistComposition
open scoped NNReal
open MvPowerSeries (map map_C map_X)

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm IsOrthogonalBasis)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open PowerSeries (coeff C X)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {N₀ N : Subfield Q} (Z : SeriesFieldData N₀ N)
  {A : Type u} [NormedField A] [IsUltrametricDist A] (ι : A →+* N₀) (hι : ∀ x, ‖ι x‖ = ‖x‖)

noncomputable def rho : IsBoundedSeries A →+* Q where
  toFun f := Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩
  map_one' := by
    have := Z.cst 1 ⟨map ι (1 : IsBoundedSeries A).1, hasBoundedCoeffs_map ι hι (1 : IsBoundedSeries A).2⟩ (by
      show map ι (1 : PowerSeries A) = _; rw [map_one]; rfl)
    simpa using this
  map_mul' f g := Z.mul _ _ _ (by show map ι (f.1 * g.1) = _; rw [map_mul])
  map_zero' := by
    have := Z.cst 0 ⟨map ι (0 : IsBoundedSeries A).1, hasBoundedCoeffs_map ι hι (0 : IsBoundedSeries A).2⟩ (by
      show map ι (0 : PowerSeries A) = _; rw [map_zero, map_zero])
    simpa using this
  map_add' f g := Z.add _ _ _ (by show map ι (f.1 + g.1) = _; rw [map_add])

lemma rhoHom_apply (f : IsBoundedSeries A) : rho Z ι hι f = Z.ζ ⟨map ι f.1, hasBoundedCoeffs_map ι hι f.2⟩ := rfl

lemma norm_rhoHom (f : IsBoundedSeries A) : ‖rho Z ι hι f‖ = supNorm (f : PowerSeries A) :=
  (Z.iso _).trans (supNorm_map ι hι _)

lemma rhoHom_constant (a : A) : rho Z ι hι (seriesCoeff A a) = ι a := Z.cst (ι a) _ (map_C ι a)

noncomputable def basePoint (A : Type u) [NormedField A] [IsUltrametricDist A] : IsBoundedSeries A := ⟨X, hasBoundedCoeffs_X _⟩

lemma rhoHom_boundedX : rho Z ι hι (basePoint A) = Z.ζ ⟨X, hasBoundedCoeffs_X _⟩ := by
  rw [rhoHom_apply]; congr 1; exact Subtype.ext (map_X ι ())

lemma rhoHom_mem (f : IsBoundedSeries A) : rho Z ι hι f ∈ N := Z.mem _

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def monomialBasis (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : IsBoundedSeries A :=
  seriesCoeff A (monomialAlgebraMap z fun i => I (Sum.inl i)) * basePoint A ^ (I (Sum.inr 0) : ℕ)

lemma coe_mkBounded (z : σ → A) (I : σ ⊕ Fin 1 → Fin p) : (monomialBasis z I : PowerSeries A) = monomialSeries z I := rfl

lemma supNorm_boundedX : supNorm ((basePoint A : IsBoundedSeries A) : PowerSeries A) = 1 := supNorm_X _

variable [CharP A p]

theorem opNorm_series [CompleteSpace Q] [CharP Q p] (z : σ → A) (hz : IsOrthogonalBasis p z)
    (θ : IsBoundedSeries A →+* IsBoundedSeries A) (hθ : ∀ f, supNorm (θ f : PowerSeries A) = supNorm (f : PowerSeries A))
    (hθs : Function.Surjective θ) (F : Subfield Q) (hFc : IsClosed (F : Set Q))
    (hRF : ∀ f, rho Z ι hι f ∈ F)
    (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ f g, ‖x - rho Z ι hι f / rho Z ι hι g‖ < ε)
    (w : σ ⊕ Fin 1 → F) (hwl : ∀ i, (w (Sum.inl i) : Q) = rho Z ι hι (θ (seriesCoeff A (z i))))
    (hwr : ∀ a, (w (Sum.inr a) : Q) = rho Z ι hι (θ (basePoint A))) : IsOrthogonalBasis p w := by
  set ρ := rho Z ι hι
  have hmon : ∀ I : σ ⊕ Fin 1 → Fin p, monomialQuotient (fun m => (w m : Q)) I = ρ (θ (monomialBasis z I)) := by
    intro I
    rw [monomialQuotient, Fintype.prod_sum_type, Fin.prod_univ_one]
    simp only [hwl, hwr, monomialBasis, monomialAlgebraMap, map_mul, map_pow, map_prod]
  have hsub : ∀ f : IsBoundedSeries A, ((f : IsBoundedSeries A) : PowerSeries A) = (IsBoundedSeries A).subtype f := fun _ => rfl
  apply opNorm_closure ρ.range F hFc (by rintro _ ⟨f, rfl⟩; exact hRF f)
    (fun x hx ε hε => by
      obtain ⟨f, g, h⟩ := hFd x hx ε hε
      exact ⟨ρ f, ⟨f, rfl⟩, ρ g, ⟨g, rfl⟩, h⟩) w
  · intro m
    rcases m with i | a
    · show ‖(w (Sum.inl i) : Q)‖ ≤ 1
      rw [hwl, norm_rhoHom, hθ, seriesCoeff]
      show supNorm (MvPowerSeries.C (z i) : MvPowerSeries Unit A) ≤ 1
      rw [supNorm_C]
      exact (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i
    · show ‖(w (Sum.inr a) : Q)‖ ≤ 1
      rw [hwr, norm_rhoHom, hθ, supNorm_boundedX]
  · rintro _ ⟨f, rfl⟩
    obtain ⟨f0, rfl⟩ := hθs f
    obtain ⟨c, hc, hf0⟩ := series_mem_span z hz f0.1 f0.2
    refine ⟨fun I => ρ (θ ⟨c I, by exact hc I⟩), fun I => ⟨_, rfl⟩, ?_⟩
    have e1 : f0 = ∑ I, monomialBasis z I * (⟨c I, by exact hc I⟩ : IsBoundedSeries A) ^ p := by
      apply Subtype.ext
      show (f0 : PowerSeries A) = (IsBoundedSeries A).subtype _
      rw [map_sum]
      simpa [map_mul, map_pow, coe_mkBounded] using hf0
    rw [e1]
    simp only [map_sum, map_mul, map_pow, hmon]
  · intro c hc J
    choose g hg using hc
    choose g0 hg0 using fun I => hθs (g I)
    have e1 : ∑ I, monomialQuotient (fun m => (w m : Q)) I * c I ^ p = ρ (θ (∑ I, monomialBasis z I * g0 I ^ p)) := by
      simp only [map_sum, map_mul, map_pow, hmon, hg0, hg]
    rw [e1, norm_rhoHom, hθ, ← hg J, norm_rhoHom, ← hg0 J, hθ]
    have e2 : ((∑ I, monomialBasis z I * g0 I ^ p : IsBoundedSeries A) : PowerSeries A) =
        ∑ I, monomialSeries z I * (g0 I : PowerSeries A) ^ p := by
      rw [hsub, map_sum]; simp [map_mul, map_pow, coe_mkBounded]
    rw [e2]
    exact series_orthogonal z hz (fun I => (g0 I : PowerSeries A)) (fun I => (g0 I).2) J
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
