import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.MonomialDecomposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) := fun I => by
  classical
  simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (1 : series j P) := fun I => by
  rw [coeff_one]; split_ifs <;> simp

lemma hasIntegralCoeffs_pow {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (n : ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

def Closure (ε : ℝ) (f g : series j P) : Prop := ∀ I, ‖coeff I (f - g)‖ ≤ ε

lemma congr_refl {ε : ℝ} (hε : 0 ≤ ε) (f : series j P) : Closure ε f f := fun I => by simpa using hε

lemma Closure.mul {ε : ℝ} {f f' g g' : series j P} (hε : 0 ≤ ε) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g')
    (h1 : Closure ε f f') (h2 : Closure ε g g') : Closure ε (f * g) (f' * g') := fun I => by
  classical
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using norm_coeff_mul_le zero_le_one hε hf h2 I
  · simpa using norm_coeff_mul_le hε zero_le_one h1 hg' I

lemma Closure.pow {ε : ℝ} {f f' : series j P} (hε : 0 ≤ ε) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hf' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f')
    (h : Closure ε f f') (n : ℕ) : Closure ε (f ^ n) (f' ^ n) := by
  induction n with
  | zero => simpa using congr_refl hε (1 : series j P)
  | succ n ih => rw [pow_succ, pow_succ]; exact Closure.mul hε (hasIntegralCoeffs_pow hf n) hf' ih h

lemma monomial_single_eq (τ : Fin j → series j P) (s : Fin j) (n : ℕ) :
    monomialSet τ (Finsupp.single s n) = τ s ^ n := by
  simp [monomialSet, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_monomial {τ : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m)) (I : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (monomialSet τ I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [monomialSum_zero]; exact hasIntegralCoeffs_one
  · intro s n I _ _ ih
    rw [monomialSum_add, monomial_single_eq]; exact hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hτ s) n) ih

lemma congr_monomial {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m))
    (hτ' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ' m)) (h : ∀ m, Closure ε (τ m) (τ' m)) (I : Fin j →₀ ℕ) :
    Closure ε (monomialSet τ I) (monomialSet τ' I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [monomialSum_zero, monomialSum_zero]; exact congr_refl hε _
  · intro s n I _ _ ih
    rw [monomialSum_add, monomialSum_add, monomial_single_eq, monomial_single_eq]
    exact Closure.mul hε (hasIntegralCoeffs_pow (hτ s) n) (hasIntegralCoeffs_monomial hτ' I) (Closure.pow hε (hτ s) (hτ' s) (h s) n) ih

lemma congr_comp [CompleteSpace P] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    {τ τ' : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hτ' : IsAdmissible ρ τ') (h : ∀ m, Closure ε (τ m) (τ' m))
    {f : series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (comparison τ f - comparison τ' f)‖ ≤ ε * supNorm f := by
  rw [map_sub, coeff_comp, coeff_comp, ← Summable.tsum_sub (summable_comp hτ hρ0 hρ1 hf J)
    (summable_comp hτ' hρ0 hρ1 hf J)]
  refine norm_tsum_le_of_le (mul_nonneg hε (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  refine mul_le_mul (norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (supNorm_nonneg f)
  have := congr_monomial hε (fun m => (hτ m).1) (fun m => (hτ' m).1) h I J
  rwa [map_sub] at this

lemma admissible_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : IsAdmissible ρ (fun m => (X m : series j P)) := fun m =>
  ⟨hasIntegralCoeffs_X m, by simpa using hρ0⟩

lemma norm_comp_sub_le [CompleteSpace P] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {δ : Fin j → series j P}
    (hδ : IsAdmissible ρ δ) (hd : ∀ m, Closure ρ (δ m) (X m)) {f : series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (comparison δ f - f)‖ ≤ ρ * supNorm f := by
  have := congr_comp hρ0 hρ1 hρ0 hδ (admissible_X hρ0) hd hf J
  rwa [comp_X_eq_self] at this

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : GlobalFrame p j P)

noncomputable def chartMap (f : series j P) (hf : IsBounded f) : G.E := G.ψ ⟨f, (G.O_eq f).2 hf⟩

lemma norm_substHom {f : series j P} (hf : IsBounded f) : ‖chartMap G f hf‖ = supNorm f := G.iso _

lemma substHom_X (m : Fin j) : chartMap G (X m) (hasBoundedCoeffs_X m) = G.ψ (G.u m) :=
  congrArg G.ψ (Subtype.ext (G.u_eq m).symm)

lemma substHom_sub {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) :
    chartMap G (f - g) (hasBoundedCoeffs_sub hf hg) = chartMap G f hf - chartMap G g hg := by
  unfold chartMap; rw [← map_sub]; rfl

lemma substHom_congr {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) (h : f = g) : chartMap G f hf = chartMap G g hg := by
  subst h; rfl

lemma substHom_coe (f : G.O) : chartMap G (f : series j P) ((G.O_eq f).1 f.2) = G.ψ f := rfl

lemma charP_extension [hp : Fact p.Prime] [CharP P p] : CharP G.E p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : ((p : G.O) : series j P) = 0 := by
    rw [SubringClass.coe_natCast, ← map_natCast (C : P →+* series j P), CharP.cast_eq_zero, map_zero]
  rw [← map_natCast G.ψ, show (p : G.O) = 0 from Subtype.ext h0, map_zero]

end

section
variable {σ : Type} {E : Type u} [CommRing E]

lemma coeff_single_one_mul [DecidableEq σ] (b : σ) (F H : MvPowerSeries σ E) :
    coeff (Finsupp.single b 1) (F * H) =
      constantCoeff F * coeff (Finsupp.single b 1) H + coeff (Finsupp.single b 1) F * constantCoeff H := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
