import Desingularization.SemistableReduction.TaylorPolydiscs.MonomialExponents
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  classical
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma isIntegral_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_one]; split_ifs <;> simp

lemma isIntegral_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

def CoeffwiseClose (ε : ℝ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ I, ‖coeff I (f - g)‖ ≤ ε

lemma coeffwiseClose_refl {ε : ℝ} (hε : 0 ≤ ε) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : CoeffwiseClose ε f f := fun I => by simpa using hε

lemma CoeffwiseClose.mul {ε : ℝ} {f f' g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g')
    (h1 : CoeffwiseClose ε f f') (h2 : CoeffwiseClose ε g g') : CoeffwiseClose ε (f * g) (f' * g') := fun I => by
  classical
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hε hf h2 I
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hε zero_le_one h1 hg' I

lemma CoeffwiseClose.pow {ε : ℝ} {f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hf' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f')
    (h : CoeffwiseClose ε f f') (n : ℕ) : CoeffwiseClose ε (f ^ n) (f' ^ n) := by
  induction n with
  | zero => simpa using coeffwiseClose_refl hε (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  | succ n ih => rw [pow_succ, pow_succ]; exact CoeffwiseClose.mul hε (isIntegral_pow hf n) hf' ih h

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : Fin j) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single s n) = τ s ^ n := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma isIntegral_monomialSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero]; exact isIntegral_one
  · intro s n I _ _ ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single]; exact isIntegral_mul (isIntegral_pow (hτ s) n) ih

lemma coeffwiseClose_monomialSubst {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hτ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' m)) (h : ∀ m, CoeffwiseClose ε (τ m) (τ' m)) (I : Fin j →₀ ℕ) :
    CoeffwiseClose ε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ' I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero]; exact coeffwiseClose_refl hε _
  · intro s n I _ _ ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single, monomialSubst_single]
    exact CoeffwiseClose.mul hε (isIntegral_pow (hτ s) n) (isIntegral_monomialSubst hτ' I) (CoeffwiseClose.pow hε (hτ s) (hτ' s) (h s) n) ih

lemma norm_coeff_comp_sub_comp_le [CompleteSpace P] {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ') (h : ∀ m, CoeffwiseClose ε (τ m) (τ' m))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' f)‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← Summable.tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ' hρ0 hρ1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have := coeffwiseClose_monomialSubst hε (fun m => (hτ m).1) (fun m => (hτ' m).1) h I J
  rwa [map_sub] at this

lemma admissible_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
  ⟨isIntegral_X m, by simpa using hρ0⟩

lemma norm_coeff_comp_sub_self_le [CompleteSpace P] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffwiseClose ρ (δ m) (X m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have := norm_coeff_comp_sub_comp_le hρ0 hρ1 hρ0 hδ (admissible_X hρ0) hd hf J
  rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self] at this

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def toGaussField (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : G.E := G.ψ ⟨f, (G.O_eq f).2 hf⟩

lemma norm_toGaussField {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖toGaussField G f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := G.iso _

lemma toGaussField_X (m : Fin j) : toGaussField G (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) = G.ψ (G.u m) :=
  congrArg G.ψ (Subtype.ext (G.u_eq m).symm)

lemma toGaussField_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    toGaussField G (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) = toGaussField G f hf - toGaussField G g hg := by
  unfold toGaussField; rw [← map_sub]; rfl

lemma toGaussField_congr {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : f = g) : toGaussField G f hf = toGaussField G g hg := by
  subst h; rfl

lemma toGaussField_coe (f : G.O) : toGaussField G (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ((G.O_eq f).1 f.2) = G.ψ f := rfl

lemma charP_field [hp : Fact p.Prime] [CharP P p] : CharP G.E p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : ((p : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
    rw [SubringClass.coe_natCast, ← map_natCast (C : P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), CharP.cast_eq_zero, map_zero]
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
end Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions
