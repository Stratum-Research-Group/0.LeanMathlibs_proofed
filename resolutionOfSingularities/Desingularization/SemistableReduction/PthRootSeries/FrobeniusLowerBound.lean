import Desingularization.SemistableReduction.PthRootSeries.IntegralSpanCoeffLowerBound
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma pow_aeval_eq_aeval_pow_frobenius (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    (x : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (G₁ : MvPolynomial (Fin m) P) :
    haveI : ExpChar P p := ExpChar.prime hp.out
    (MvPolynomial.aeval x (MvPolynomial.map ((iterateFrobeniusEquiv P p a).symm : P →+* P) G₁)) ^ p ^ a =
      MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ := by
  have : ExpChar P p := ExpChar.prime hp.out
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)).injective p
  have : ExpChar (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := ExpChar.prime hp.out
  set Fr := iterateFrobeniusEquiv P p a
  set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
  have hG : MvPolynomial.map (Fr : P →+* P) G₂ = G₁ := by
    ext J
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    exact Fr.apply_symm_apply _
  have hcomp : (iterateFrobenius (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p a).comp (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) =
      (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)).comp (Fr : P →+* P) := by
    ext r : 1
    simp [Fr, iterateFrobenius_def]
  rw [← iterateFrobenius_def (R := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    hcomp, ← MvPolynomial.eval₂_map, hG, MvPolynomial.aeval_def]
  rfl

theorem integralSpanCoeffLowerBound_of_pow_eq_subst (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    {S₀ : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} (hS₀ : ∀ f ∈ S₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (c τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hc : IsCoeffwiseInjectiveSubst c)
    (hτ : ∀ l, CoeffsNormLeOne (τ l) ∧ constantCoeff (τ l) = 0)
    (hτinj : ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst τ g)‖)
    {S : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} {x x' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hx : IntegralSpanCoeffLowerBound S x)
    (hx' : ∀ l, x' l ∈ Submodule.span P S₀) (heq : ∀ l, x l ^ p ^ a = subst τ (subst c (x' l))) :
    IntegralSpanCoeffLowerBound S₀ x' := by
  have : ExpChar P p := ExpChar.prime hp.out
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  refine ⟨fun l => ⟨hx' l, fun I => ?_⟩, fun G₁ J => ?_⟩
  · obtain ⟨I₁, h1⟩ := hc.2 (x' l) (isBdd_of_mem_span hS₀ (hx' l)) I
    obtain ⟨I₂, h2⟩ := hτinj (subst c (x' l)) I₁
    rw [← heq] at h2
    exact h1.trans (h2.trans (coeffsNormLeOne_pow (hx.1 l).2 _ I₂))
  · set Fr := iterateFrobeniusEquiv P p a
    set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
    obtain ⟨I₁, h1⟩ := hx.2 G₂ J
    have hkey := pow_aeval_eq_aeval_pow_frobenius p a x G₁
    have hcoef : coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁) =
        coeff I₁ (MvPolynomial.aeval x G₂) ^ p ^ a := by
      rw [← hkey, coeff_smul_pow_char_pow]
    have hG : ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := by
      rw [← norm_pow, MvPolynomial.coeff_map]
      congr 1
      have := Fr.apply_symm_apply (G₁.coeff J)
      rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
      exact this.symm
    have hsub : MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ =
        subst τ (subst c (MvPolynomial.aeval x' G₁)) := by
      simp only [heq]
      rw [← coe_substAlgHom hsc, ← coe_substAlgHom hsτ, ← aeval_algHom_apply, ← aeval_algHom_apply]
    obtain ⟨I₃, h3⟩ := exists_norm_coeff_subst_le (fun l => (hτ l).2) (fun l => (hτ l).1)
      (subst c (MvPolynomial.aeval x' G₁)) (p ^ a • I₁)
    obtain ⟨I₄, h4⟩ := exists_norm_coeff_subst_le (fun l => (hc.1 l).2) (fun l => (hc.1 l).1)
      (MvPolynomial.aeval x' G₁) I₃
    refine ⟨I₄, ?_⟩
    calc ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := hG
      _ ≤ ‖coeff I₁ (MvPolynomial.aeval x G₂)‖ ^ p ^ a :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = ‖coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁)‖ := by
          rw [hcoef, norm_pow]
      _ ≤ ‖coeff I₃ (subst c (MvPolynomial.aeval x' G₁))‖ := by rw [hsub]; exact h3
      _ ≤ _ := h4

lemma IntegralSpanCoeffLowerBound.mono {σ : Type} {S S' : Set (MvPowerSeries σ P)} {x : σ → MvPowerSeries σ P}
    (hx : IntegralSpanCoeffLowerBound S x) (hS : S ⊆ S') : IntegralSpanCoeffLowerBound S' x :=
  ⟨fun l => ⟨Submodule.span_mono hS (hx.1 l).1, (hx.1 l).2⟩, hx.2⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming
