import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiberDatum
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma aeval_pow_frobenius (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    (x : Fin m → series m P) (G₁ : MvPolynomial (Fin m) P) :
    haveI : ExpChar P p := ExpChar.prime hp.out
    (MvPolynomial.aeval x (MvPolynomial.map ((iterateFrobeniusEquiv P p a).symm : P →+* P) G₁)) ^ p ^ a =
      MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ := by
  have : ExpChar P p := ExpChar.prime hp.out
  have : CharP (series m P) p := charP_of_injective_algebraMap (algebraMap P (series m P)).injective p
  have : ExpChar (series m P) p := ExpChar.prime hp.out
  set Fr := iterateFrobeniusEquiv P p a
  set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
  have hG : MvPolynomial.map (Fr : P →+* P) G₂ = G₁ := by
    ext J
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    exact Fr.apply_symm_apply _
  have hcomp : (iterateFrobenius (series m P) p a).comp (algebraMap P (series m P)) =
      (algebraMap P (series m P)).comp (Fr : P →+* P) := by
    ext r : 1
    simp [Fr, iterateFrobenius_def]
  rw [← iterateFrobenius_def (R := series m P), MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    hcomp, ← MvPolynomial.eval₂_map, hG, MvPolynomial.aeval_def]
  rfl

theorem jacobianData_descend (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    {S₀ : Set (series m P)} (hS₀ : ∀ f ∈ S₀, IsBounded f) (c τ : Fin m → series m P) (hc : ComparisonInjective c)
    (hτ : ∀ l, IntegralityCondition (τ l) ∧ constantCoeff (τ l) = 0)
    (hτinj : ∀ (g : series m P) I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst τ g)‖)
    {S : Set (series m P)} {x x' : Fin m → series m P} (hx : FiberDatum S x)
    (hx' : ∀ l, x' l ∈ Submodule.span P S₀) (heq : ∀ l, x l ^ p ^ a = subst τ (subst c (x' l))) :
    FiberDatum S₀ x' := by
  have : ExpChar P p := ExpChar.prime hp.out
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  refine ⟨fun l => ⟨hx' l, fun I => ?_⟩, fun G₁ J => ?_⟩
  · obtain ⟨I₁, h1⟩ := hc.2 (x' l) (hasBoundedCoeffs_of_mem_span hS₀ (hx' l)) I
    obtain ⟨I₂, h2⟩ := hτinj (subst c (x' l)) I₁
    rw [← heq] at h2
    exact h1.trans (h2.trans (isIntegral_pow (hx.1 l).2 _ I₂))
  · set Fr := iterateFrobeniusEquiv P p a
    set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
    obtain ⟨I₁, h1⟩ := hx.2 G₂ J
    have hkey := aeval_pow_frobenius p a x G₁
    have hcoef : coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁) =
        coeff I₁ (MvPolynomial.aeval x G₂) ^ p ^ a := by
      rw [← hkey, coeff_pow_charP]
    have hG : ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := by
      rw [← norm_pow, MvPolynomial.coeff_map]
      congr 1
      have := Fr.apply_symm_apply (G₁.coeff J)
      rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
      exact this.symm
    have hsub : MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ =
        subst τ (subst c (MvPolynomial.aeval x' G₁)) := by
      simp only [heq]
      rw [← coe_substAlgHom hsc, ← coe_substAlgHom hsτ, ← aeval_algHom, ← aeval_algHom]
    obtain ⟨I₃, h3⟩ := exists_coeff_subst_le (fun l => (hτ l).2) (fun l => (hτ l).1)
      (subst c (MvPolynomial.aeval x' G₁)) (p ^ a • I₁)
    obtain ⟨I₄, h4⟩ := exists_coeff_subst_le (fun l => (hc.1 l).2) (fun l => (hc.1 l).1)
      (MvPolynomial.aeval x' G₁) I₃
    refine ⟨I₄, ?_⟩
    calc ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := hG
      _ ≤ ‖coeff I₁ (MvPolynomial.aeval x G₂)‖ ^ p ^ a :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = ‖coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁)‖ := by
          rw [hcoef, norm_pow]
      _ ≤ ‖coeff I₃ (subst c (MvPolynomial.aeval x' G₁))‖ := by rw [hsub]; exact h3
      _ ≤ _ := h4

lemma FiberDatum.mono {σ : Type} {S S' : Set (MvPowerSeries σ P)} {x : σ → MvPowerSeries σ P}
    (hx : FiberDatum S x) (hS : S ⊆ S') : FiberDatum S' x :=
  ⟨fun l => ⟨Submodule.span_mono hS (hx.1 l).1, (hx.1 l).2⟩, hx.2⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel
