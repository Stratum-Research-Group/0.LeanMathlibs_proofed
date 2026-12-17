import Desingularization.SemistableReduction.InitialFrames.CoeffwiseInjectiveSubstitution
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] [PerfectRing Q p] {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}

noncomputable def frobeniusSubstPreimage (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (e : ℕ)
    (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (f : O) : O :=
  ⟨Classical.choose (hroot f ((hO f).1 f.2)), (hO _).2 (Classical.choose_spec (hroot f ((hO f).1 f.2))).1⟩

variable (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g)

include hO hc in
lemma frobeniusSubstPreimage_eq (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusSubstPreimage hO e hroot f = g := by
  have hs := (Classical.choose_spec (hroot f ((hO f).1 f.2))).2
  apply Subtype.ext
  exact eq_of_subst_eq hc (Classical.choose_spec (hroot f ((hO f).1 f.2))).1 ((hO g).1 g.2)
    (hs.symm.trans h)

lemma pow_prime_pow_eq_subst_frobeniusSubstPreimage (f : O) : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (frobeniusSubstPreimage hO e hroot f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :=
  (Classical.choose_spec (hroot f ((hO f).1 f.2))).2

variable (ξ : O →+* Q)

noncomputable def frobeniusRootFun (f : O) : Q := (iterateFrobeniusEquiv Q p e).symm (ξ (frobeniusSubstPreimage hO e hroot f))

lemma frobeniusRootFun_pow_prime_pow (f : O) : frobeniusRootFun hO e hroot ξ f ^ p ^ e = ξ (frobeniusSubstPreimage hO e hroot f) := by
  rw [frobeniusRootFun, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

lemma eq_of_pow_prime_pow_eq {x y : Q} (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  rw [← iterateFrobeniusEquiv_def, ← iterateFrobeniusEquiv_def] at h
  exact (iterateFrobeniusEquiv Q p e).injective h

include hc in
lemma frobeniusRootFun_pow_prime_pow_of_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRootFun hO e hroot ξ f ^ p ^ e = ξ g := by
  rw [frobeniusRootFun_pow_prime_pow, frobeniusSubstPreimage_eq hO hc e hroot f g h]

include hc in
noncomputable def frobeniusRootRingHom : O →+* Q where
  toFun := frobeniusRootFun hO e hroot ξ
  map_one' := by
    apply eq_of_pow_prime_pow_eq e
    rw [frobeniusRootFun_pow_prime_pow_of_eq_subst hO hc e hroot ξ 1 1 (by
      rw [OneMemClass.coe_one, one_pow, ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_one]), map_one,
      one_pow]
  map_mul' f f' := by
    apply eq_of_pow_prime_pow_eq e
    rw [mul_pow, frobeniusRootFun_pow_prime_pow_of_eq_subst hO hc e hroot ξ (f * f') (frobeniusSubstPreimage hO e hroot f * frobeniusSubstPreimage hO e hroot f') (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, subst_mul (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_prime_pow_eq_subst_frobeniusSubstPreimage, ← pow_prime_pow_eq_subst_frobeniusSubstPreimage,
        mul_pow]), map_mul, frobeniusRootFun_pow_prime_pow, frobeniusRootFun_pow_prime_pow]
  map_zero' := by
    apply eq_of_pow_prime_pow_eq e
    rw [frobeniusRootFun_pow_prime_pow_of_eq_subst hO hc e hroot ξ 0 0 (by
      rw [ZeroMemClass.coe_zero, zero_pow (pow_pos hp.out.pos _).ne',
        ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_zero]), map_zero, zero_pow (pow_pos hp.out.pos _).ne']
  map_add' f f' := by
    haveI := charP_mvPowerSeries (n := n) (P := P) (p := p)
    apply eq_of_pow_prime_pow_eq e
    rw [add_pow_char_pow, frobeniusRootFun_pow_prime_pow_of_eq_subst hO hc e hroot ξ (f + f') (frobeniusSubstPreimage hO e hroot f + frobeniusSubstPreimage hO e hroot f') (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, subst_add (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_prime_pow_eq_subst_frobeniusSubstPreimage, ← pow_prime_pow_eq_subst_frobeniusSubstPreimage,
        add_pow_char_pow]), map_add, frobeniusRootFun_pow_prime_pow, frobeniusRootFun_pow_prime_pow]

lemma frobeniusRootRingHom_apply (f : O) : frobeniusRootRingHom hO hc e hroot ξ f = frobeniusRootFun hO e hroot ξ f := rfl

lemma frobeniusRootRingHom_pow_prime_pow_of_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRootRingHom hO hc e hroot ξ f ^ p ^ e = ξ g := frobeniusRootFun_pow_prime_pow_of_eq_subst hO hc e hroot ξ f g h

include hc in
lemma frobeniusRootRingHom_of_eq_subst (f f' : O) (h : (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = subst c (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusRootRingHom hO hc e hroot ξ f' = ξ f := by
  apply eq_of_pow_prime_pow_eq e
  rw [frobeniusRootRingHom_pow_prime_pow_of_eq_subst hO hc e hroot ξ f' (f ^ p ^ e) (by
    rw [h, SubmonoidClass.coe_pow, subst_pow (hasSubst_of_isCoeffwiseInjectiveSubst hc)]), map_pow]

lemma norm_frobeniusRootRingHom (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    ‖frobeniusRootRingHom hO hc e hroot ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have hb := (hO f).1 f.2
  have hg := (hO _).1 (frobeniusSubstPreimage hO e hroot f).2
  rw [← pow_left_inj₀ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq, ← norm_pow, frobeniusRootRingHom_apply, frobeniusRootFun_pow_prime_pow, hξ,
    ← supNorm_subst hc hg, ← pow_prime_pow_eq_subst_frobeniusSubstPreimage, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb]

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
