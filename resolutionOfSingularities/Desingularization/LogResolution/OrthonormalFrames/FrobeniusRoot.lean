import Desingularization.LogResolution.OrthonormalFrames.RadicialSubstitution
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] [PerfectRing Q p] {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}

noncomputable def frobeniusPreimage (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (e : ℕ)
    (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (f : O) : O :=
  ⟨Classical.choose (hroot f ((hO f).1 f.2)), (hO _).2 (Classical.choose_spec (hroot f ((hO f).1 f.2))).1⟩

variable (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g)

include hO hc in
lemma frobeniusPreimage_eq (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusPreimage hO e hroot f = g := by
  have hs := (Classical.choose_spec (hroot f ((hO f).1 f.2))).2
  apply Subtype.ext
  exact eq_of_subst_eq hc (Classical.choose_spec (hroot f ((hO f).1 f.2))).1 ((hO g).1 g.2)
    (hs.symm.trans h)

lemma pow_eq_subst_frobeniusPreimage (f : O) : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (frobeniusPreimage hO e hroot f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :=
  (Classical.choose_spec (hroot f ((hO f).1 f.2))).2

variable (ξ : O →+* Q)

noncomputable def frobeniusRoot (f : O) : Q := (iterateFrobeniusEquiv Q p e).symm (ξ (frobeniusPreimage hO e hroot f))

lemma frobeniusRoot_pow (f : O) : frobeniusRoot hO e hroot ξ f ^ p ^ e = ξ (frobeniusPreimage hO e hroot f) := by
  rw [frobeniusRoot, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

lemma eq_of_pow_char_pow_eq {x y : Q} (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  rw [← iterateFrobeniusEquiv_def, ← iterateFrobeniusEquiv_def] at h
  exact (iterateFrobeniusEquiv Q p e).injective h

include hc in
lemma frobeniusRoot_pow_eq_of_pow_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRoot hO e hroot ξ f ^ p ^ e = ξ g := by
  rw [frobeniusRoot_pow, frobeniusPreimage_eq hO hc e hroot f g h]

include hc in
noncomputable def frobeniusRootHom : O →+* Q where
  toFun := frobeniusRoot hO e hroot ξ
  map_one' := by
    apply eq_of_pow_char_pow_eq e
    rw [frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ 1 1 (by
      rw [OneMemClass.coe_one, one_pow, ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_one]), map_one,
      one_pow]
  map_mul' f f' := by
    apply eq_of_pow_char_pow_eq e
    rw [mul_pow, frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ (f * f') (frobeniusPreimage hO e hroot f * frobeniusPreimage hO e hroot f') (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, subst_mul (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_eq_subst_frobeniusPreimage, ← pow_eq_subst_frobeniusPreimage,
        mul_pow]), map_mul, frobeniusRoot_pow, frobeniusRoot_pow]
  map_zero' := by
    apply eq_of_pow_char_pow_eq e
    rw [frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ 0 0 (by
      rw [ZeroMemClass.coe_zero, zero_pow (pow_pos hp.out.pos _).ne',
        ← MvPowerSeries.substAlgHom_apply (hasSubst_of_isCoeffwiseInjectiveSubst hc), map_zero]), map_zero, zero_pow (pow_pos hp.out.pos _).ne']
  map_add' f f' := by
    haveI := charP_polydiscSeries (n := n) (P := P) (p := p)
    apply eq_of_pow_char_pow_eq e
    rw [add_pow_char_pow, frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ (f + f') (frobeniusPreimage hO e hroot f + frobeniusPreimage hO e hroot f') (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, subst_add (hasSubst_of_isCoeffwiseInjectiveSubst hc), ← pow_eq_subst_frobeniusPreimage, ← pow_eq_subst_frobeniusPreimage,
        add_pow_char_pow]), map_add, frobeniusRoot_pow, frobeniusRoot_pow]

lemma frobeniusRootHom_apply (f : O) : frobeniusRootHom hO hc e hroot ξ f = frobeniusRoot hO e hroot ξ f := rfl

lemma frobeniusRootHom_pow_eq_of_pow_eq_subst (f g : O) (h : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ p ^ e = subst c (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :
    frobeniusRootHom hO hc e hroot ξ f ^ p ^ e = ξ g := frobeniusRoot_pow_eq_of_pow_eq_subst hO hc e hroot ξ f g h

include hc in
lemma frobeniusRootHom_eq_of_eq_subst (f f' : O) (h : (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = subst c (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) : frobeniusRootHom hO hc e hroot ξ f' = ξ f := by
  apply eq_of_pow_char_pow_eq e
  rw [frobeniusRootHom_pow_eq_of_pow_eq_subst hO hc e hroot ξ f' (f ^ p ^ e) (by
    rw [h, SubmonoidClass.coe_pow, subst_pow (hasSubst_of_isCoeffwiseInjectiveSubst hc)]), map_pow]

lemma norm_frobeniusRootHom (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    ‖frobeniusRootHom hO hc e hroot ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have hb := (hO f).1 f.2
  have hg := (hO _).1 (frobeniusPreimage hO e hroot f).2
  rw [← pow_left_inj₀ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq, ← norm_pow, frobeniusRootHom_apply, frobeniusRoot_pow, hξ,
    ← supNorm_subst hc hg, ← pow_eq_subst_frobeniusPreimage, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb]

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
