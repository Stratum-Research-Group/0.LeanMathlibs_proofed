import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PowerSeriesRoot
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [CharP Q p] [PerfectRing Q p] {c : Fin n → series n P}
  {O : Subalgebra P (series n P)}

noncomputable def GaloisSubgroup (hO : ∀ f, f ∈ O ↔ IsBounded f) (e : ℕ)
    (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (f : O) : O :=
  ⟨Classical.choose (hroot f ((hO f).1 f.2)), (hO _).2 (Classical.choose_spec (hroot f ((hO f).1 f.2))).1⟩

variable (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g)

include hO hc in
lemma series_eq (f g : O) (h : (f : series n P) ^ p ^ e = subst c (g : series n P)) : GaloisSubgroup hO e hroot f = g := by
  have hspec := Classical.choose_spec (hroot f ((hO f).1 f.2))
  apply Subtype.ext
  exact subst_injective hc hspec.1 ((hO g).1 g.2) (hspec.2.symm.trans h)

lemma series_spec (f : O) : (f : series n P) ^ p ^ e = subst c (GaloisSubgroup hO e hroot f : series n P) :=
  (Classical.choose_spec (hroot f ((hO f).1 f.2))).2

variable (ξ : O →+* Q)

noncomputable def comparisonMapLiftFun (f : O) : Q := (iterateFrobeniusEquiv Q p e).symm (ξ (GaloisSubgroup hO e hroot f))

lemma linearMap_pow (f : O) : comparisonMapLiftFun hO e hroot ξ f ^ p ^ e = ξ (GaloisSubgroup hO e hroot f) := by
  rw [comparisonMapLiftFun, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

lemma frobenius_injective {x y : Q} (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  rw [← iterateFrobeniusEquiv_def, ← iterateFrobeniusEquiv_def] at h
  exact (iterateFrobeniusEquiv Q p e).injective h

include hc in
lemma linearMap_comp_char (f g : O) (h : (f : series n P) ^ p ^ e = subst c (g : series n P)) :
    comparisonMapLiftFun hO e hroot ξ f ^ p ^ e = ξ g := by
  rw [linearMap_pow, series_eq hO hc e hroot f g h]

include hc in
noncomputable def comparisonMapLift : O →+* Q where
  toFun := comparisonMapLiftFun hO e hroot ξ
  map_one' := by
    apply frobenius_injective e
    rw [linearMap_comp_char hO hc e hroot ξ 1 1 (by
      rw [OneMemClass.coe_one, one_pow, ← substAlgHom_apply (hasSubst_const hc), map_one]), map_one,
      one_pow]
  map_mul' f f' := by
    apply frobenius_injective e
    rw [mul_pow, linearMap_comp_char hO hc e hroot ξ (f * f') (GaloisSubgroup hO e hroot f * GaloisSubgroup hO e hroot f') (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, subst_mul (hasSubst_const hc), ← series_spec, ← series_spec,
        mul_pow]), map_mul, linearMap_pow, linearMap_pow]
  map_zero' := by
    apply frobenius_injective e
    rw [linearMap_comp_char hO hc e hroot ξ 0 0 (by
      rw [ZeroMemClass.coe_zero, zero_pow (pow_pos hp.out.pos _).ne',
        ← substAlgHom_apply (hasSubst_const hc), map_zero]), map_zero, zero_pow (pow_pos hp.out.pos _).ne']
  map_add' f f' := by
    haveI := charP_powerSeries (n := n) (P := P) (p := p)
    apply frobenius_injective e
    rw [add_pow_char_pow, linearMap_comp_char hO hc e hroot ξ (f + f') (GaloisSubgroup hO e hroot f + GaloisSubgroup hO e hroot f') (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, subst_add (hasSubst_const hc), ← series_spec, ← series_spec,
        add_pow_char_pow]), map_add, linearMap_pow, linearMap_pow]

lemma linearMap_apply (f : O) : comparisonMapLift hO hc e hroot ξ f = comparisonMapLiftFun hO e hroot ξ f := rfl

lemma linearMap_char_eq (f g : O) (h : (f : series n P) ^ p ^ e = subst c (g : series n P)) :
    comparisonMapLift hO hc e hroot ξ f ^ p ^ e = ξ g := linearMap_comp_char hO hc e hroot ξ f g h

include hc in
lemma linearMap_C (f f' : O) (h : (f' : series n P) = subst c (f : series n P)) : comparisonMapLift hO hc e hroot ξ f' = ξ f := by
  apply frobenius_injective e
  rw [linearMap_char_eq hO hc e hroot ξ f' (f ^ p ^ e) (by
    rw [h, SubmonoidClass.coe_pow, subst_pow (hasSubst_const hc)]), map_pow]

lemma linearMap_bijective (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) (f : O) :
    ‖comparisonMapLift hO hc e hroot ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have hb := (hO f).1 f.2
  have hg := (hO _).1 (GaloisSubgroup hO e hroot f).2
  rw [← pow_left_inj₀ (norm_nonneg _) (supNorm_nonneg _) hq, ← norm_pow, linearMap_apply, linearMap_pow, hξ,
    ← supNorm_subst hc hg, ← series_spec, supNorm_pow hb]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
