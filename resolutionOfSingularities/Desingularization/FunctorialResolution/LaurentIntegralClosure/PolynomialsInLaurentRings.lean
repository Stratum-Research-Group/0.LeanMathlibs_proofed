import Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.ScaleRoots
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.PolynomialsInLaurentRings
universe u

section

open Polynomial

noncomputable section

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt (r : ℕ) : (Fin r →₀ ℕ) →+ (Fin r → ℤ) where
  toFun m := fun i => (m i : ℤ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt_injective (r : ℕ) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r) := fun m m' h => by
  ext i
  have h' : ((m i : ℕ) : ℤ) = m' i := congrFun h i
  exact_mod_cast h'

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent (R : Type u) [CommRing R] (r : ℕ) : MvPolynomial (Fin r) R →+* AddMonoidAlgebra R (Fin r → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom R (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent_injective (R : Type u) [CommRing R] (r : ℕ) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent R r) :=
  AddMonoidAlgebra.mapDomain_injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt_injective r)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_natExponentsToInt {R : Type u} [CommRing R] {r : ℕ} (p : MvPolynomial (Fin r) R) (m : Fin r →₀ ℕ) :
    (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent R r p).coeff (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r m) = p.coeff m :=
  Finsupp.mapDomain_apply_of_injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt_injective r) _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_of_not_mem_range {R : Type u} [CommRing R] {r : ℕ} (p : MvPolynomial (Fin r) R) (n : Fin r → ℤ)
    (hn : n ∉ Set.range (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r)) : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent R r p).coeff n = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hn

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.HasNonnegExponents {R : Type u} [CommRing R] {r : ℕ} (f : AddMonoidAlgebra R (Fin r → ℤ)) : Prop :=
  ∀ n, f.coeff n ≠ 0 → ∀ i, 0 ≤ n i

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_natExponentsToInt {r : ℕ} (n : Fin r → ℤ) (hn : ∀ i, 0 ≤ n i) : n ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i => (n i).toNat), funext fun i => by
    show ((n i).toNat : ℤ) = n i
    exact Int.toNat_of_nonneg (hn i)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_polynomialToLaurent_eq_of_hasNonnegExponents {R : Type u} [CommRing R] {r : ℕ} (f : AddMonoidAlgebra R (Fin r → ℤ)) (hf : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.HasNonnegExponents f) :
    ∃ p, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent R r p = f :=
  ⟨AddMonoidAlgebra.comapDomain (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r) (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt_injective r) f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun n hn => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_natExponentsToInt n (hf n (Finsupp.mem_support_iff.mp hn))) _⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent_map {E F : Type u} [CommRing E] [CommRing F] (g : E →+* F) {r : ℕ} (p : MvPolynomial (Fin r) E) :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent F r (MvPolynomial.map g p) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) g (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent E r p) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  show (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent F r (MvPolynomial.map g p)).coeff n = (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) g (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent E r p)).coeff n
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  by_cases hn : n ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.natExponentsToInt r)
  · obtain ⟨m, rfl⟩ := hn
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_natExponentsToInt, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_natExponentsToInt]
    exact MvPolynomial.coeff_map g p m
  · rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_of_not_mem_range _ _ hn, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_of_not_mem_range _ _ hn, map_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_exponent_lower_bound {R : Type u} [CommRing R] {r : ℕ} (S : Finset (AddMonoidAlgebra R (Fin r → ℤ))) :
    ∃ B : ℕ, ∀ f ∈ S, ∀ n, f.coeff n ≠ 0 → ∀ i, -(B : ℤ) ≤ n i := by
  classical
  refine ⟨∑ f ∈ S, ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs, fun f hf n hn i => ?_⟩
  have h1 : (n i).natAbs ≤ ∑ i, (n i).natAbs :=
    Finset.single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ i, (n i).natAbs ≤ ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs :=
    Finset.single_le_sum (f := fun n : Fin r → ℤ => ∑ i, (n i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hn)
  have h3 : ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs ≤ ∑ f ∈ S, ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs :=
    Finset.single_le_sum (f := fun f : AddMonoidAlgebra R (Fin r → ℤ) => ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs)
      (fun _ _ => Nat.zero_le _) hf
  have h4 : (n i).natAbs ≤ ∑ f ∈ S, ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs := h1.trans (h2.trans h3)
  have h5 : -((n i).natAbs : ℤ) ≤ n i := by
    have := Int.natAbs_le_self_sq (n i)
    omega
  have h6 : ((n i).natAbs : ℤ) ≤ ((∑ f ∈ S, ∑ n ∈ f.coeff.support, ∑ i, (n i).natAbs : ℕ) : ℤ) := by
    exact_mod_cast h4
  omega

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial (R : Type u) [CommRing R] (r : ℕ) (B : ℕ) : AddMonoidAlgebra R (Fin r → ℤ) :=
  AddMonoidAlgebra.single (fun _ => (B : ℤ)) 1

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_shift_pow_mul {R : Type u} [CommRing R] {r : ℕ} (B k : ℕ) (f : AddMonoidAlgebra R (Fin r → ℤ))
    (n : Fin r → ℤ) : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial R r B ^ k * f).coeff n = f.coeff (n - fun _ => ((k * B : ℕ) : ℤ)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Nat.cast_mul]
  ring

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.hasNonnegExponents_shift_pow_mul {R : Type u} [CommRing R] {r : ℕ} (B k : ℕ) (hk : 1 ≤ k) (f : AddMonoidAlgebra R (Fin r → ℤ))
    (hf : ∀ n, f.coeff n ≠ 0 → ∀ i, -(B : ℤ) ≤ n i) : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.HasNonnegExponents (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial R r B ^ k * f) := by
  intro n hn i
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_shift_pow_mul] at hn
  have h := hf _ hn i
  simp only [Pi.sub_apply] at h
  have : (B : ℤ) ≤ ((k * B : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left B hk
  omega

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.isIntegral_coeff_of_isIntegralElem {E F : Type u} [CommRing E] [CommRing F] [Algebra E F] {r : ℕ}
    (z : AddMonoidAlgebra F (Fin r → ℤ))
    (hz : (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap E F)).IsIntegralElem z) (n : Fin r → ℤ) :
    IsIntegral E (z.coeff n) := by
  classical
  obtain ⟨P, hPm, hP⟩ := hz
  obtain ⟨B₁, hB₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_exponent_lower_bound ({z} : Finset (AddMonoidAlgebra F (Fin r → ℤ)))
  obtain ⟨B₂, hB₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_exponent_lower_bound (P.support.image P.coeff)
  set g := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap E F) with hgdef
  set B := B₁ + B₂
  have hs : g (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B) = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial F r B := by
    rw [hgdef, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl
  have hQm : (P.scaleRoots (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B)).Monic := (monic_scaleRoots_iff _).mpr hPm
  have hQ : eval₂ g (g (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B) * z) (P.scaleRoots (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B)) = 0 := scaleRoots_eval₂_eq_zero g hP
  have hQpos : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.HasNonnegExponents ((P.scaleRoots (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B)).coeff i) := by
    intro i
    rw [coeff_scaleRoots, mul_comm]
    by_cases hi : i < P.natDegree
    · refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.hasNonnegExponents_shift_pow_mul B _ (by omega) _ (fun m hm j => ?_)
      have hPi : P.coeff i ≠ 0 := fun h0 => hm (by rw [h0, AddMonoidAlgebra.coeff_zero]; rfl)
      have := hB₂ (P.coeff i) (Finset.mem_image_of_mem _ (mem_support_iff.mpr hPi)) m hm j
      omega
    · have hd : P.natDegree - i = 0 := by omega
      rw [hd, pow_zero, one_mul]
      by_cases heq : i = P.natDegree
      · rw [heq, ← leadingCoeff, hPm.leadingCoeff]
        intro m hm j
        have : m = 0 := by
          by_contra hm0
          exact hm (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hm0)])
        rw [this]; exact le_rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        intro m hm
        exact absurd (by rw [AddMonoidAlgebra.coeff_zero]; rfl) hm
  have hlift : P.scaleRoots (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial E r B) ∈ Polynomial.lifts (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent E r) :=
    (lifts_iff_coeff_lifts _).mpr fun i => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_polynomialToLaurent_eq_of_hasNonnegExponents _ (hQpos i)
  obtain ⟨Q', hQ'map, -, hQ'm⟩ := lifts_and_natDegree_eq_and_monic hlift hQm
  have hzB : ∀ m, z.coeff m ≠ 0 → ∀ i, -(B : ℤ) ≤ m i := fun m hm i => by
    have := hB₁ z (Finset.mem_singleton_self z) m hm i
    omega
  obtain ⟨p, hp⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_polynomialToLaurent_eq_of_hasNonnegExponents _ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.hasNonnegExponents_shift_pow_mul B 1 le_rfl z hzB)
  have hcomp : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent F r).comp (algebraMap (MvPolynomial (Fin r) E) (MvPolynomial (Fin r) F)) = g.comp (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent E r) :=
    RingHom.ext fun q => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent_map (algebraMap E F) q
  have hint : IsIntegral (MvPolynomial (Fin r) E) p := by
    refine ⟨Q', hQ'm, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.polynomialToLaurent_injective F r ?_⟩
    rw [map_zero, hom_eval₂, hcomp, hp, pow_one, ← hs, ← eval₂_map, hQ'map]
    exact hQ
  have hcoeff := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hint
  by_cases hzn : z.coeff n = 0
  · rw [hzn]; exact isIntegral_zero
  have hn0 : ∀ i, 0 ≤ ((n + fun _ => ((1 * B : ℕ) : ℤ)) : Fin r → ℤ) i := fun i => by
    have := hzB n hzn i
    simp only [Pi.add_apply, one_mul]
    omega
  obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_natExponentsToInt _ hn0
  have h1 : z.coeff n = (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.shiftMonomial F r B ^ 1 * z).coeff (n + fun _ => ((1 * B : ℕ) : ℤ)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_shift_pow_mul]
    congr 1
    ext i
    simp
  rw [h1, ← hp, ← hm, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_polynomialToLaurent_natExponentsToInt]
  exact hcoeff m

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.PolynomialsInLaurentRings
