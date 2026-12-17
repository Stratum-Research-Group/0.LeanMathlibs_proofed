import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PBasisOfRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.EtaleRadicial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u

variable {r s' k : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {q : Fin s' → Fin r → ℤ} {w : Fin k → Fin r → ℤ}

structure IsBasisDecomposition (Q : AddSubmonoid (Fin r → ℤ)) (q : Fin s' → Fin r → ℤ) (w : Fin k → Fin r → ℤ) : Prop where
  hu : ∀ z : Fin r → ℤ, ∃! uv : (Fin s' → ℤ) × (Fin k → ℤ), z = ∑ l, uv.1 l • q l + ∑ m, uv.2 m • w m
  hQ : ∀ z, z ∈ Q ↔ ∃ (u : Fin s' → ℕ) (v' : Fin k → ℤ), z = ∑ l, (u l : ℤ) • q l + ∑ m, v' m • w m

theorem sum_single_smul {n : ℕ} (x : Fin n → Fin r → ℤ) (i : Fin n) (a : ℤ) :
    ∑ j, (Pi.single i a : Fin n → ℤ) j • x j = a • x i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

@[elab_as_elim]
theorem triple_addCases {a b c : ℕ} {motive : Fin (a + b + c) → Prop} (hl : ∀ l, motive (Fin.castAdd c (Fin.castAdd b l)))
    (hm : ∀ m, motive (Fin.castAdd c (Fin.natAdd a m))) (hj : ∀ j, motive (Fin.natAdd (a + b) j)) (i : Fin (a + b + c)) :
    motive i :=
  Fin.addCases (fun i => Fin.addCases (motive := fun i => motive (Fin.castAdd c i)) hl hm i) hj i

namespace IsBasisDecomposition
variable (h : IsBasisDecomposition Q q w)
include h

theorem sum_smul_w_mem (v : Fin k → ℤ) : ∑ m, v m • w m ∈ Q := (h.hQ _).2 ⟨0, v, by simp⟩

theorem w_mem (m : Fin k) : w m ∈ Q := by
  have := h.sum_smul_w_mem (Pi.single m 1); rwa [sum_single_smul, one_smul] at this

theorem neg_w_mem (m : Fin k) : -w m ∈ Q := by
  have := h.sum_smul_w_mem (Pi.single m (-1)); rwa [sum_single_smul, neg_one_smul] at this

theorem q_mem (l : Fin s') : q l ∈ Q := by
  refine (h.hQ _).2 ⟨Pi.single l 1, 0, ?_⟩
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
  simp

noncomputable def coordinates (z : Fin r → ℤ) : (Fin s' → ℤ) × (Fin k → ℤ) := (h.hu z).exists.choose

theorem eq_sum_coeffs (z : Fin r → ℤ) : z = ∑ l, (h.coordinates z).1 l • q l + ∑ m, (h.coordinates z).2 m • w m := (h.hu z).exists.choose_spec

theorem coeffs_eq_of_eq_sum {z : Fin r → ℤ} (u : Fin s' → ℤ) (v : Fin k → ℤ) (e : z = ∑ l, u l • q l + ∑ m, v m • w m) :
    h.coordinates z = (u, v) := (h.hu z).unique (h.eq_sum_coeffs z) e

theorem coeffs_add (a b : Fin r → ℤ) : h.coordinates (a + b) = h.coordinates a + h.coordinates b := by
  refine h.coeffs_eq_of_eq_sum _ _ ?_
  conv_lhs => rw [h.eq_sum_coeffs a, h.eq_sum_coeffs b]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem coeffs_fst_nonneg_of_mem {z : Fin r → ℤ} (hz : z ∈ Q) (l : Fin s') : 0 ≤ (h.coordinates z).1 l := by
  obtain ⟨u, v, e⟩ := (h.hQ z).1 hz
  rw [h.coeffs_eq_of_eq_sum (fun l => (u l : ℤ)) v e]
  exact Int.natCast_nonneg _

noncomputable def monoidHomOfValues {M : Type*} [CommMonoid M] (x : Fin s' → M) (U : Fin k → Mˣ) : Multiplicative Q →* M where
  toFun z := (∏ l, x l ^ ((h.coordinates z.toAdd.1).1 l).toNat) * ((∏ m, U m ^ (h.coordinates z.toAdd.1).2 m : Mˣ) : M)
  map_one' := by
    have : h.coordinates 0 = (0, 0) := h.coeffs_eq_of_eq_sum 0 0 (by simp)
    simp [this]
  map_mul' a b := by
    have e : h.coordinates (a * b).toAdd.1 = h.coordinates a.toAdd.1 + h.coordinates b.toAdd.1 := h.coeffs_add _ _
    rw [e]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul,
      Int.toNat_add (h.coeffs_fst_nonneg_of_mem a.toAdd.2 _) (h.coeffs_fst_nonneg_of_mem b.toAdd.2 _), pow_add]
    exact mul_mul_mul_comm _ _ _ _

theorem lift_ofAdd_q {M : Type*} [CommMonoid M] (x : Fin s' → M) (U : Fin k → Mˣ) (l : Fin s') :
    h.monoidHomOfValues x U (Multiplicative.ofAdd ⟨q l, h.q_mem l⟩) = x l := by
  have : h.coordinates (q l) = (Pi.single l 1, 0) := h.coeffs_eq_of_eq_sum _ _ (by rw [sum_single_smul]; simp)
  show (∏ l', x l' ^ ((h.coordinates (q l)).1 l').toNat) * ((∏ m, U m ^ (h.coordinates (q l)).2 m : Mˣ) : M) = _
  rw [this, Finset.prod_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem lift_ofAdd_w {M : Type*} [CommMonoid M] (x : Fin s' → M) (U : Fin k → Mˣ) (m : Fin k) :
    h.monoidHomOfValues x U (Multiplicative.ofAdd ⟨w m, h.w_mem m⟩) = U m := by
  have : h.coordinates (w m) = (0, Pi.single m 1) := h.coeffs_eq_of_eq_sum _ _ (by rw [sum_single_smul]; simp)
  show (∏ l', x l' ^ ((h.coordinates (w m)).1 l').toNat) * ((∏ m', U m' ^ (h.coordinates (w m)).2 m' : Mˣ) : M) = _
  rw [this, Finset.prod_eq_single m (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem map_w_mul_map_neg_w_eq_one {M : Type*} [CommMonoid M] (ν : Multiplicative Q →* M) (m : Fin k) :
    ν (Multiplicative.ofAdd ⟨w m, h.w_mem m⟩) * ν (Multiplicative.ofAdd ⟨-w m, h.neg_w_mem m⟩) = 1 := by
  rw [← map_mul, ← ofAdd_add, ← ν.map_one]
  congr 2
  exact Subtype.ext (add_neg_cancel _)

theorem monoidHom_ext {M : Type*} [CommMonoid M] (ν ν' : Multiplicative Q →* M)
    (hq : ∀ l, ν (Multiplicative.ofAdd ⟨q l, h.q_mem l⟩) = ν' (Multiplicative.ofAdd ⟨q l, h.q_mem l⟩))
    (hw : ∀ m, ν (Multiplicative.ofAdd ⟨w m, h.w_mem m⟩) = ν' (Multiplicative.ofAdd ⟨w m, h.w_mem m⟩)) : ν = ν' := by
  let E : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {z | ∃ hz : z ∈ Q, ν (Multiplicative.ofAdd ⟨z, hz⟩) = ν' (Multiplicative.ofAdd ⟨z, hz⟩)}
      zero_mem' := ⟨Q.zero_mem, (ν.map_one).trans (ν'.map_one).symm⟩
      add_mem' := fun {a b} ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨Q.add_mem ha hb, by
        have e : (Multiplicative.ofAdd (⟨a + b, Q.add_mem ha hb⟩ : Q)) =
            Multiplicative.ofAdd (⟨a, ha⟩ : Q) * Multiplicative.ofAdd (⟨b, hb⟩ : Q) := rfl
        rw [e, map_mul, map_mul, ea, eb]⟩ }
  have hn : ∀ m, -w m ∈ E := fun m => ⟨h.neg_w_mem m, by
    have h1 := h.map_w_mul_map_neg_w_eq_one ν m
    have h2 := h.map_w_mul_map_neg_w_eq_one ν' m
    rw [← hw m] at h2
    rw [mul_comm] at h1
    exact left_inv_eq_right_inv h1 h2⟩
  have hz : ∀ (a : ℤ) m, a • w m ∈ E := fun a m => by
    obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
    · rw [natCast_zsmul]; exact E.nsmul_mem ⟨h.w_mem m, hw m⟩ n
    · rw [neg_smul, ← smul_neg, natCast_zsmul]; exact E.nsmul_mem (hn m) n
  refine MonoidHom.ext fun z => ?_
  obtain ⟨u, v, e⟩ := (h.hQ z.toAdd.1).1 z.toAdd.2
  have : z.toAdd.1 ∈ E := by
    rw [e]
    exact E.add_mem (E.sum_mem fun l _ => by rw [natCast_zsmul]; exact E.nsmul_mem ⟨h.q_mem l, hq l⟩ _)
      (E.sum_mem fun m _ => hz _ m)
  exact this.2

def generatorFamily {M : Type*} [CommMonoid M] {c : ℕ} (ν : Multiplicative Q →* M) (y : Fin c → M) : Fin (s' + k + c) → M :=
  Fin.append (Fin.append (fun l => ν (Multiplicative.ofAdd ⟨q l, h.q_mem l⟩))
    (fun m => ν (Multiplicative.ofAdd ⟨w m, h.w_mem m⟩))) y

end IsBasisDecomposition

variable (p : ℕ) [Fact p.Prime] (Q) in
noncomputable def toricMonomial (c : ℕ) : Multiplicative Q →* ToricPolynomialRing (ZMod p) Q c :=
  (MvPolynomial.C : AddMonoidAlgebra (ZMod p) Q →+* ToricPolynomialRing (ZMod p) Q c).toMonoidHom.comp (AddMonoidAlgebra.of (ZMod p) Q)

variable {p : ℕ} [Fact p.Prime] {c : ℕ}

theorem toricMonomial_ofAdd (z : Q) : toricMonomial Q p c (Multiplicative.ofAdd z) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (ZMod p) Q c z := rfl

theorem natCast_char_eq_zero (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) : ((p : ℕ) : ToricPolynomialRing (ZMod p) Q c) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (ToricPolynomialRing (ZMod p) Q c)), ZMod.natCast_self, map_zero]

noncomputable def polynomialToToric (h : IsBasisDecomposition Q q w) (p : ℕ) [Fact p.Prime] (c : ℕ) :
    ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c) →+* ToricPolynomialRing (ZMod p) Q c :=
  ToricPolynomialNilpotentLift.zmodToricPolynomialLift p (natCast_char_eq_zero Q c) 1 (h.generatorFamily (toricMonomial Q p c) MvPolynomial.X)

theorem polynomialToToric_X (h : IsBasisDecomposition Q q w) (i : Fin (s' + k + c)) :
    polynomialToToric h p c (MvPolynomial.X i) = h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i := ToricPolynomialNilpotentLift.zmodToricPolynomialLift_X _ _ _ _ _

theorem ringHom_ext_X {n : ℕ} {B : Type*} [CommRing B] (f g : ToricPolynomialRing (ZMod p) trivialMonoid n →+* B)
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  refine ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext p f g (fun z => ?_) hX
  have : z = 0 := Subsingleton.elim _ _
  subst this
  have e : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (ZMod p) trivialMonoid n 0 = 1 := (toricMonomial trivialMonoid p n).map_one
  rw [e, map_one, map_one]

theorem ringHom_ext_of_basisDecomposition (h : IsBasisDecomposition Q q w) {B : Type*} [CommRing B] (f g : ToricPolynomialRing (ZMod p) Q c →+* B)
    (e : ∀ i, f (h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i) = g (h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i)) : f = g := by
  have := h.monoidHom_ext (f.toMonoidHom.comp (toricMonomial Q p c)) (g.toMonoidHom.comp (toricMonomial Q p c))
    (fun l => by simpa [IsBasisDecomposition.generatorFamily, Fin.append_left] using e (Fin.castAdd c (Fin.castAdd k l)))
    (fun m => by simpa [IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right] using e (Fin.castAdd c (Fin.natAdd s' m)))
  refine ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext p f g (fun z => DFunLike.congr_fun this (Multiplicative.ofAdd z)) (fun j => ?_)
  simpa [IsBasisDecomposition.generatorFamily, Fin.append_right] using e (Fin.natAdd (s' + k) j)

theorem formallyEtale_polynomialToToric (h : IsBasisDecomposition Q q w) : @Algebra.FormallyEtale _ _ _ _ (polynomialToToric h p c).toAlgebra := by
  letI := (polynomialToToric h p c).toAlgebra
  have halg : ∀ i, h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i =
      algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) (ToricPolynomialRing (ZMod p) Q c) (MvPolynomial.X i) := fun i => (polynomialToToric_X h i).symm
  refine Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ⟨fun f g _ => ?_, fun ψ => ?_⟩
  · refine AlgHom.coe_ringHom_injective (ringHom_ext_of_basisDecomposition h _ _ fun i => ?_)
    show f _ = g _
    rw [halg, f.commutes, g.commutes]
  · let b : Fin (s' + k + c) → B := fun i => algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) B (MvPolynomial.X i)
    have hb : ∀ i, Ideal.Quotient.mk I (b i) = ψ (h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i) := fun i => by
      rw [halg, ψ.commutes]; rfl
    have hpB : ((p : ℕ) : B) = 0 := by
      rw [← map_natCast (algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) B), natCast_char_eq_zero, map_zero]
    have hU : ∀ m, IsUnit (b (Fin.castAdd c (Fin.natAdd s' m))) := fun m => by
      refine (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).1 ?_
      rw [hb]
      refine IsUnit.map ψ ?_
      simp only [IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right]
      exact IsUnit.of_mul_eq_one _ (h.map_w_mul_map_neg_w_eq_one (toricMonomial Q p c) m)
    let f : ToricPolynomialRing (ZMod p) Q c →+* B := ToricPolynomialNilpotentLift.zmodToricPolynomialLift p hpB
      (h.monoidHomOfValues (fun l => b (Fin.castAdd c (Fin.castAdd k l))) (fun m => (hU m).unit)) (fun j => b (Fin.natAdd (s' + k) j))
    have hf : ∀ i, f (h.generatorFamily (toricMonomial Q p c) MvPolynomial.X i) = b i := fun i => by
      induction i using triple_addCases with
      | hl l =>
        simp only [IsBasisDecomposition.generatorFamily, Fin.append_left]
        rw [toricMonomial_ofAdd, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_toricMonomial, h.lift_ofAdd_q]
      | hm m =>
        simp only [IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right]
        rw [toricMonomial_ofAdd, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_toricMonomial, h.lift_ofAdd_w]; rfl
      | hj j =>
        simp only [IsBasisDecomposition.generatorFamily, Fin.append_right]
        rw [ToricPolynomialNilpotentLift.zmodToricPolynomialLift_X]
    have hc : f.comp (polynomialToToric h p c) = algebraMap _ B := ringHom_ext_X _ _ fun i => by
      rw [RingHom.comp_apply, polynomialToToric_X, hf]
    refine ⟨{ f with commutes' := fun a => RingHom.congr_fun hc a }, AlgHom.coe_ringHom_injective (ringHom_ext_of_basisDecomposition h _ _ fun i => ?_)⟩
    show Ideal.Quotient.mk I (f _) = ψ _
    rw [hf, hb]

theorem isPBasisPair_generatorFamily (h : IsBasisDecomposition Q q w) {S : Type u} [CommRing S] (T : ToricFPair p Q c S) : IsPBasisPair p (h.generatorFamily T.χ T.y) := by
  refine ⟨fun a b e => sub_eq_zero.1 (T.ptf _ (by rw [mul_sub]; exact sub_eq_zero.2 e)), T.complete, ?_⟩
  by_cases hu : IsUnit ((p : ℕ) : S)
  · haveI : Subsingleton (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
    intro a
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  haveI : CharP (S ⧸ Ideal.span {((p : ℕ) : S)}) p := CharP.quotient S p (mem_nonunits_iff.mpr hu)
  haveI : CharP (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) p := ToricRelativeFrobenius.charP_toricPolynomialRing trivialMonoid _
  have h1 := T.fe 1 one_pos
  rw [pow_one] at h1
  obtain ⟨φ, hc, hfe⟩ := h1
  letI := (polynomialToToric h p c).toAlgebra
  letI := φ.toAlgebra
  letI := (φ.comp (polynomialToToric h p c)).toAlgebra
  haveI : IsScalarTower (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) (ToricPolynomialRing (ZMod p) Q c) (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) Q c) (S ⧸ Ideal.span {((p : ℕ) : S)}) := hfe
  haveI := formallyEtale_polynomialToToric (p := p) (c := c) h
  haveI : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
    Algebra.FormallyEtale.comp _ (ToricPolynomialRing (ZMod p) Q c) _
  haveI := T.noeth
  have hFB : (frobenius (S ⧸ Ideal.span {((p : ℕ) : S)}) p).Finite := by
    obtain ⟨F, hF, hfin⟩ := T.ffin
    have e : F = frobenius _ p := RingHom.ext fun x => by rw [hF, frobenius_def]
    exact e ▸ hfin
  have hR := ToricRelativeFrobenius.isRelativelyPerfect_of_formallyEtale (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.etaleRadicial_algebraMap_bijective p) (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c))
    (S ⧸ Ideal.span {((p : ℕ) : S)}) (ToricRelativeFrobenius.frobenius_toricPolynomialRing_finiteType trivialMonoid _ isToric_trivialMonoid) hFB
  have h2 := ToricPBasis.isPBasisOfRing_of_isRelativelyPerfect (s' + k + c) hR
  have e : (fun i => Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (h.generatorFamily T.χ T.y i)) = fun i =>
      algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid (s' + k + c)) (S ⧸ Ideal.span {((p : ℕ) : S)}) (MvPolynomial.X i) := by
    funext i
    show _ = φ (polynomialToToric h p c (MvPolynomial.X i))
    rw [polynomialToToric_X]
    induction i using triple_addCases with
    | hl l =>
      simp only [IsBasisDecomposition.generatorFamily, Fin.append_left]; exact (hc.1 _).symm
    | hm m =>
      simp only [IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right]; exact (hc.1 _).symm
    | hj j =>
      simp only [IsBasisDecomposition.generatorFamily, Fin.append_right]; exact (hc.2 _).symm
  exact e ▸ h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToricChart
