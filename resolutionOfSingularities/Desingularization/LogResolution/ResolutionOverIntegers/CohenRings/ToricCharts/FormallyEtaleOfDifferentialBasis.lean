import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Nilpotent.Basic
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace KaehlerBasisToricChart
open KaehlerDifferential Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

open KaehlerDifferential

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

theorem injective_of_linearIndependent_comp_basis {ι A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (b : Module.Basis ι A M) (f : M →ₗ[A] N) (h : LinearIndependent A (f ∘ b)) : Function.Injective f := by
  have e : f = Finsupp.linearCombination A (f ∘ b) ∘ₗ b.repr.toLinearMap := by
    apply b.ext; intro i; simp
  rw [e, LinearMap.coe_comp]; exact Function.Injective.comp h b.repr.injective

theorem formallyEtale_of_basis_kaehlerDifferential [Algebra.FormallySmooth R B] {c : ℕ} (ys : Fin c → B)
    (hli : LinearIndependent B (fun j => D R B (ys j)))
    (hsp : Submodule.span B (Set.range (fun j => D R B (ys j))) = ⊤) :
    letI := (MvPolynomial.aeval (R := R) ys).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin c) R) B := by
  letI := (MvPolynomial.aeval (R := R) ys).toRingHom.toAlgebra
  haveI : IsScalarTower R (MvPolynomial (Fin c) R) B := IsScalarTower.of_algebraMap_eq (fun r => by
    show algebraMap R B r = MvPolynomial.aeval ys (MvPolynomial.C r)
    simp)
  set P := MvPolynomial (Fin c) R
  have hX : ∀ j, mapBaseChange R P B (1 ⊗ₜ D R P (MvPolynomial.X j)) = D R B (ys j) := by
    intro j; rw [mapBaseChange_tmul, one_smul, map_D]
    show D R B (MvPolynomial.aeval ys (MvPolynomial.X j)) = _
    rw [MvPolynomial.aeval_X]
  let b := (mvPolynomialBasis R (Fin c)).baseChange B
  have hb : ∀ j, mapBaseChange R P B (b j) = D R B (ys j) := by
    intro j; simp only [b, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]; exact hX j
  have hinj : Function.Injective (mapBaseChange R P B) := by
    apply injective_of_linearIndependent_comp_basis b
    have : (⇑(mapBaseChange R P B) ∘ ⇑b) = fun j => D R B (ys j) := funext hb
    rw [this]; exact hli
  have hsurj : Function.Surjective (mapBaseChange R P B) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact ⟨_, hb j⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := map_surjective R P B x
    obtain ⟨y, rfl⟩ := map_surjective R P B y
    have hx := (exact_mapBaseChange_map R P B x).mpr (hsurj x)
    have hy := (exact_mapBaseChange_map R P B y).mpr (hsurj y)
    rw [hx, hy]
  · refine ⟨fun x y => ?_⟩
    have hδ : Function.Injective (Algebra.H1Cotangent.δ R P B) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R P B z).mp hz
      rw [Subsingleton.elim w 0, map_zero]
    apply hδ
    have h0 : ∀ z, Algebra.H1Cotangent.δ R P B z = 0 := fun z =>
      hinj (by rw [map_zero]; exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R P B _).mpr ⟨z, rfl⟩)
    rw [h0, h0]

section
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

def IsKaehlerDifferentialBasisModP (p : ℕ) (χ : Multiplicative Q →* S) (ys : Fin c → S) : Prop :=
  ∃ θ : AddMonoidAlgebra (ZMod p) Q →+* S ⧸ Ideal.span {((p : ℕ) : S)},
    (∀ q : Q, θ (AddMonoidAlgebra.single q 1) = Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q))) ∧
    letI := θ.toAlgebra
    LinearIndependent (S ⧸ Ideal.span {((p : ℕ) : S)})
      (fun j => D (AddMonoidAlgebra (ZMod p) Q) (S ⧸ Ideal.span {((p : ℕ) : S)}) (Ideal.Quotient.mk _ (ys j))) ∧
    Submodule.span (S ⧸ Ideal.span {((p : ℕ) : S)}) (Set.range fun j =>
      D (AddMonoidAlgebra (ZMod p) Q) (S ⧸ Ideal.span {((p : ℕ) : S)}) (Ideal.Quotient.mk _ (ys j))) = ⊤

theorem span_natCast_pow_le_span_natCast (p n : ℕ) (hn : 0 < n) :
    Ideal.span {((p ^ n : ℕ) : S)} ≤ Ideal.span {((p : ℕ) : S)} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨((p ^ (n - 1) : ℕ) : S), by rw [← Nat.cast_mul, ← pow_succ']; congr 2; omega⟩

theorem isUnit_of_isUnit_factor_modNatCast (p n : ℕ) (hn : 0 < n) (a : S ⧸ Ideal.span {((p ^ n : ℕ) : S)})
    (h : IsUnit (Ideal.Quotient.factor (span_natCast_pow_le_span_natCast (S := S) p n hn) a)) : IsUnit a := by
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.factor_mk, ← map_mul, ← (Ideal.Quotient.mk _).map_one, Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hb
  obtain ⟨u, hu⟩ := hb
  have e : Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : S)}) a0 * Ideal.Quotient.mk _ b0 =
      1 + Ideal.Quotient.mk _ (u * (p : S)) := by
    rw [← map_mul, ← (Ideal.Quotient.mk _).map_one, ← map_add, hu]; ring_nf
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : S)}) (u * (p : S))) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (by rw [← Nat.cast_pow]; exact Ideal.mem_span_singleton_self _)
  exact isUnit_of_mul_isUnit_left (e ▸ hnil.isUnit_one_add)

end

section
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem exists_formallyEtale_isToricPolynomialCompatible_modPow [Fact p.Prime] (n : ℕ) (hn : 0 < n) (χ : Multiplicative Q →* S) (y ys : Fin c → S)
    (φ : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)}) (hc : IsToricPolynomialCompatible Q c (p ^ n) χ y φ)
    (hφ : φ.FormallyEtale) (hH : IsKaehlerDifferentialBasisModP p χ ys) :
    ∃ φ' : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)},
      IsToricPolynomialCompatible Q c (p ^ n) χ ys φ' ∧ φ'.FormallyEtale := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let B := S ⧸ Ideal.span {((p ^ n : ℕ) : S)}
  let R := AddMonoidAlgebra (ZMod (p ^ n)) Q
  let P := ToricPolynomialRing (ZMod (p ^ n)) Q c
  letI iRB : Algebra R B := (φ.comp MvPolynomial.C).toAlgebra
  letI iPB : Algebra P B := φ.toAlgebra
  haveI : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale P B := hφ
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R P B
  let b0 := ((mvPolynomialBasis R (Fin c)).baseChange B).map (tensorKaehlerEquivOfFormallyEtale R P B)
  have hb0 : ∀ k, b0 k = D R B (Ideal.Quotient.mk _ (y k)) := by
    intro k
    simp only [b0, Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
      tensorKaehlerEquivOfFormallyEtale_apply]
    rw [← hc.2 k]
    erw [mapBaseChange_tmul, one_smul, map_D]; rfl
  let v : Fin c → Ω[B⁄R] := fun j => D R B (Ideal.Quotient.mk _ (ys j))
  have key : IsUnit (b0.det v) := by
    obtain ⟨θ, hθ, hli', hsp'⟩ := hH
    letI iθ : Algebra (AddMonoidAlgebra (ZMod p) Q) (S ⧸ Ideal.span {((p : ℕ) : S)}) := θ.toAlgebra
    let Rp := AddMonoidAlgebra (ZMod p) Q
    let Bp := S ⧸ Ideal.span {((p : ℕ) : S)}
    let π : B →+* Bp := Ideal.Quotient.factor (span_natCast_pow_le_span_natCast (S := S) p n hn)
    letI mB : Module B Ω[Bp⁄Rp] := Module.compHom Ω[Bp⁄Rp] π
    letI mR : Module R Ω[Bp⁄Rp] := Module.compHom Ω[Bp⁄Rp] (π.comp (φ.comp MvPolynomial.C))
    haveI : IsScalarTower R B Ω[Bp⁄Rp] := ⟨fun r b m => by
      show π (φ (MvPolynomial.C r) * b) • m = π (φ (MvPolynomial.C r)) • (π b • m)
      rw [map_mul, mul_smul]⟩
    have hR : ∀ r : R, D Rp Bp (π (φ (MvPolynomial.C r))) = 0 := by
      intro r
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [MvPolynomial.C.map_add, φ.map_add, π.map_add, (D Rp Bp).map_add, hf, hg, add_zero]
      | single q a =>
        have e1 : (AddMonoidAlgebra.single q a : R) = AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single q 1 := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        have h0 : φ (MvPolynomial.C (AddMonoidAlgebra.single 0 a)) = ((a.val : ℕ) : B) := by
          have := map_natCast (φ.comp (MvPolynomial.C.comp AddMonoidAlgebra.singleZeroRingHom)) a.val
          rw [ZMod.natCast_zmod_val] at this
          exact this
        have h1 : π (φ (MvPolynomial.C (AddMonoidAlgebra.single q a : R))) =
            algebraMap Rp Bp (((a.val : ℕ) : Rp) * AddMonoidAlgebra.single q 1) := by
          rw [e1, map_mul, map_mul, h0, map_mul, map_natCast, map_mul, map_natCast]
          congr 1
          show π (φ (toricMonomial (ZMod (p ^ n)) Q c q)) = θ (AddMonoidAlgebra.single q 1)
          rw [hc.1 q, Ideal.Quotient.factor_mk, hθ q]
        rw [h1, Derivation.map_algebraMap]
    let dl : B →ₗ[R] Ω[Bp⁄Rp] :=
      { toFun := fun x => D Rp Bp (π x)
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun r x => by
          show D Rp Bp (π (φ (MvPolynomial.C r) * x)) = π (φ (MvPolynomial.C r)) • D Rp Bp (π x)
          rw [map_mul, Derivation.leibniz, hR, smul_zero, add_zero] }
    let d : Derivation R B Ω[Bp⁄Rp] := Derivation.mk' dl (fun a b => by
      show D Rp Bp (π (a * b)) = π a • D Rp Bp (π b) + π b • D Rp Bp (π a)
      rw [map_mul, Derivation.leibniz])
    have hclaim : ∀ x : B, D Rp Bp (π x) =
        ∑ k, π (b0.repr (D R B x) k) • D Rp Bp (Ideal.Quotient.mk _ (y k)) := by
      intro x
      have e1 : D Rp Bp (π x) = d.liftKaehlerDifferential (D R B x) :=
        (Derivation.liftKaehlerDifferential_comp_D d x).symm
      rw [e1]
      conv_lhs => rw [← b0.sum_repr (D R B x)]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [LinearMap.map_smul, hb0, Derivation.liftKaehlerDifferential_comp_D]
      show π _ • D Rp Bp (π (Ideal.Quotient.mk _ (y k))) = _
      rw [Ideal.Quotient.factor_mk]
    let H := Module.Basis.mk hli' hsp'.ge
    let g : Fin c → Ω[Bp⁄Rp] := fun k => D Rp Bp (Ideal.Quotient.mk _ (y k))
    let M := b0.toMatrix v
    have hGA : H.toMatrix g * M.map π = 1 := by
      ext i j
      have hj : H j = ∑ k, π (M k j) • g k := by
        rw [Module.Basis.mk_apply]
        have := hclaim (Ideal.Quotient.mk _ (ys j))
        rw [Ideal.Quotient.factor_mk] at this
        rw [this]; rfl
      have h2 := congrArg (fun w => H.repr w i) hj
      simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul] at h2
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Module.Basis.toMatrix_apply, Matrix.map_apply]
      rw [Finsupp.single_apply] at h2
      rw [show (if i = j then (1 : Bp) else 0) = if j = i then 1 else 0 by simp [eq_comm], h2]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have hdet : IsUnit (M.map π).det := by
      have := congrArg Matrix.det hGA
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact IsUnit.of_mul_eq_one_right _ this
    rw [Module.Basis.det_apply]
    apply isUnit_of_isUnit_factor_modNatCast p n hn
    rw [RingHom.map_det]; exact hdet
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det b0).mpr key
  have hfe := formallyEtale_of_basis_kaehlerDifferential (R := R) (B := B) (fun j => Ideal.Quotient.mk _ (ys j)) hli hsp
  refine ⟨(MvPolynomial.aeval (R := R) (fun j => (Ideal.Quotient.mk _ (ys j) : B))).toRingHom, ⟨fun q => ?_, fun i => ?_⟩, hfe⟩
  · show MvPolynomial.aeval _ (MvPolynomial.C (AddMonoidAlgebra.single q 1)) = _
    rw [MvPolynomial.aeval_C]; exact hc.1 q
  · show MvPolynomial.aeval _ (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]

end

section
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem isNoetherianRing_toricPolynomialRing (k : Type) [CommRing k] [IsNoetherianRing k] (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG)
    (c : ℕ) : IsNoetherianRing (ToricPolynomialRing k Q c) := by
  haveI : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  haveI : IsNoetherianRing (AddMonoidAlgebra k Q) := Algebra.FiniteType.isNoetherianRing k _
  infer_instance

theorem exists_toricFPair_parameters_eq_of_basis [Fact p.Prime] (hFSF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFormallySmoothNoetherian.{0, w}) (T : ToricFPair p Q c S) (ys : Fin c → S)
    (hH : IsKaehlerDifferentialBasisModP p T.χ ys) : ∃ T' : ToricFPair p Q c S, T'.χ = T.χ ∧ T'.y = ys := by
  have hfe : ∀ n : ℕ, 0 < n → ∃ φ : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)},
      IsToricPolynomialCompatible Q c (p ^ n) T.χ ys φ ∧ φ.FormallyEtale := by
    intro n hn
    obtain ⟨φ, hc, hφ⟩ := T.fe n hn
    exact exists_formallyEtale_isToricPolynomialCompatible_modPow n hn T.χ T.y ys φ hc hφ hH
  have h1 := hfe 1 one_pos
  rw [pow_one] at h1
  obtain ⟨φ, hc, hφ⟩ := h1
  have hflat : φ.Flat := by
    letI := φ.toAlgebra
    haveI : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) Q c) (S ⧸ Ideal.span {((p : ℕ) : S)}) := hφ
    haveI : IsNoetherianRing S := T.noeth
    haveI : IsNoetherianRing (ToricPolynomialRing (ZMod p) Q c) := isNoetherianRing_toricPolynomialRing (ZMod p) Q T.toric.1 c
    exact hFSF (ToricPolynomialRing (ZMod p) Q c) (S ⧸ Ideal.span {((p : ℕ) : S)}) inferInstance
  let T' : ToricFPair p Q c S :=
    { toric := T.toric, χ := T.χ, y := ys, noeth := T.noeth, ptf := T.ptf, complete := T.complete,
      ffin := T.ffin, flat1 := ⟨φ, hc, hflat⟩, fe := hfe }
  exact ⟨T', rfl, rfl⟩

end
end KaehlerBasisToricChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
