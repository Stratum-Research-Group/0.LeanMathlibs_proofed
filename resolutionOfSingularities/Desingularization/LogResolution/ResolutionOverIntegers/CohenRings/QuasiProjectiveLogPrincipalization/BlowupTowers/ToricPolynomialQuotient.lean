import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CoordinateSplitting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u

variable {p : ℕ} {S : Type u} [CommRing S] {n r c : ℕ}

theorem natCast_eq_zero_quotient_span_natCast (N : ℕ) : ((N : ℕ) : S ⧸ Ideal.span {((N : ℕ) : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

def monomialHom (x : Fin n → S) (ex : Fin r → Fin n) : Multiplicative (nonnegOrthant r) →* S where
  toFun q := ∏ j, x (ex j) ^ (q.toAdd.1 j).toNat
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, ← Int.toNat_add (a.toAdd.2 j) (b.toAdd.2 j)]
    rfl

theorem monomialHom_basisVector (x : Fin n → S) (ex : Fin r → Fin n) (j : Fin r) : monomialHom x ex (Multiplicative.ofAdd (basisVector j)) = x (ex j) := by
  show ∏ i, x (ex i) ^ ((Pi.single j 1 : Fin r → ℤ) i).toNat = _
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

noncomputable def toricPolynomialToQuotient (x : Fin n → S) (ex : Fin r → Fin n) (ey : Fin c → Fin n) (N : ℕ) :
    ToricPolynomialRing (ZMod N) (nonnegOrthant r) c →+* S ⧸ Ideal.span {((N : ℕ) : S)} :=
  ToricPolynomialNilpotentLift.zmodToricPolynomialLift N (natCast_eq_zero_quotient_span_natCast N) ((Ideal.Quotient.mk _).toMonoidHom.comp (monomialHom x ex)) (fun i => Ideal.Quotient.mk _ (x (ey i)))

theorem isToricPolynomialCompatible_toricPolynomialToQuotient (x : Fin n → S) (ex : Fin r → Fin n) (ey : Fin c → Fin n) (N : ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsToricPolynomialCompatible (nonnegOrthant r) c N (monomialHom x ex) (fun i => x (ey i)) (toricPolynomialToQuotient x ex ey N) :=
  ⟨fun q => by rw [toricPolynomialToQuotient, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_toricMonomial]; rfl, fun i => by rw [toricPolynomialToQuotient, ToricPolynomialNilpotentLift.zmodToricPolynomialLift_X]⟩

theorem formallyEtale_toricPolynomialToQuotient (hp : p.Prime) (x : Fin n → S) (ex : Fin r → Fin n) (ey : Fin c → Fin n) (hb : Function.Bijective (Sum.elim ex ey))
    (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p x) (N m : ℕ) (hN : N = p ^ m) :
    @Algebra.FormallyEtale _ _ _ _ (toricPolynomialToQuotient x ex ey N).toAlgebra := by
  letI := (toricPolynomialToQuotient x ex ey N).toAlgebra
  have halg : ∀ a, algebraMap (ToricPolynomialRing (ZMod N) (nonnegOrthant r) c) (S ⧸ Ideal.span {((N : ℕ) : S)}) a = toricPolynomialToQuotient x ex ey N a := fun _ => rfl
  let σ := Equiv.ofBijective _ hb
  let gen : Fin r ⊕ Fin c → ToricPolynomialRing (ZMod N) (nonnegOrthant r) c := Sum.elim (fun j => toricMonomial (ZMod N) (nonnegOrthant r) c (basisVector j)) MvPolynomial.X
  have hgen : ∀ z, toricPolynomialToQuotient x ex ey N (gen z) = Ideal.Quotient.mk _ (x (σ z)) := by
    rintro (j | i)
    · exact ((isToricPolynomialCompatible_toricPolynomialToQuotient x ex ey N).1 (basisVector j)).trans (congrArg _ (monomialHom_basisVector x ex j))
    · exact (isToricPolynomialCompatible_toricPolynomialToQuotient x ex ey N).2 i
  have hgen' : ∀ i, Ideal.Quotient.mk _ (x i) = toricPolynomialToQuotient x ex ey N (gen (σ.symm i)) := fun i => by rw [hgen, σ.apply_symm_apply]
  have hNR : ((N : ℕ) : ToricPolynomialRing (ZMod N) (nonnegOrthant r) c) = 0 := by
    rw [← map_natCast (algebraMap (ZMod N) (ToricPolynomialRing (ZMod N) (nonnegOrthant r) c)), ZMod.natCast_self, map_zero]
  refine Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ?_
  have hNB : ((N : ℕ) : B) = 0 := by rw [← map_natCast (algebraMap (ToricPolynomialRing (ZMod N) (nonnegOrthant r) c) B), hNR, map_zero]
  have hpB : (p : B) ^ m = 0 := by rw [← Nat.cast_pow, ← hN, hNB]
  constructor
  · intro f g hfg
    have hK : IsNilpotent (I ⊔ Ideal.span {(p : B)}) := ⟨2 + m, by
      refine le_bot_iff.mp (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_)
      rw [Ideal.span_singleton_pow, hpB, hI]
      simp⟩
    have h := NilpotentLifting.ringHom_eq_of_isNilpotent (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis hF.2.2) _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hK
      (f.toRingHom.comp (Ideal.Quotient.mk _)) (g.toRingHom.comp (Ideal.Quotient.mk _))
      (fun i => by
        show f (Ideal.Quotient.mk _ (x i)) = g (Ideal.Quotient.mk _ (x i))
        rw [hgen', ← halg, f.commutes, g.commutes])
      (fun s => Ideal.mem_sup_left (Ideal.Quotient.eq.1 (AlgHom.congr_fun hfg (Ideal.Quotient.mk _ s))))
    refine AlgHom.ext fun a => ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun h s
  · intro ψ
    obtain ⟨f, hf, hfx⟩ := PBasisExpansionLifting.nilpotentLiftingOfPAdicPBasisPair.{u, u} p hp S n x hF B (B ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      ⟨2, by rw [Ideal.mk_ker, hI]; rfl⟩ ⟨m, hpB⟩ (ψ.toRingHom.comp (Ideal.Quotient.mk _))
      (fun i => algebraMap (ToricPolynomialRing (ZMod N) (nonnegOrthant r) c) B (gen (σ.symm i))) (fun i => by
        show _ = ψ (Ideal.Quotient.mk _ (x i))
        rw [hgen', ← halg, ψ.commutes]; rfl)
    let fb : (S ⧸ Ideal.span {((N : ℕ) : S)}) →+* B := Ideal.Quotient.lift _ f (fun a ha => by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, hNB, mul_zero])
    have hfb : ∀ s, fb (Ideal.Quotient.mk _ s) = f s := fun s => rfl
    have hg : ∀ z, fb (toricPolynomialToQuotient x ex ey N (gen z)) = algebraMap _ B (gen z) := fun z => by
      rw [hgen, hfb, hfx, σ.symm_apply_apply]
    have hcomm : fb.comp (toricPolynomialToQuotient x ex ey N) = algebraMap (ToricPolynomialRing (ZMod N) (nonnegOrthant r) c) B := by
      refine ToricPolynomialNilpotentLift.zmod_toricPolynomialRing_ringHom_ext N _ _ (fun q => ?_) (fun i => hg (Sum.inr i))
      rw [toricMonomial_eq_prod_basisVector_pow, map_prod, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, map_pow]
      exact congrArg (· ^ _) (hg (Sum.inl j))
    refine ⟨{ fb with commutes' := fun a => RingHom.congr_fun hcomm a }, AlgHom.ext fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun hf s

theorem exists_frobenius_finite_of_isPBasisPair [Fact p.Prime] (x : Fin n → S) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p x) :
    ∃ F : S ⧸ Ideal.span {((p : ℕ) : S)} →+* S ⧸ Ideal.span {((p : ℕ) : S)}, (∀ z, F z = z ^ p) ∧ F.Finite := by
  classical
  rcases subsingleton_or_nontrivial (S ⧸ Ideal.span {((p : ℕ) : S)}) with hs | hnt
  · exact ⟨RingHom.id _, fun _ => Subsingleton.elim _ _, RingHom.Finite.id _⟩
  have : CharP (S ⧸ Ideal.span {((p : ℕ) : S)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_quotient_span_natCast p)
  refine ⟨frobenius _ p, fun z => frobenius_def p z, ?_⟩
  let A := S ⧸ Ideal.span {((p : ℕ) : S)}
  let M : Module A A := (frobenius A p).toAlgebra.toModule
  refine (@Module.finite_def A A _ _ M).2 ⟨Finset.univ.image (NilpotentLifting.monomial (p := p) fun i => Ideal.Quotient.mk _ (x i)), ?_⟩
  refine (@eq_top_iff (@Submodule A A _ _ M) _ _ _).2 fun a _ => ?_
  obtain ⟨cf, hc, -⟩ := hF.2.2 a
  rw [hc]
  refine @Submodule.sum_mem A A _ _ _ M _ _ _ fun α _ => ?_
  exact @Submodule.smul_mem A A _ _ M _ _ (cf α) (@Submodule.subset_span A A _ _ M _ _ (by simp))

theorem existsToricDataOfCoordinateSplitting_of_flatOfFormallySmooth (p : ℕ) [Fact p.Prime] (hFS : FlatOfFormallySmoothNoetherian.{0, u}) : ExistsToricDataOfCoordinateSplitting.{u} p := by
  intro S _ _ n r c x ex ey hb hF
  have hp : p.Prime := Fact.out
  refine ⟨⟨isToric_nonnegOrthant r, monomialHom x ex, fun i => x (ey i), inferInstance, fun s hs => hF.1 (by simpa using hs), hF.2.1, exists_frobenius_finite_of_isPBasisPair x hF,
    ⟨toricPolynomialToQuotient x ex ey p, isToricPolynomialCompatible_toricPolynomialToQuotient x ex ey p, ?_⟩,
    fun m _ => ⟨toricPolynomialToQuotient x ex ey (p ^ m), isToricPolynomialCompatible_toricPolynomialToQuotient x ex ey _, ?_⟩⟩, fun _ => rfl, fun _ => rfl⟩
  · letI := (toricPolynomialToQuotient x ex ey p).toAlgebra
    have := formallyEtale_toricPolynomialToQuotient hp x ex ey hb hF p 1 (pow_one p).symm
    have : AddMonoid.FG (nonnegOrthant r) := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (isToric_nonnegOrthant r).1
    have : Algebra.FiniteType (ZMod p) (ToricPolynomialRing (ZMod p) (nonnegOrthant r) c) :=
      Algebra.FiniteType.trans (S := AddMonoidAlgebra (ZMod p) (nonnegOrthant r)) inferInstance inferInstance
    have : IsNoetherianRing (ToricPolynomialRing (ZMod p) (nonnegOrthant r) c) := Algebra.FiniteType.isNoetherianRing (ZMod p) _
    exact RingHom.flat_algebraMap_iff.mpr (hFS (ToricPolynomialRing (ZMod p) (nonnegOrthant r) c) (S ⧸ Ideal.span {((p : ℕ) : S)}) inferInstance)
  · letI := (toricPolynomialToQuotient x ex ey (p ^ m)).toAlgebra
    exact RingHom.formallyEtale_algebraMap.mpr (formallyEtale_toricPolynomialToQuotient hp x ex ey hb hF _ m rfl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting
