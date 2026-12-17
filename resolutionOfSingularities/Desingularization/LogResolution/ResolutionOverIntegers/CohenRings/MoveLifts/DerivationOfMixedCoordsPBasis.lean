import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PowerSeriesSubstitutionLinearTerms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def linearCoeffDerivation {R : Type*} [CommRing R] [Algebra R K] {σ : Type} (τ : K →ₐ[R] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (j : σ) : Derivation R K K :=
  Derivation.mk'
    { toFun := fun f => coeff (Finsupp.single j 1) (τ f)
      map_add' := fun f g => by simp
      map_smul' := fun r f => by
        rw [map_smul, RingHom.id_apply, ← algebraMap_smul K r (τ f), LinearMap.map_smul,
          algebraMap_smul] }
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_single_one_mul, h0, smul_eq_mul]
      ring)

theorem linearCoeffDerivation_apply {R : Type*} [CommRing R] [Algebra R K] {σ : Type} (τ : K →ₐ[R] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (j : σ) (f : K) : linearCoeffDerivation τ h0 j f = coeff (Finsupp.single j 1) (τ f) := rfl

theorem ringExpChar_cast_eq_zero [Desingularization.LogResolution.FFiniteCharPos k] : ((ringExpChar k : ℕ) : K) = 0 := by
  have h := Desingularization.LogResolution.FFiniteCharPos.pos (k := k)
  have h2 : 1 < ringChar k := by simpa [ringExpChar, lt_max_iff] using h
  have e : ringExpChar k = ringChar k := by simp [ringExpChar, max_eq_left h2.le]
  rw [e, ← map_natCast (algebraMap k K), ringChar.Nat.cast_ringChar, map_zero]

theorem derivation_mem_of_mixedCoordsIsPBasisOfChart [Desingularization.LogResolution.FFiniteCharPos k] {r : ℕ} (A : Subalgebra k K) (C : MixedCoordinates K r) (hE : MixedCoordsIsPBasisOfChart A C)
    {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K) (hD : ∀ j, D (C.allCoords j) ∈ A) :
    ∀ a ∈ A, D a ∈ A := by
  classical
  obtain ⟨h, hpb⟩ := hE
  have h0 := ringExpChar_cast_eq_zero (k := k) (K := K)
  have hg : ∀ i, D (C.finCoords i) ∈ A := fun i => hD _
  let S : Subring K :=
    { carrier := {b | b ∈ A ∧ D b ∈ A}
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact A.add_mem (A.mul_mem ha.1 hb.2) (A.mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨A.one_mem, by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => ⟨A.add_mem ha.1 hb.1, by rw [map_add]; exact A.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨A.zero_mem, by rw [map_zero]; exact A.zero_mem⟩
      neg_mem' := fun {a} ha => ⟨A.neg_mem ha.1, by rw [map_neg]; exact A.neg_mem ha.2⟩ }
  have hS : ∀ α : Fin (r + (C.m + C.e)) → Fin (ringExpChar k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial C.finCoords α ∈ S := fun α =>
    Subring.prod_mem _ (fun i _ => Subring.pow_mem _ (show C.finCoords i ∈ S from ⟨h i, hg i⟩) _)
  intro a ha
  obtain ⟨c, hc, -⟩ := hpb ⟨a, ha⟩
  have ha' : a = ∑ α, (c α : K) ^ ringExpChar k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial C.finCoords α := by
    have := congrArg Subtype.val hc
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial] at this ⊢
    push_cast at this
    exact this
  rw [ha', map_sum]
  refine sum_mem fun α _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, h0, zero_mul, mul_zero, add_zero]
  exact A.mul_mem (A.pow_mem (c α).2 _) (hS α).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
