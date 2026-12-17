import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.MvPowerSeriesSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem isFrobeniusFinite_of_ringEquiv {p : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [CharP K p] [CharP L p]
    (e : K ≃+* L) (h : IsFrobeniusFinite p K) : IsFrobeniusFinite p L := by
  have hf : frobenius L p = ((e : K →+* L).comp (frobenius K p)).comp (e.symm : L →+* K) := by
    ext x; simp [frobenius_def]
  unfold IsFrobeniusFinite
  rw [hf]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp h |>.comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

theorem cohenStructureTheorem_of_existsCoefficientRingHomLift (h1 : ExistsCohenRing.{u}) (h2 : ExistsCoefficientRingHomLift.{u}) : CohenStructureTheorem.{u} := by
  intro p _ A _ _ _ hA _ hF
  obtain ⟨O, _, _, _, hO⟩ := h1 p (ResidueField A) hF
  obtain ⟨e⟩ := hO.res
  have := charP_residueField_of_isCohenRing hO
  have hFO : IsFrobeniusFinite p (ResidueField O) := isFrobeniusFinite_of_ringEquiv e.symm hF
  obtain ⟨φ, hφ⟩ := h2 p O hO.maxl hO.complete hFO A hA (e : ResidueField O →+* ResidueField A)
  have hs : Function.Surjective ((residue A).comp φ) := by
    rw [hφ]; exact e.surjective.comp (residue_surjective (R := O))
  have : IsAdicComplete (maximalIdeal A) A := hA
  obtain ⟨m, Φ, hΦ⟩ := exists_surjective_mvPowerSeries φ hs
  exact ⟨m, O, inferInstance, inferInstance, inferInstance, hO, Φ, hΦ⟩

theorem isPBasis_expansion_of_isPBasis {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {e : ℕ}
    {s : Fin e → κ} (hs : IsPBasis p s) : NilpotentLifting.IsPBasis p s := by
  classical
  set K := (frobenius κ p).fieldRange
  let b := Module.Basis.mk hs.1 (by rw [hs.2])
  intro a
  have hrep := b.sum_repr a
  have hmem : ∀ α, ((b.repr a α : K) : κ) ∈ (frobenius κ p).fieldRange := fun α => (b.repr a α).2
  choose c hc using fun α => hmem α
  have h1 : a = ∑ α, c α ^ p * NilpotentLifting.monomial s α := by
    rw [← hrep]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Module.Basis.mk_apply, Subfield.smul_def, ← hc α, frobenius_def]; rfl
  refine ⟨c, h1, ?_⟩
  · intro c' hc'
    have hsum : ∑ α, (⟨c' α ^ p - c α ^ p, sub_mem ⟨c' α, rfl⟩ ⟨c α, rfl⟩⟩ : K) •
        (fun α : Fin e → Fin p => ∏ i, s i ^ (α i : ℕ)) α = 0 := by
      simp only [Subfield.smul_def]
      simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      exact hc'.symm.trans h1
    have h0 := (Fintype.linearIndependent_iff.1 hs.1) _ hsum
    funext α
    have := congrArg Subtype.val (h0 α)
    simp only [ZeroMemClass.coe_zero, sub_eq_zero] at this
    exact frobenius_inj κ p (by simpa [frobenius_def] using this)

theorem isPBasis_map_ringEquiv {p d : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R') {t : Fin d → R}
    (h : NilpotentLifting.IsPBasis p t) : NilpotentLifting.IsPBasis p (fun i => e (t i)) := by
  have hm : ∀ (c : R) (α : Fin d → Fin p), e (c ^ p * NilpotentLifting.monomial t α) = e c ^ p * NilpotentLifting.monomial (fun i => e (t i)) α :=
    fun c α => by simp [NilpotentLifting.monomial, map_prod]
  intro a
  obtain ⟨c, hc, hu⟩ := h (e.symm a)
  refine ⟨fun α => e (c α), ?_, ?_⟩
  · simp only
    rw [← e.apply_symm_apply a, hc, map_sum]
    exact Finset.sum_congr rfl fun α _ => hm _ _
  · intro c' hc'
    have : (fun α => e.symm (c' α)) = c := by
      refine hu _ ?_
      apply e.injective
      rw [e.apply_symm_apply, hc', map_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [hm]; simp
    funext α
    rw [← this]; simp

theorem isAdicClosed_self {D : Type*} [CommRing D] (dd : Ideal D) : NilpotentLifting.IsAdicClosed dd dd :=
  le_antisymm (iInf_le_of_le 1 (by simp)) (le_iInf fun _ => le_sup_left)

theorem existsCoefficientRingHomLift_of_existsFinitePBasis (hE : ∀ p : ℕ, p.Prime → NilpotentLifting.NilpotentLiftingOfPAdicPBasisPair.{u, u} p) (hB : ExistsFinitePBasis.{u}) : ExistsCoefficientRingHomLift.{u} := by
  intro p _ O _ _ _ _ hmax hcomp hF A _ _ _ hA ψ
  obtain ⟨d, s, hs⟩ := hB p (ResidueField O) hF
  choose t ht using fun i => residue_surjective (R := O) (s i)
  have hchar : CharZero O := charZero_of_isCohenRing (κ := ResidueField O) ⟨hmax, hcomp, ⟨RingEquiv.refl _⟩⟩
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpair : NilpotentLifting.IsPAdicPBasisPair p t := by
    refine ⟨fun x y hxy => mul_left_cancel₀ hp0 hxy, hmax ▸ hcomp, ?_⟩
    have h := isPBasis_map_ringEquiv (Ideal.quotEquivOfEq hmax) (isPBasis_expansion_of_isPBasis hs)
    convert h using 2 with i
    rw [← ht i]
    exact (Ideal.quotEquivOfEq_mk hmax (t i)).symm
  have hpA : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast]
    have h0 : ((p : ResidueField O)) = 0 := CharP.cast_eq_zero _ p
    rw [← map_natCast ψ, h0, map_zero]
  have : IsAdicComplete (maximalIdeal A) A := hA
  have hbij := NilpotentLifting.bijective_toReductionWithLiftedGenerators hpair (hE p (Fact.out) O d t hpair) (maximalIdeal A) (N := 1) (by simpa using hpA)
    (maximalIdeal A) le_rfl (isAdicClosed_self _)
  let q : NilpotentLifting.ReductionWithLiftedGenerators t (maximalIdeal A) :=
    ⟨(ψ.comp (residue O), fun i => (Ideal.Quotient.mk_surjective (ψ (residue O (t i)))).choose),
      fun i => (Ideal.Quotient.mk_surjective (ψ (residue O (t i)))).choose_spec⟩
  obtain ⟨f, hf⟩ := hbij.2 q
  exact ⟨f, congrArg (fun q => q.1.1) hf⟩

theorem existsCoefficientRingHomLift_of_nilpotentLifting (hE : ∀ p : ℕ, p.Prime → NilpotentLifting.NilpotentLiftingOfPAdicPBasisPair.{u, u} p) : ExistsCoefficientRingHomLift.{u} :=
  existsCoefficientRingHomLift_of_existsFinitePBasis hE existsFinitePBasis

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem cohenStructureTheorem_of_existsCohenRing_of_lift (h1 : ExistsCohenRing.{u}) (h2 : ExistsCoefficientRingHomLift.{u}) : CohenStructureTheorem.{u} :=
  CohenStructureTheorem.cohenStructureTheorem_of_existsCoefficientRingHomLift h1 h2

theorem existsCoefficientRingHomLift_of_nilpotentLifting (hE : ∀ p : ℕ, p.Prime → NilpotentLifting.NilpotentLiftingOfPAdicPBasisPair.{u, u} p) : ExistsCoefficientRingHomLift.{u} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem.existsCoefficientRingHomLift_of_nilpotentLifting hE

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
