import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCountBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
open MvPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K]

theorem coe_aeval_subalgebra (z : Subalgebra k K) {ι : Type} (v : ι → z) (q : MvPolynomial ι k) :
    aeval (fun i => (v i : K)) q = ((aeval v q : z) : K) := by
  have h := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k) v z.val)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h
  exact h.symm

theorem essFiniteType_residueField_of_isPoint (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {z : Subalgebra k K} (hz : IsPoint z) [IsLocalRing z] :
    Algebra.EssFiniteType k (IsLocalRing.ResidueField z) := by
  obtain ⟨-, -, -, -, -, -, hess⟩ := hB.pt hz
  have : Algebra.FiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.EssFiniteType.of_finiteType _ _
  exact Algebra.EssFiniteType.comp k z _

theorem exists_liftsResidueTranscendenceBasis (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (z : Subalgebra k K) (hz : IsPoint z) [IsLocalRing z] :
    ∃ (d' : ℕ) (W' : Fin d' → K), LiftsResidueTranscendenceBasis z W' ∧ Algebra.trdeg k (IsLocalRing.ResidueField z) = d' := by
  classical
  haveI := essFiniteType_residueField_of_isPoint hB hz
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (IsLocalRing.ResidueField z)
  haveI : Finite s := finite_of_isTranscendenceBasis hs
  haveI : Fintype s := Fintype.ofFinite s
  let w : Fin (Fintype.card s) → (IsLocalRing.ResidueField z) :=
    fun i => ((Fintype.equivFin s).symm i : _)
  have hw : IsTranscendenceBasis k w := hs.comp_equiv (Fintype.equivFin s).symm
  let ρ : z →ₐ[k] (IsLocalRing.ResidueField z) :=
    IsScalarTower.toAlgHom k z (IsLocalRing.ResidueField z)
  have hρ : ∀ x : z, ρ x = IsLocalRing.residue z x := fun x => rfl
  have hres : ∀ {ι : Type} (v : ι → z) (q : MvPolynomial ι k),
      ρ (aeval v q) = aeval (fun i => ρ (v i)) q :=
    fun v q => by
      have h := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k) v ρ)
      simpa using h
  have hU : ∀ x : z, IsUnitIn z (x : K) ↔ ρ x ≠ 0 := fun x => by
    rw [hB.isU_iff, hρ, IsLocalRing.residue_ne_zero_iff_isUnit]
  let L : (IsLocalRing.ResidueField z) → z := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ x, ρ (L x) = x := fun x => Function.surjInv_eq IsLocalRing.residue_surjective x
  let W' : Fin (Fintype.card s) → K := fun i => (L (w i) : K)
  refine ⟨Fintype.card s, W', ⟨fun p hp => ?_, fun f hf => ?_⟩, ?_⟩
  · have e1 : aeval W' p = ((aeval (fun i => L (w i)) p : z) : K) := coe_aeval_subalgebra z _ p
    rw [e1, hU, hres]
    simp only [hL]
    intro h0
    exact hp ((algebraicIndependent_iff.mp hw.1) p h0)
  · set v : Option (Fin (Fintype.card s)) → z :=
      fun o => Option.elim o ⟨f, hf⟩ (fun i => L (w i))
    have hnot : ¬ AlgebraicIndependent k
        (fun o : Option (Fin (Fintype.card s)) => o.elim (ρ ⟨f, hf⟩) w) :=
      fun h => (AlgebraicIndependent.option_iff.mp h).2 ((hw.isAlgebraic).isAlgebraic _)
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨q, hq0, hq⟩ := hnot
    refine ⟨q, hq, ?_⟩
    have e1 : aeval (fun o => Option.elim o f W') q = ((aeval v q : z) : K) := by
      rw [← coe_aeval_subalgebra z v q]; congr 2; funext o; cases o <;> rfl
    rw [e1]
    refine ⟨(aeval v q).2, fun h => (hU _).mp h ?_⟩
    rw [hres, ← hq0]; congr 2; funext o; cases o <;> simp [v, hL]
  · have h := hw.lift_cardinalMk_eq_trdeg
    simpa using h.symm

theorem card_eq_trdeg_add_pDegree (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (z : Subalgebra k K) (hz : IsPoint z) [IsLocalRing z] {d : ℕ}
    (W : Fin d → K)
    (hW : IsResiduePBasisLift z W) {d' : ℕ} (hd' : Algebra.trdeg k (IsLocalRing.ResidueField z) = d') :
    d = d' + pDegree k := by
  haveI := essFiniteType_residueField_of_isPoint hB hz
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hκk : ringExpChar (IsLocalRing.ResidueField z) = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k _
  haveI : Fact (ringExpChar K).Prime := ⟨hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  haveI : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]
    exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  have h1 := ExistsHomogeneousLogCoord.isPBasis_residue_of_isResiduePBasisLift z W hW
  have h2 : HasPDegree (ringExpChar (IsLocalRing.ResidueField z)) (IsLocalRing.ResidueField z) d := by
    rw [hκk, ← hKk]; exact ⟨hKk ▸ hpk, _, h1⟩
  exact IsPDegree.unique h2 (pDegreeEqTrdegAddPDegree k _ d' hd')

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
