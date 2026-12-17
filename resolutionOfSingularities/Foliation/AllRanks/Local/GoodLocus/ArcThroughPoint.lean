import Mathlib
import Foliation.AllRanks.Local.GoodLocus.ArcWithFieldExtension
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodAlongCurveReduction

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem existsArcAlongCurve : ExistsArcAlongCurve.{u} := by
  intro k _ _ _ B _ _ _ _ p Q _ _ hQp hne hcurve s w
  classical
  haveI : Ring.DimensionLEOne (B ⧸ Q) := ⟨fun {P1} hP1 hprime => by
    let Q' := P1.comap (Ideal.Quotient.mk Q)
    haveI : Q'.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk Q) P1
    have hQQ' : Q ≤ Q' := fun b hb => by
      show Ideal.Quotient.mk Q b ∈ P1
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hb]; exact zero_mem _
    have e : Q'.map (Ideal.Quotient.mk Q) = P1 :=
      Ideal.map_comap_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective P1
    rcases hcurve Q' hQQ' with h | h
    · exfalso; apply hP1
      rw [← e, h, Ideal.map_quotient_self]
    · rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective h with
        ht | hm
      · exact absurd (e ▸ ht) hprime.ne_top
      · exact e ▸ hm⟩
  let M := p.map (Ideal.Quotient.mk Q)
  have hcomap : M.comap (Ideal.Quotient.mk Q) = p := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hQp]
  have : M.IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective ‹p.IsMaximal›).resolve_left
      fun ht => (‹p.IsMaximal›).ne_top (by
        rw [← hcomap]
        show Ideal.comap (Ideal.Quotient.mk Q) (Ideal.map (Ideal.Quotient.mk Q) p) = ⊤
        rw [ht, Ideal.comap_top])
  have hM : M ≠ ⊥ := by
    intro h
    apply hne
    refine le_antisymm hQp fun b hb => ?_
    have : Ideal.Quotient.mk Q b ∈ M := Ideal.mem_map_of_mem _ hb
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  haveI : FiniteDimensional (ResidueField (Localization.AtPrime Q))
      ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨χ, ψ, hcomp, hinj, hMψ⟩ := exists_laurent_embedding_of_maximal k (B ⧸ Q) M hM (ResidueField (Localization.AtPrime Q))
    ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w))
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ k Q), χ, fun b => ?_, fun b hb => ?_, fun b => ?_⟩
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    constructor
    · intro h
      exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj (h.trans (map_zero ψ).symm))
    · intro h
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  · exact hMψ _ (Ideal.mem_map_of_mem _ hb)
  · have := hcomp (Ideal.Quotient.mk Q b)
    rw [Ideal.algebraMap_quotient_residueField_mk,
      IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) Q.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq] at this
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this

end Foliation.AllRanks.Local.GoodLocus
