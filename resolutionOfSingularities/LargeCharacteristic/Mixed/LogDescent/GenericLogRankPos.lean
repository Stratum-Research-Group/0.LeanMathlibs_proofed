import LargeCharacteristic.Mixed.LogDescent.AwayToCompletion
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeKer
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogStage.Defs
import Mathlib.RingTheory.Ideal.GoingDown

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem genericLogRankPos_rank_pos {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type} [Fintype ι] (e : ι → B)
    (q : Ideal B) [q.IsPrime] {p₀ d : ℕ} (hq : LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
    (hμ : 1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) (P : Ideal B) [P.IsPrime]
    (hPq : P ≤ q) {m a f : ℕ} (x' : Fin m → B) (Y' : Fin a → B) (t : B) (htq : t ∉ q)
    (u : Fin f → logCompletion (Localization.AtPrime q)) (N : ℕ) (nY : Fin a → ℕ) (nE : ι → ℕ)
    (hS : IsLogConeData (e := logOFamily (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) p₀ (d + 2)
      (fun i => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q)) (algebraMap B _ (x' i)))
      (fun j => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q)) (algebraMap B _ (Y' j)))
      u N nY (fun k => nE ((Fintype.equivFin ι).symm k)))
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    [IsDomain (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k)))]
    (hfin : letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k))).toModule;
      Module.Finite (MvPolynomial (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k)))) :
    0 < (letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k))).toModule;
      genericRank (MvPolynomial (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k)))) := by
  have hnoeth : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  obtain ⟨φ, hφ, hflat⟩ := awayToCompletion_exists_flat t q htq
  letI : Algebra (Localization.Away t) (logCompletion (Localization.AtPrime q)) := φ.toAlgebra
  have : Module.Flat (Localization.Away t) (logCompletion (Localization.AtPrime q)) := hflat
  have hmap : ∀ b : B, algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) b) =
      algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.AtPrime q) b) := fun b => RingHom.congr_fun hφ b
  have hx : (fun i => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) (x' i))) =
      fun i => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.AtPrime q) (x' i)) := funext fun i => hmap _
  have hY : (fun j => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) (Y' j))) =
      fun j => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.AtPrime q) (Y' j)) := funext fun j => hmap _
  have he : (fun k => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k)))) =
      logOFamily (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) := funext fun k => hmap _
  rw [← hx, ← hY, ← he] at hS
  rw [logOMu, dif_pos hnoeth, ← he] at hμ

  have hkerD := genericLogInv1ConeKer_map_eq (D₂ := logCompletion (Localization.AtPrime q))
    (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j))
    (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
    (fun k => nE ((Fintype.equivFin ι).symm k))
  have hprime := (logConeBase_equiv hS).1
  have : IsDomain (logConeBase (fun i => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) (x' i)))
      (fun j => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.Away t) (Y' j)))
      (fun k => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k)))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) :=
    (Ideal.Quotient.isDomain_iff_prime _).2 hprime
  rw [hker] at hkerD
  have hPt : (P.map (algebraMap B (Localization.Away t))).IsPrime := by
    refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) (Localization.Away t) P
      inferInstance ?_
    refine Set.disjoint_left.2 fun z hz hzP => ?_
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hz
    exact htq (hPq ((inferInstance : P.IsPrime).mem_of_pow_mem n hzP))
  have hcomap : (logConeKer (fun i => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
      (algebraMap B (Localization.Away t) (x' i)))
      (fun j => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.Away t) (Y' j)))
      (fun k => algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))
        (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k)))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))).comap
        (algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))) =
      logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j))
        (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) := by
    rw [hker]
    rw [hkerD] at hprime ⊢
    have := hprime
    have : (P.map (algebraMap B (Localization.Away t))).IsPrime := hPt
    set Pt := P.map (algebraMap B (Localization.Away t)) with hPtdef
    set Q := Pt.map (algebraMap (Localization.Away t) (logCompletion (Localization.AtPrime q))) with hQdef
    have : Q.LiesOver (Q.under (Localization.Away t)) := ⟨rfl⟩
    obtain ⟨P₂, hP₂Q, hP₂, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Pt)
      (q := Q.under (Localization.Away t)) Q Ideal.le_comap_map
    have hover : Pt = P₂.under (Localization.Away t) := hlies.over
    have hQP₂ : Q ≤ P₂ := by
      rw [hQdef, hover]
      exact Ideal.map_comap_le
    have hEq : Q = P₂ := le_antisymm hQP₂ hP₂Q
    rw [Ideal.under] at hover
    rw [hEq, ← hover]
  rw [← logGr_genericRank_baseChange (D₂ := logCompletion (Localization.AtPrime q))
    (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j))
    (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
    (fun k => nE ((Fintype.equivFin ι).symm k)) hcomap, logCone_rank hS]
  omega

end LargeCharacteristic.Mixed

end
