import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogGerm.ConeStratum
import LargeCharacteristic.Mixed.LogGerm.ConePreLift
import LargeCharacteristic.Excellent.Descent.GenericInvAssembly
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Mixed.LogDescent.GenericLogSpread
import LargeCharacteristic.Mixed.LogDescent.GenericLogBridge
import LargeCharacteristic.Mixed.ExcellentFiniteType
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeKer
import LargeCharacteristic.Mixed.LogDescent.PowerSeriesSum
import LargeCharacteristic.Mixed.LogDescent.LogLiftUnits
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeMap
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1PolyCompletion
import LargeCharacteristic.Mixed.LogDescent.GenericLogGlobal
import LargeCharacteristic.Mixed.LogDescent.AwayToCompletion
import LargeCharacteristic.Mixed.LogDescent.EvalZeroAway
import LargeCharacteristic.Mixed.LogDescent.HeightEvalZero
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1Small
import LargeCharacteristic.Mixed.LogDescent.GenericLogRankPos
import LargeCharacteristic.Mixed.LogDescent.ResidueFieldQuotBot
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1AtPointData

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem genericLogInv1_excInvAtPrime_eq_logSystemInv {R : Type u} [CommRing R] {ι : Type} [Fintype ι] {N : ℕ}
    (F : MonicSystem R ι) (g : Gauge N) (y : Ideal R) [y.IsPrime] {σ : Type} [Fintype σ] {A : Type u}
    [CommRing A] [IsLocalRing (MvPowerSeries σ A)] (θ : Localization.AtPrime y →+* MvPowerSeries σ A)
    (hθ : LocalInvariant.IsLocalCompletion θ)
    (hex : ∃ (κ : Type u) (_ : Field κ) (τ : Type) (_ : Fintype τ),
      Nonempty (MvPowerSeries σ A ≃+* MvPowerSeries τ κ)) :
    Excellent.excInvAtPrime F g y =
      logSystemInv g (F.map (θ.comp (algebraMap R (Localization.AtPrime y)))) := by
  unfold logSystemInv
  obtain ⟨κ₀, _, τ₀, _, ⟨Φ₀⟩⟩ := hex
  apply le_antisymm
  · refine le_iInf fun κ => le_iInf fun _ => le_iInf fun τ => le_iInf fun _ => le_iInf fun Φ => ?_
    have hΦ : LocalInvariant.IsLocalCompletion (Φ.toRingHom.comp θ) :=
      Excellent.excGeneric_isLocalCompletion_ringEquiv hθ Φ
    rw [Excellent.Descent.GenericData.genericInv_excInvAtPrime_eq F g y _ hΦ, MonicSystem.map_map]
    rfl
  · have hΦ : LocalInvariant.IsLocalCompletion (Φ₀.toRingHom.comp θ) :=
      Excellent.excGeneric_isLocalCompletion_ringEquiv hθ Φ₀
    refine iInf_le_of_le κ₀ (iInf_le_of_le inferInstance (iInf_le_of_le τ₀ (iInf_le_of_le inferInstance
      (iInf_le_of_le Φ₀ ?_))))
    rw [Excellent.Descent.GenericData.genericInv_excInvAtPrime_eq F g y _ hΦ, MonicSystem.map_map]
    rfl

theorem genericLogInv1_exists_coneSystem {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) [IsDomain (logConeBase x Y e N nY nE)]
    [IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))]
    (hfin : letI := (logConeMap x Y e N nY nE).toModule;
      Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE))
    (hpos : 0 < (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE))) :
    ∃ F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m),
      IsLogConeSystem x Y e N nY nE F := by
  classical
  letI := (logConeMap x Y e N nY nE).toAlgebra
  letI : Module (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) :=
    (logConeMap x Y e N nY nE).toModule
  haveI := hfin
  choose P hP using fun i => exists_genericCharpoly_eq_map
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (E := logGr x Y e N nY nE)
    (logConeX x Y e N nY nE i)
  have hinj := IsFractionRing.injective (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))
  refine ⟨⟨genericRank _ (logGr x Y e N nY nE), P, fun i => ?_, fun i => ?_, hpos⟩, ⟨rfl, fun i => ?_⟩⟩
  · exact Polynomial.monic_of_injective hinj (by rw [hP i]; exact genericCharpoly_monic _)
  · rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP i, genericCharpoly_natDegree]
  · show (P i).map _ = logConeCharpoly x Y e N nY nE (logConeX x Y e N nY nE i)
    unfold logConeCharpoly
    rw [dif_pos hfin]
    exact hP i

theorem genericLogInv1_coneKer_map {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂]
    [Module.Flat D₁ D₂] {s m a : ℕ} (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
        (fun j => algebraMap D₁ D₂ (e j)) N nY nE =
      (logConeKer x Y e N nY nE).map (algebraMap D₁ D₂) := by
  exact genericLogInv1ConeKer_map_eq x Y e N nY nE

theorem genericLogInv1_polyCompletion {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    {a : ℕ} {C : Type u} [CommRing C] [IsLocalRing C] (ψ : Localization.AtPrime 𝔭 →+* C)
    (hψ : LocalInvariant.IsLocalCompletion ψ)
    [(Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime]
    [IsLocalRing (MvPowerSeries (Fin a) C)] :
    ∃ θ : Localization.AtPrime (Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) →+* MvPowerSeries (Fin a) C,
      LocalInvariant.IsLocalCompletion θ ∧
      ∀ f : MvPolynomial (Fin a) A, θ (algebraMap _ _ f) =
        (MvPolynomial.map (ψ.comp (algebraMap A (Localization.AtPrime 𝔭))) f : MvPolynomial (Fin a) C) := by
  exact genericLogInv1PolyCompletion_exists 𝔭 ψ hψ

theorem genericLogInv1_coneSystem_map {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂]
    [Module.Flat D₁ D₂] {s m a : ℕ} (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hker : (logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE).comap (algebraMap D₁ D₂) = logConeKer x Y e N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE)]
    (hfin : letI := (logConeMap x Y e N nY nE).toModule;
      Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE))
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    IsLogConeSystem (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE
      (F.map (MvPolynomial.map (Ideal.quotientMap _ (algebraMap D₁ D₂) (le_of_eq hker.symm)))) := by
  exact genericLogInv1ConeMap_isLogConeSystem x Y e N nY nE hker hfin F hF

theorem genericLogInv1_global {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type} [Fintype ι] (e : ι → B)
    (q : Ideal B) [q.IsPrime] (p : Ideal B) [p.IsPrime] (hpq : p ≤ q) {m a f : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (g : B) (hgq : g ∉ q)
    (hspan : (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map (algebraMap B (Localization.Away g)) =
      p.map (algebraMap B (Localization.Away g)))
    {p₀ d : ℕ} (u : Fin f → logCompletion (Localization.AtPrime q)) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin (Fintype.card ι) → ℕ)
    (hS : IsLogConeData (e := logOFamily (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) p₀ (d + 2)
      (fun i => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B _ (x' i)))
      (fun j => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B _ (Y' j))) u N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsNoetherianRing (Localization.AtPrime q)] :
    ∃ t : B, t ∉ q ∧ g ∣ t ∧
      logConeKer (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE =
        p.map (algebraMap B (Localization.Away t)) ∧
      (letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE).toModule;
        Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase
          (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE))
          (logGr (fun i => algebraMap B (Localization.Away t) (x' i))
            (fun j => algebraMap B (Localization.Away t) (Y' j))
            (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE)) := by
  exact genericLogGlobal_cone_near e q p hpq x' Y' g hgq hspan u N nY nE hS hpos

theorem genericLogInv1_powerSeries_sum (κ : Type u) [CommRing κ] (σ τ : Type) [Fintype σ] [Fintype τ] :
    Nonempty (MvPowerSeries σ (MvPowerSeries τ κ) ≃+* MvPowerSeries (σ ⊕ τ) κ) := by
  exact ⟨powerSeriesSumEquiv σ τ κ⟩

theorem genericLogInv1_isLogLift_units {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι]
    (ideal : ℝ → Ideal O) (centre : Ideal O) (e : ι → O) (ε : ι → ℚ) {m a f : ℕ} (x : Fin m → O) (Y : Fin a → O)
    (u : Fin f → O) (w : Fin a → ℚ) (hL : IsLogLift ideal centre e ε x Y u w) (x' : Fin m → O) (Y' : Fin a → O)
    (hx : ∀ i, ∃ t : O, IsUnit t ∧ x' i = t * x i) (hY : ∀ j, ∃ t : O, IsUnit t ∧ Y' j = t * Y j) :
    IsLogLift ideal centre e ε x' Y' u w := by
  exact logLiftUnits_isLogLift ideal centre e ε x Y u w hL x' Y' hx hY

theorem genericLogInv1_mvPolynomial_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (ν : Type) [Fintype ν] : IsIntegrallyClosed (MvPolynomial ν R) := by
  have h : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
    intro n
    induction n with
    | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
    | succ n ih => exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm
  have := h (Fintype.card ν)
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv R (Fintype.equivFin ν)).toRingEquiv.symm

theorem genericLogInv1_toCompletion {B : Type u} [CommRing B] (t : B) (z : Ideal B) [z.IsPrime] (htz : t ∉ z)
    [IsNoetherianRing (Localization.AtPrime z)] :
    ∃ φ : Localization.Away t →+* logCompletion (Localization.AtPrime z),
      φ.comp (algebraMap B (Localization.Away t)) =
        (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
          (algebraMap B (Localization.AtPrime z)) ∧ φ.Flat := by
  exact awayToCompletion_exists_flat t z htz

theorem genericLogInv1_ker_evalZero {A : Type u} [CommRing A] (𝔭 : Ideal A) (a : ℕ) :
    RingHom.ker (MvPolynomial.eval₂Hom (Ideal.Quotient.mk 𝔭) (fun _ : Fin a => 0)) =
      Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
  exact evalZeroAway_ker 𝔭 a

theorem genericLogInv1_height_evalZero {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (a : ℕ) :
    (Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).height = 𝔭.height + a := by
  exact heightEvalZero_height 𝔭 a

theorem genericLogInv1_map_quotient_away {B : Type u} [CommRing B] (t : B) (P z : Ideal B) [P.IsPrime] [z.IsPrime]
    (hPz : P ≤ z) (htz : t ∉ z) :
    (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime ∧
      (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).comap
        (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) = z := by
  exact evalZeroAway_map_quotient t P z hPz htz

theorem genericLogInv1_residueField_infinite {B : Type u} [CommRing B] (t : B) (P q : Ideal B) [P.IsPrime] [q.IsPrime]
    (hPq : P ≤ q) (htq : t ∉ q) (hinf : Infinite (ResidueField (Localization.AtPrime q)))
    [(q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime] :
    Infinite (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).ResidueField := by
  exact evalZeroAway_residueField_infinite t P q hPq htq hinf

theorem genericLogInv1_isRegularRing_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    [IsRegularRing R] : IsRegularRing S := by
  exact genericLogInv1Small_isRegularRing_of_ringEquiv e

theorem genericLogInv1_residueField_infinite_of_surjective {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Surjective f) [(RingHom.ker f).IsPrime] (𝔮 : Ideal S) [𝔮.IsPrime]
    (hinf : Infinite 𝔮.ResidueField) : Infinite (RingHom.ker f).ResidueField := by
  exact genericLogInv1Small_residueField_infinite_of_surjective f hf 𝔮 hinf

noncomputable def genericLogInv1_restrictA {B : Type u} [CommRing B] (t : B) (P : Ideal B) {ι : Type} [Fintype ι]
    (e : ι → B) {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B) (N : ℕ) (nY : Fin a → ℕ) (nE : ι → ℕ)
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t))) :
    MvPolynomial (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY (fun k => nE ((Fintype.equivFin ι).symm k))) →+* MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))) :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (Ideal.quotEquivOfEq hker).toRingHom)
    (Sum.elim (fun j => MvPolynomial.X j) (fun _ => 0))

theorem genericLogInv1_rank_pos {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type} [Fintype ι] (e : ι → B)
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
  exact genericLogRankPos_rank_pos e q hq hμ P hPq x' Y' t htq u N nY nE hS hker hfin

abbrev genericLogInv1D (B : Type u) [CommRing B] (z : Ideal B) [z.IsPrime] : Type u :=
  logCompletion (Localization.AtPrime z)

theorem genericLogInv1_infinite_bot {A : Type u} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (hinf : Infinite 𝔭.ResidueField) : Infinite (⊥ : Ideal (A ⧸ 𝔭)).ResidueField := by
  exact residueFieldQuotBot_infinite 𝔭 hinf

theorem genericLogInv1_atPoint {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p) {B : Type u} [CommRing B] (hB : IsExcellentRing B)
    {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime]
    (hq : LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
    (P : Ideal B) [P.IsPrime] (hPq : P ≤ q) {m a f : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (u : Fin f → Localization.AtPrime q) (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hLq : IsLogLift (logOIdeal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
      (logOCentre gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) (fun j => algebraMap B _ (e j))
      (logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
      (fun i => algebraMap B (Localization.AtPrime q) (x' i)) (fun j => algebraMap B (Localization.AtPrime q) (Y' j)) u w)
    (hμε : 1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
      logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0)
    (t : B) (htq : t ∉ q) [(P.map (algebraMap B (Localization.Away t))).IsPrime] (Ng : ℕ) (hN : 0 < Ng) (nYg : Fin a → ℕ) (hnY : ∀ j, (nYg j : ℚ) = Ng * w j) (nEι : ι → ℕ)
    (hnE : ∀ j, 0 < nEι j ∧ (Ng : ℚ) * logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) j ≤ nEι j)
    (hzs : ∀ (z : Ideal B) [z.IsPrime], q ≤ z → t ∉ z →
        (∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
          (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
            (fun j => algebraMap B (Localization.AtPrime z) (e j))
            (logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) (l : ℝ)) ∧
          algebraMap B (Localization.AtPrime z) (x' i) ^ n +
            ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0) ∧
        logGenSpread_centreAt z x' Y' e = P.map (algebraMap B (Localization.AtPrime z)) ∧
        (logGenSpread_centreAt z x' Y' e).IsPrime ∧
        (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞) ∧
        IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e))
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    [IsDomain (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))]
    (hfin : letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).toModule;
      Module.Finite (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
    (Fg : MonicSystem (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))) (Fin m))
    (hFg : IsLogConeSystem (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) Fg) :
    ∀ (z : Ideal B) [z.IsPrime] [IsNoetherianRing (Localization.AtPrime z)], q ≤ z → t ∉ z →
      LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
      ∀ (_ : (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t)))))).IsPrime),
        ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))))) ≤ ((d + 2 - 1 : ℕ) : WithBot ℕ∞) ∧
          ∃ (f : ℕ) (x : Fin m → genericLogInv1D B z) (Y : Fin a → genericLogInv1D B z)
            (u : Fin f → genericLogInv1D B z) (N : ℕ) (nY : Fin a → ℕ)
            (nE : Fin (Fintype.card ι) → ℕ) (w : Fin a → ℚ)
            (_ : IsDomain (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              N nY nE))
            (Fz : MonicSystem (MvPolynomial (LogConeVar a nE)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)) (Fin m))
            (_ : IsLocalRing (MvPowerSeries (Fin a)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)))
            (θ : Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
                Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t)))))) →+*
              MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)),
            IsLogConeData (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              p₀ (d + 2) x Y u N nY nE ∧
            IsLogConeSystem x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE Fz ∧
            (∀ j, 0 < nE j) ∧ (∀ j, w j = (nY j : ℚ) / N) ∧ (∀ j, 0 < w j ∧ w j ≤ 1) ∧
            (z = q → IsLogConeSetting (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              gau p₀ (d + 2) x Y u w N nY nE) ∧
            ringChar (ResidueField (genericLogInv1D B z)) = ringChar (ResidueField (Localization.AtPrime q)) ∧
            LocalInvariant.IsLocalCompletion θ ∧
            (Fg.map (genericLogInv1_restrictA t P e x' Y' Ng nYg nEι hker)).map (θ.comp (algebraMap _ _)) =
              Fz.map (logConeRestrict x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
                N nY nE) ∧
            ∃ (κ : Type u) (_ : Field κ) (τ : Type) (_ : Fintype τ),
              Nonempty (MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE) ≃+*
                  MvPowerSeries τ κ)  := by
  exact genericLogInv1AtPointData_atPoint gau hg hB e q hq P hPq x' Y' u w hw hLq hμε t htq Ng hN nYg hnY nEι hnE hzs hker hfin Fg hFg

section Cones

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

set_option maxHeartbeats 1000000 in

theorem genericLogInv1_cones (hlift : LogOLiftProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B],
    IsExcellentRing B → ∀ {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ (g₀ : B) (A : Type u) (_ : CommRing A) (_ : Algebra B A) (p a m : ℕ)
        (F : MonicSystem (MvPolynomial (Fin a) A) (Fin m)),
        g₀ ∉ q ∧ p.Prime ∧ p₀ ≤ p ∧ CharP A p ∧ IsDomain A ∧ IsExcellentRing A ∧
        (∀ c : A, ∃ (b : B) (k : ℕ), algebraMap B A b = c * algebraMap B A g₀ ^ k) ∧
        IsRegularRing (MvPolynomial (Fin a) A) ∧
        (∀ (z : Ideal B) [z.IsPrime], q ≤ z → g₀ ∉ z →
          (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
            Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime ∧
          ∀ b : B, MvPolynomial.C (algebraMap B A b) ∈ Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
            Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) → b ∈ z) ∧
        (∃ (h : ℕ) (t : Fin h → MvPolynomial (Fin a) A),
          Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) =
            Ideal.span (Set.range t) ∧
          (Ideal.span (Set.range t)).height = h ∧
          IsRegularRing (MvPolynomial (Fin a) A ⧸ Ideal.span (Set.range t)) ∧
          ∀ (_ : (Ideal.span (Set.range t)).IsPrime), Infinite (Ideal.span (Set.range t)).ResidueField) ∧
        ∀ (z : Ideal B) [z.IsPrime] [IsNoetherianRing (Localization.AtPrime z)], q ≤ z → g₀ ∉ z →
          LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          ∀ (_ : (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime),
          ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)))) ≤
            ((d + 2 - 1 : ℕ) : WithBot ℕ∞) ∧
          ∃ (f : ℕ) (x : Fin m → genericLogInv1D B z) (Y : Fin a → genericLogInv1D B z)
            (u : Fin f → genericLogInv1D B z) (N : ℕ) (nY : Fin a → ℕ)
            (nE : Fin (Fintype.card ι) → ℕ) (w : Fin a → ℚ)
            (_ : IsDomain (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              N nY nE))
            (Fz : MonicSystem (MvPolynomial (LogConeVar a nE)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)) (Fin m))
            (_ : IsLocalRing (MvPowerSeries (Fin a)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)))
            (θ : Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
                Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) →+*
              MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)),
            IsLogConeData (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              p₀ (d + 2) x Y u N nY nE ∧
            IsLogConeSystem x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE Fz ∧
            (∀ j, 0 < nE j) ∧ (∀ j, w j = (nY j : ℚ) / N) ∧ (∀ j, 0 < w j ∧ w j ≤ 1) ∧
            (z = q → IsLogConeSetting (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              gau p₀ (d + 2) x Y u w N nY nE) ∧
            ringChar (ResidueField (genericLogInv1D B z)) = p ∧
            LocalInvariant.IsLocalCompletion θ ∧
            F.map (θ.comp (algebraMap _ _)) =
              Fz.map (logConeRestrict x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
                N nY nE) ∧
            ∃ (κ : Type u) (_ : Field κ) (τ : Type) (_ : Fintype τ),
              Nonempty (MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE) ≃+*
                  MvPowerSeries τ κ) := by
  intro B _ hB ι _ e q _ he hq hμε
  classical
  haveI : IsNoetherianRing B := hB.1
  haveI : IsDomain (Localization.AtPrime q) := hq.isDomain
  have hcatq : IsCatenaryRing (Localization.AtPrime q) := hq.excellent.2.2.2 (Localization.AtPrime q)
  obtain ⟨m, a, f, x, Y, u, w, hL, -⟩ :=
    hlift (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) hq hμε.1 hμε.2
  have hL0 := hL
  obtain ⟨hw, hm, hdim, -, -, heqn⟩ := hL
  obtain ⟨g, x', Y', P, hPp, hPq, hgq, hx', hY', hspan, hzs⟩ :=
    logGenSpread_spread_prime hB e q hcatq x Y u w _ hm hdim heqn

  have hp : (ringChar (ResidueField (Localization.AtPrime q))).Prime := hq.prime_residueChar
  have hpp₀ : p₀ ≤ ringChar (ResidueField (Localization.AtPrime q)) := hq.le_residueChar

  have hcq := (hzs q le_rfl hgq)

  obtain ⟨N, hN, nY, hnY⟩ := logGenSpread_common_den w (fun j => (hw j).1.le)
  let nE : ι → ℕ := fun j => ⌈(N : ℚ) * logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) j⌉₊ + 1
  have hnE : ∀ j, 0 < nE j ∧ (N : ℚ) * logOWeights gau (Localization.AtPrime q)
      (fun j => algebraMap B _ (e j)) j ≤ nE j := by
    intro j
    refine ⟨Nat.succ_pos _, ?_⟩
    have h1 := Nat.le_ceil ((N : ℚ) * logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) j)
    push_cast [nE]
    linarith

  have hunits : ∀ (v : B), v ∈ q.primeCompl → IsUnit (algebraMap B (Localization.AtPrime q) v) :=
    fun v hv => IsLocalization.map_units (Localization.AtPrime q) (⟨v, hv⟩ : q.primeCompl)
  have hxq : Ideal.span (Set.range fun i => algebraMap B (Localization.AtPrime q) (x' i)) =
      Ideal.span (Set.range x) :=
    logGenSpread_span_range_units x _ fun i => by
      obtain ⟨t, ht, h⟩ := hx' i
      exact ⟨_, hunits t ht, h⟩
  have hYq : Ideal.span (Set.range fun j => algebraMap B (Localization.AtPrime q) (Y' j)) =
      Ideal.span (Set.range Y) :=
    logGenSpread_span_range_units Y _ fun j => by
      obtain ⟨t, ht, h⟩ := hY' j
      exact ⟨_, hunits t ht, h⟩
  have hmq : Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime q) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime q) (Y' j)) ∪ Set.range u ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime q) (e j))) = maximalIdeal (Localization.AtPrime q) := by
    rw [← hm]
    simp only [Ideal.span_union, hxq, hYq]
  have hSq := logGenSpread_isLogConeData hq (fun i => algebraMap B (Localization.AtPrime q) (x' i))
    (fun j => algebraMap B (Localization.AtPrime q) (Y' j)) u w _ hmq hdim hw hcq.1 N hN nY hnY nE hnE

  have hPe : ∀ j, e j ∈ P := by
    intro j
    have h1 : algebraMap B (Localization.AtPrime q) (e j) ∈ logGenSpread_centreAt q x' Y' e := by
      rw [logGenSpread_centreAt_eq_span]
      exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    rw [hcq.2.1] at h1
    have h2 := (IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) hPp
      (by rw [Set.disjoint_left]; intro b hb hbP; exact hb (hPq hbP))).le
    exact h2 h1
  have hpP : (((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : B)) ∈ P := by
    obtain ⟨j₀⟩ := hq.nonempty
    have h1 := hq.residueChar_mem j₀
    have h2 : ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : Localization.AtPrime q) ∈
        P.map (algebraMap B (Localization.AtPrime q)) := by
      refine (Ideal.span_le.mpr ?_) h1
      rintro _ rfl
      exact Ideal.mem_map_of_mem _ (hPe j₀)
    rw [← map_natCast (algebraMap B (Localization.AtPrime q))] at h2
    exact (IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) hPp
      (by rw [Set.disjoint_left]; intro b hb hbP; exact hb (hPq hbP))).le h2

  haveI hqb : (q.map (Ideal.Quotient.mk P)).IsPrime := Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPq)
  have hsubP : Algebra.algebraMapSubmonoid (B ⧸ P) q.primeCompl = (q.map (Ideal.Quotient.mk P)).primeCompl := by
    ext c
    constructor
    · rintro ⟨r, hr, rfl⟩ hc
      exact hr ((Ideal.mem_quotient_iff_mem hPq).mp hc)
    · intro hc
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨r, fun hr => hc ((Ideal.mem_quotient_iff_mem hPq).mpr hr), rfl⟩
  haveI : IsLocalization (q.map (Ideal.Quotient.mk P)).primeCompl
      (Localization.AtPrime q ⧸ P.map (algebraMap B (Localization.AtPrime q))) := hsubP ▸ inferInstance
  have hregP : IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk P))) := by
    have h1 : IsRegularLocalRing (Localization.AtPrime q ⧸ P.map (algebraMap B (Localization.AtPrime q))) := by
      have h2 := hcq.2.2.2.2
      rw [hcq.2.1] at h2
      exact h2
    exact Excellent.Descent.genericBridge_isRegularLocalRing_of_ringEquiv
      (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk P)).primeCompl
        (Localization.AtPrime q ⧸ P.map (algebraMap B (Localization.AtPrime q)))
        (Localization.AtPrime (q.map (Ideal.Quotient.mk P)))).toRingEquiv
  haveI : Fact (ringChar (ResidueField (Localization.AtPrime q))).Prime := ⟨hp⟩
  obtain ⟨γ, hγq, hγ⟩ := Excellent.Descent.genericBridge_spread_regular_of_mem
    (p := ringChar (ResidueField (Localization.AtPrime q))) hB q P hPq hpP hregP

  have hgγq : g * γ ∉ q := fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hgq hγq
  have hspan' : (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map
      (algebraMap B (Localization.Away (g * γ))) = P.map (algebraMap B (Localization.Away (g * γ))) := by
    have hc : (IsLocalization.Away.awayToAwayRight g γ).comp (algebraMap B (Localization.Away g)) =
        algebraMap B (Localization.Away (g * γ)) := by
      ext b
      exact IsLocalization.Away.awayToAwayRight_eq g γ b
    rw [← hc, ← Ideal.map_map, ← Ideal.map_map, hspan]
  obtain ⟨t, htq, hgt, hkert, hfint⟩ := genericLogInv1_global e q P hPq x' Y' (g * γ) hgγq hspan'
    (fun k => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q)) (u k)) N nY
    (fun k => nE ((Fintype.equivFin ι).symm k)) hSq (fun k => (hnE _).1)
  have hγt : γ ∣ t := dvd_trans (dvd_mul_left γ g) hgt
  have hgt' : g ∣ t := dvd_trans (dvd_mul_right g γ) hgt
  obtain ⟨hicA, hregA, h, tg, htg, hht, hregq⟩ := hγ t hγt htq _ rfl

  have hdisjt : Disjoint ((Submonoid.powers t : Submonoid B) : Set B) (P : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact htq (hPq (hPp.mem_of_pow_mem n hn))
  haveI hPt : (P.map (algebraMap B (Localization.Away t))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) (Localization.Away t) P hPp hdisjt
  haveI hdom₁ : IsDomain (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i))
      (fun j => algebraMap B (Localization.Away t) (Y' j))
      (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) := by
    have h1 : (RingHom.ker (algebraMap (Localization.Away t) (logGr (fun i => algebraMap B (Localization.Away t) (x' i))
      (fun j => algebraMap B (Localization.Away t) (Y' j))
      (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))))).IsPrime := by
      have := hkert
      unfold logConeKer at this
      rw [this]
      exact hPt
    exact Ideal.Quotient.isDomain _
  let eA := Ideal.quotEquivOfEq hkert
  haveI : IsDomain (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) := Ideal.Quotient.isDomain _
  haveI := hicA
  haveI : IsIntegrallyClosed (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i))
      (fun j => algebraMap B (Localization.Away t) (Y' j))
      (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) := IsIntegrallyClosed.of_equiv eA.symm
  haveI := genericLogInv1_mvPolynomial_isIntegrallyClosed (R := logConeBase
      (fun i => algebraMap B (Localization.Away t) (x' i))
      (fun j => algebraMap B (Localization.Away t) (Y' j))
      (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k)))

  have hpos₁ : 0 < (letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i))
      (fun j => algebraMap B (Localization.Away t) (Y' j))
      (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))).toModule;
      genericRank (MvPolynomial (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k)))
        (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
          (fun k => nE ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY
          (fun k => nE ((Fintype.equivFin ι).symm k)))) := by
    exact genericLogInv1_rank_pos e q hq hμε.1 P hPq x' Y' t htq
      (fun k => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q)) (u k)) N nY nE hSq hkert hfint
  obtain ⟨Fg, hFg⟩ := genericLogInv1_exists_coneSystem _ _ _ N nY _ hfint hpos₁
  let restrictA := genericLogInv1_restrictA t P e x' Y' N nY nE hkert
  refine ⟨t, Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)), inferInstance, inferInstance,
    ringChar (ResidueField (Localization.AtPrime q)), a, m, Fg.map restrictA, htq, hp, hpp₀, ?_, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))
        ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : B) = 0 := by
      rw [IsScalarTower.algebraMap_apply B (Localization.Away t)
        (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hpP
    rw [map_natCast] at h1
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h1
  ·
    have hBt : IsExcellentRing (Localization.Away t) :=
      Excellent.isExcellentRing_localization (Submonoid.powers t) (Localization.Away t) hB
    exact excellentFiniteType_isExcellentRing hBt
  ·
    intro c
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨b, _, ⟨k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) y
    refine ⟨b, k, ?_⟩
    simp only at hb
    rw [IsScalarTower.algebraMap_apply B (Localization.Away t)
      (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b, ← hb,
      IsScalarTower.algebraMap_apply B (Localization.Away t)
      (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) t, map_mul, map_pow, map_pow]
    rfl
  ·
    haveI := hregA
    infer_instance
  ·
    intro z _ hqz htz
    obtain ⟨hzA, hzc⟩ := genericLogInv1_map_quotient_away t P z (hPq.trans hqz) htz
    haveI := hzA
    have hmap : Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z =
        Ideal.map (MvPolynomial.C : _ →+* MvPolynomial (Fin a) _)
          (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) := by
      rw [Ideal.map_map]
    rw [hmap, ← genericLogInv1_ker_evalZero]
    refine ⟨RingHom.ker_isPrime _, fun b hb => ?_⟩
    rw [RingHom.mem_ker, MvPolynomial.eval₂Hom_C, Ideal.Quotient.eq_zero_iff_mem] at hb
    rw [← hzc]
    exact hb
  ·
    obtain ⟨hqA, hqc⟩ := genericLogInv1_map_quotient_away t P q hPq htq
    haveI := hqA
    have hqA_eq : q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) =
        Ideal.span (Set.range tg) := by
      rw [IsScalarTower.algebraMap_eq B (Localization.Away t)
        (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))), ← Ideal.map_map,
        Ideal.Quotient.algebraMap_eq]
      exact htg
    have hyq : Ideal.map ((MvPolynomial.C).comp
        (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) q ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) _)) =
        Ideal.map (MvPolynomial.C : _ →+* MvPolynomial (Fin a) _)
          (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) _)) := by
      rw [Ideal.map_map]
    have hspanEq : Ideal.map ((MvPolynomial.C).comp
        (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) q ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) _)) =
        Ideal.span (Set.range (fun k => Sum.elim (fun i => MvPolynomial.C (tg i))
          (fun j => (MvPolynomial.X j : MvPolynomial (Fin a) _)) (finSumFinEquiv.symm k))) := by
      rw [hyq, hqA_eq, Ideal.map_span, show (fun k => Sum.elim (fun i => MvPolynomial.C (tg i))
          (fun j => (MvPolynomial.X j : MvPolynomial (Fin a) _)) (finSumFinEquiv.symm k)) =
          Sum.elim (fun i => MvPolynomial.C (tg i)) (fun j => (MvPolynomial.X j : MvPolynomial (Fin a) _)) ∘
            finSumFinEquiv.symm from rfl, finSumFinEquiv.symm.surjective.range_comp, Set.Sum.elim_range,
        Ideal.span_union, ← Set.range_comp]
      rfl
    have hf : Function.Surjective (MvPolynomial.eval₂Hom (Ideal.Quotient.mk
        (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))))
        (fun _ : Fin a => 0)) := by
      intro c
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨MvPolynomial.C c, by simp⟩
    have hker := genericLogInv1_ker_evalZero
      (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) a
    refine ⟨h + a, fun k => Sum.elim (fun i => MvPolynomial.C (tg i))
      (fun j => (MvPolynomial.X j : MvPolynomial (Fin a) _)) (finSumFinEquiv.symm k), hspanEq, ?_, ?_, ?_⟩
    · rw [← hspanEq, hyq, genericLogInv1_height_evalZero, hqA_eq, ← htg, hht]
      push_cast
      rfl
    · rw [← hspanEq, hyq, ← hker]
      haveI : IsRegularRing ((Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) ⧸
          q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) := by
        rw [hqA_eq]
        exact hregq
      exact genericLogInv1_isRegularRing_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf).symm
    · intro hP'
      have hinfq : Infinite (q.map (algebraMap B (Localization.Away t ⧸
          P.map (algebraMap B (Localization.Away t))))).ResidueField :=
        genericLogInv1_residueField_infinite t P q hPq htq hq.infinite_residueField
      have hbot := genericLogInv1_infinite_bot _ hinfq
      haveI : (RingHom.ker (MvPolynomial.eval₂Hom (Ideal.Quotient.mk
          (q.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))))
          (fun _ : Fin a => 0))).IsPrime := RingHom.ker_isPrime _
      have h1 := genericLogInv1_residueField_infinite_of_surjective _ hf ⊥ hbot
      have hc : ∀ (I J : Ideal (MvPolynomial (Fin a) (Localization.Away t ⧸
          P.map (algebraMap B (Localization.Away t))))) [I.IsPrime] [J.IsPrime], I = J →
          Infinite I.ResidueField → Infinite J.ResidueField := by
        rintro I J _ _ rfl hI
        exact hI
      exact hc _ _ (by rw [← hspanEq, hyq, ← hker]) h1
  ·
    have hLq := genericLogInv1_isLogLift_units _ _ _ _ x Y u w hL0
      (fun i => algebraMap B (Localization.AtPrime q) (x' i)) (fun j => algebraMap B (Localization.AtPrime q) (Y' j))
      (fun i => by obtain ⟨s₀, hs₀, h₀⟩ := hx' i; exact ⟨_, hunits s₀ hs₀, h₀⟩)
      (fun j => by obtain ⟨s₀, hs₀, h₀⟩ := hY' j; exact ⟨_, hunits s₀ hs₀, h₀⟩)
    intro z _ _ hqz htz hz hyz
    exact genericLogInv1_atPoint gau hg hB e q hq P hPq x' Y' u w hw hLq hμε t htq N hN nY hnY nE hnE
      (fun z _ hqz htz => hzs z hqz (fun hgz => htz (Ideal.mem_of_dvd _ hgt' hgz))) hkert hfint Fg hFg z hqz htz hz hyz

end Cones

end LargeCharacteristic.Mixed

end
