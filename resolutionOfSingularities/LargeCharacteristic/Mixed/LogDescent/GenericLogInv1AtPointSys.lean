import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeMap
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeKer

noncomputable section

universe u

open scoped Classical

namespace LargeCharacteristic.Mixed

theorem genericLogInv1AtPointSys_restrict_C {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (c : logConeBase x Y e N nY nE) :
    logConeRestrict x Y e N nY nE (MvPolynomial.C c) =
      ((MvPolynomial.C c : MvPolynomial (Fin a) (logConeBase x Y e N nY nE)) :
        MvPowerSeries (Fin a) (logConeBase x Y e N nY nE)) := by
  unfold logConeRestrict
  simp [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]

theorem genericLogInv1AtPointSys_restrict_inl {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin a) :
    logConeRestrict x Y e N nY nE (MvPolynomial.X (Sum.inl j)) =
      ((MvPolynomial.X j : MvPolynomial (Fin a) (logConeBase x Y e N nY nE)) :
        MvPowerSeries (Fin a) (logConeBase x Y e N nY nE)) := by
  unfold logConeRestrict
  simp [MvPolynomial.coe_X]

theorem genericLogInv1AtPointSys_restrict_inr {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : {j : Fin s // 0 < nE j}) :
    logConeRestrict x Y e N nY nE (MvPolynomial.X (Sum.inr j)) = 0 := by
  unfold logConeRestrict
  simp

theorem genericLogInv1AtPointSys_exists {B : Type u} [CommRing B] (t : B) (P : Ideal B)
    [(P.map (algebraMap B (Localization.Away t))).IsPrime] {ι : Type} [Fintype ι] (e : ι → B) {m a : ℕ}
    (x' : Fin m → B) (Y' : Fin a → B) (Ng : ℕ) (nYg : Fin a → ℕ) (nEι : ι → ℕ)
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    [IsDomain (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))]
    (hfin : letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).toModule;
      Module.Finite (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
    (Fg : MonicSystem (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))) (Fin m))
    (hFg : IsLogConeSystem (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) Fg)
    {D : Type u} [CommRing D] (φ : Localization.Away t →+* D) (hφ : φ.Flat)
    (x : Fin m → D) (Y : Fin a → D) (eD : Fin (Fintype.card ι) → D)
    (hx : ∀ i, x i = φ (algebraMap B (Localization.Away t) (x' i)))
    (hY : ∀ j, Y j = φ (algebraMap B (Localization.Away t) (Y' j)))
    (he : ∀ k, eD k = φ (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))))
    (hker' : (logConeKer x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).comap φ = logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))
    [IsDomain (logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))]
    {R : Type u} [CommRing R] [Algebra (MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t)))) R]
    (θ : R →+* MvPowerSeries (Fin a) (logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
    (φA : ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))) →+* logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))
    (hφA : ∀ b : Localization.Away t, φA (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (φ b))
    (hθ : ∀ f : MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))), θ (algebraMap _ R f) =
      ((MvPolynomial.map φA f : MvPolynomial (Fin a) (logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))) :
        MvPowerSeries (Fin a) (logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))) :
    ∃ Fz : MonicSystem (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))) (Fin m),
      IsLogConeSystem x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) Fz ∧
      (Fg.map (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (Ideal.quotEquivOfEq hker).toRingHom)
          (Sum.elim (fun j => MvPolynomial.X j) (fun _ => 0)))).map (θ.comp (algebraMap _ _)) =
        Fz.map (logConeRestrict x Y eD Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))) := by
  obtain rfl : x = fun i => φ (algebraMap B (Localization.Away t) (x' i)) := funext hx
  obtain rfl : Y = fun j => φ (algebraMap B (Localization.Away t) (Y' j)) := funext hY
  obtain rfl : eD = fun k => φ (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) := funext he
  let _ : Algebra (Localization.Away t) D := φ.toAlgebra
  have _ : Module.Flat (Localization.Away t) D := hφ
  refine ⟨Fg.map (MvPolynomial.map (Ideal.quotientMap _ φ (le_of_eq hker'.symm))),
    genericLogInv1ConeMap_isLogConeSystem (D₁ := Localization.Away t) (D₂ := D) _ _ _ _ _ _ hker' hfin Fg hFg, ?_⟩
  have hψ : ∀ c, φA ((Ideal.quotEquivOfEq hker).toRingHom c) = Ideal.quotientMap _ φ (le_of_eq hker'.symm) c := by
    intro c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact hφA b
  have key : (θ.comp (algebraMap _ R)).comp
      (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (Ideal.quotEquivOfEq hker).toRingHom)
        (Sum.elim (fun j => MvPolynomial.X j) (fun _ => 0))) =
      (logConeRestrict (fun i => φ (algebraMap B (Localization.Away t) (x' i))) (fun j => φ (algebraMap B (Localization.Away t) (Y' j))) (fun k => φ (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k)))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).comp (MvPolynomial.map (Ideal.quotientMap _ φ (le_of_eq hker'.symm))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      rw [hθ, MvPolynomial.map_C, hψ, genericLogInv1AtPointSys_restrict_C]
      rfl
    · intro v
      rcases v with j | j
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inl, MvPolynomial.map_X]
        rw [hθ, MvPolynomial.map_X, genericLogInv1AtPointSys_restrict_inl]
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inr, MvPolynomial.map_X, map_zero,
          genericLogInv1AtPointSys_restrict_inr]
  rw [MonicSystem.map_map, MonicSystem.map_map]
  exact congrArg (fun g => Fg.map g) key

theorem genericLogInv1AtPointSys_coneKer_eq {B : Type u} [CommRing B] (t : B) (P : Ideal B) [P.IsPrime]
    [(P.map (algebraMap B (Localization.Away t))).IsPrime] (z : Ideal B) [z.IsPrime]
    [IsNoetherianRing (Localization.AtPrime z)] (hPz : P ≤ z) (htz : t ∉ z) {ι : Type} [Fintype ι] (e : ι → B)
    {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B) (Ng : ℕ) (nYg : Fin a → ℕ) (nEι : ι → ℕ)
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    (φ : Localization.Away t →+* logCompletion (Localization.AtPrime z))
    (hφc : φ.comp (algebraMap B (Localization.Away t)) =
      (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z)))
    (hφf : φ.Flat) :
    logConeKer (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) =
      (P.map (algebraMap B (Localization.AtPrime z))).map
        (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))) := by
  have hfam : ∀ b : B, algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.AtPrime z) b) = φ (algebraMap B (Localization.Away t) b) :=
    fun b => (RingHom.congr_fun hφc b).symm
  have hx : (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.AtPrime z) (x' i))) = fun i => φ (algebraMap B (Localization.Away t) (x' i)) :=
    funext fun i => hfam (x' i)
  have hY : (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.AtPrime z) (Y' j))) = fun j => φ (algebraMap B (Localization.Away t) (Y' j)) :=
    funext fun j => hfam (Y' j)
  have he : logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)) =
      fun k => φ (algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) :=
    funext fun k => hfam (e ((Fintype.equivFin ι).symm k))
  rw [hx, hY, he]
  let _ : Algebra (Localization.Away t) (logCompletion (Localization.AtPrime z)) := φ.toAlgebra
  have _ : Module.Flat (Localization.Away t) (logCompletion (Localization.AtPrime z)) := hφf
  refine (genericLogInv1ConeKer_map_eq (D₁ := Localization.Away t) (D₂ := logCompletion (Localization.AtPrime z))
    (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j))
    (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg
    (fun k => nEι ((Fintype.equivFin ι).symm k))).trans ?_
  rw [hker, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f => Ideal.map f P) hφc

theorem genericLogInv1AtPointSys_coneKer_comap {B : Type u} [CommRing B] (t : B) (P : Ideal B) [P.IsPrime]
    [(P.map (algebraMap B (Localization.Away t))).IsPrime] (z : Ideal B) [z.IsPrime]
    [IsNoetherianRing (Localization.AtPrime z)] (hPz : P ≤ z) (htz : t ∉ z) {ι : Type} [Fintype ι] (e : ι → B)
    {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B) (Ng : ℕ) (nYg : Fin a → ℕ) (nEι : ι → ℕ)
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    (φ : Localization.Away t →+* logCompletion (Localization.AtPrime z))
    (hφc : φ.comp (algebraMap B (Localization.Away t)) =
      (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z)))
    (hφf : φ.Flat) :
    (logConeKer (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).comap φ = logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) := by
  rw [genericLogInv1AtPointSys_coneKer_eq t P z hPz htz e x' Y' Ng nYg nEι hker φ hφc hφf, hker]
  have : Module.FaithfullyFlat (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hu : IsUnit (algebraMap B (Localization.AtPrime z) t) :=
    IsLocalization.map_units (Localization.AtPrime z) (⟨t, htz⟩ : z.primeCompl)
  have hρ := IsLocalization.Away.lift_comp (S := Localization.Away t) t hu
  have hφρ : φ = (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
      (IsLocalization.Away.lift (S := Localization.Away t) t hu) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [hφc, RingHom.comp_assoc, hρ]
  have hdisj : Disjoint (z.primeCompl : Set B) P :=
    Set.disjoint_left.mpr fun b hb hbP => hb (hPz hbP)
  have hP := IsLocalization.under_map_of_isPrime_disjoint z.primeCompl (Localization.AtPrime z)
    (I := P) inferInstance hdisj
  rw [hφρ, ← Ideal.comap_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]
  rw [← IsLocalization.map_under (Submonoid.powers t) (Localization.Away t)
    ((P.map (algebraMap B (Localization.AtPrime z))).comap (IsLocalization.Away.lift (S := Localization.Away t) t hu))]
  change Ideal.map _ (Ideal.comap (algebraMap B (Localization.Away t)) _) = _
  rw [Ideal.comap_comap, hρ]
  exact congrArg (fun I => Ideal.map (algebraMap B (Localization.Away t)) I) hP

end LargeCharacteristic.Mixed

end
