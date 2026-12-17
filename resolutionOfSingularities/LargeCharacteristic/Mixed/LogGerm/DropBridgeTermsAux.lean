import Mathlib
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Cohen

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logDropBridgeAux_point {R E : Type*} [CommRing R] [IsDomain R] [CommRing E] [Algebra R E]
    [Module.Finite R E] (νK : RealValuation (FractionRing R))
    (W : RealValuation (AlgebraicClosure (FractionRing R)))
    (hW : ∀ z, W (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) z) = νK z)
    (h0 : ∀ r : R, 0 ≤ νK (algebraMap R (FractionRing R) r)) (g : GeometricPoint R E) :
    (W.comap g.toRingHom).supp ∈ minimalPrimes E ∧ ∀ h : E, 0 ≤ W (g h) := by
  classical
  have hsupp : (W.comap g.toRingHom).supp = RingHom.ker g.toRingHom := by
    ext h
    rw [AddValuation.mem_supp_iff, RingHom.mem_ker]
    exact AddValuation.top_iff W
  have hint : Algebra.IsIntegral R E := Algebra.IsIntegral.of_finite R E
  refine ⟨?_, fun h => ?_⟩
  · rw [hsupp]
    have hprime : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime _
    refine ⟨⟨hprime, bot_le⟩, fun Q hQ hle => ?_⟩
    by_contra hne
    have hlt : Q < RingHom.ker g.toRingHom := lt_of_le_of_ne hle (fun h => hne (h ▸ le_rfl))
    haveI := hQ.1
    have h1 := Ideal.IsIntegral.comap_lt_comap (R := R) hlt
    have h2 : Ideal.under R (RingHom.ker g.toRingHom) = ⊥ := by
      rw [eq_bot_iff]
      intro r hr
      rw [Ideal.mem_under, RingHom.mem_ker] at hr
      rw [Ideal.mem_bot]
      have h3 : algebraMap R (AlgebraicClosure (FractionRing R)) r = 0 := by
        rw [← hr]
        exact (g.commutes r).symm
      rw [IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R))] at h3
      have h4 := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective
        (h3.trans (map_zero _).symm)
      exact IsFractionRing.injective R (FractionRing R) (h4.trans (map_zero _).symm)
    rw [h2] at h1
    exact not_lt_bot h1
  · obtain ⟨P, hPm, hP⟩ := hint.isIntegral h
    have hPK : (P.map (algebraMap R (FractionRing R))).Monic := hPm.map _
    have hPnn := (weakNewton_roots_ge_iff νK W hW hPK (IsAlgClosed.splits _) 0).2 (fun l _ => by
      rw [Polynomial.coeff_map]
      simpa using h0 _)
    have h1 : Polynomial.aeval (g h) P = 0 := by
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hP, map_zero]
    have hmem : g h ∈ ((P.map (algebraMap R (FractionRing R))).map
        (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).roots := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.mem_roots
        ((hPm.map _).ne_zero), Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h1
    simpa using hPnn _ hmem

theorem logDropBridgeAux_cohen {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ∃ (κ : Type u) (_ : Field κ)
      (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE),
      (∀ k, Φ (MvPowerSeries.X (Sum.inl k)) = Ideal.Quotient.mk _ (u k)) ∧
      ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1) := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have hker : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := logConeKer_eq hS
  obtain ⟨hPprime', -⟩ := logConeBase_equiv hS
  have hPprime : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hPprime'
  obtain ⟨-, -, hdimA⟩ := logConeNc_data_centre hS
  have hPtop := hPprime.ne_top
  haveI : Nontrivial (logConeBase x Y e N nY nE) := Ideal.Quotient.nontrivial_iff.mpr hPtop
  haveI : IsLocalRing (logConeBase x Y e N nY nE) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing (logConeBase x Y e N nY nE) := Ideal.Quotient.isNoetherianRing _
  haveI : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have hpp : (ringChar (ResidueField D)).Prime := hD.prime_residueChar
  haveI : Fact (ringChar (ResidueField D)).Prime := ⟨hpp⟩
  have hpP : ((ringChar (ResidueField D) : ℕ) : D) ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
    rw [hker]
    rcases hS.allowed with ⟨j, hj⟩ | h0
    · rcases hD.vertical with h0 | ⟨-, hv⟩
      · rw [h0]; exact zero_mem _
      · have hej : e j ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) :=
          Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
        exact (Ideal.span_singleton_le_iff_mem _).2 hej (hv j)
    · rw [h0]; exact zero_mem _
  have hpA : ((ringChar (ResidueField D) : ℕ) : logConeBase x Y e N nY nE) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  haveI : CharP (logConeBase x Y e N nY nE) (ringChar (ResidueField D)) :=
    (CharP.charP_iff_prime_eq_zero hpp).2 hpA
  haveI : CharP (ResidueField (logConeBase x Y e N nY nE)) (ringChar (ResidueField D)) :=
    (CharP.charP_iff_prime_eq_zero hpp).2 (by rw [← map_natCast (residue _), hpA, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := ringChar (ResidueField D))
    (D := logConeBase x Y e N nY nE)
  let ρ := Fintype.equivFin (Fin f ⊕ {j : Fin s // nE j = 0})
  let t : Fin (Fintype.card (Fin f ⊕ {j : Fin s // nE j = 0})) → logConeBase x Y e N nY nE :=
    fun i => Sum.elim (fun k => Ideal.Quotient.mk _ (u k)) (fun j => Ideal.Quotient.mk _ (e j.1))
      (ρ.symm i)
  have hmk0 : ∀ z ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j},
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) z = 0 := by
    intro z hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hker]
    exact Ideal.subset_span hz
  have ht : Ideal.span (Set.range t) = maximalIdeal (logConeBase x Y e N nY nE) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective,
      ← hS.preLift.1, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rcases h : ρ.symm i with k | j
      · simp only [t, h, Sum.elim_inl]
        exact Ideal.subset_span ⟨u k, Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩
      · simp only [t, h, Sum.elim_inr]
        exact Ideal.subset_span ⟨e j.1, Or.inr ⟨j.1, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((hz | hz) | ⟨k, rfl⟩) | ⟨j, rfl⟩
      · rw [hmk0 z (Or.inl (Or.inl hz))]; exact zero_mem _
      · rw [hmk0 z (Or.inl (Or.inr hz))]; exact zero_mem _
      · refine Ideal.subset_span ⟨ρ (Sum.inl k), ?_⟩
        simp [t]
      · by_cases hj : 0 < nE j
        · rw [hmk0 _ (Or.inr ⟨j, hj, rfl⟩)]; exact zero_mem _
        · refine Ideal.subset_span ⟨ρ (Sum.inr ⟨j, by omega⟩), ?_⟩
          simp [t]
  have hn : ringKrullDim (logConeBase x Y e N nY nE) =
      (Fintype.card (Fin f ⊕ {j : Fin s // nE j = 0}) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hker)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
    exact h1.trans hdimA
  obtain ⟨Φ0, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι
    (maximalIdeal (logConeBase x Y e N nY nE)) t (fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hbij := cohen_bijective ι hι hn t ht Φ0 hΦC hΦX
  refine ⟨ResidueField (logConeBase x Y e N nY nE), inferInstance,
    (MvPowerSeries.renameEquiv _ ρ).toRingEquiv.trans (RingEquiv.ofBijective Φ0 hbij),
    fun k => ?_, fun j => ?_⟩
  · show Φ0 (MvPowerSeries.renameEquiv _ ρ (MvPowerSeries.X (Sum.inl k))) = _
    simp [hΦX, t]
  · show Φ0 (MvPowerSeries.renameEquiv _ ρ (MvPowerSeries.X (Sum.inr j))) = _
    simp [hΦX, t]

end LargeCharacteristic.Mixed
