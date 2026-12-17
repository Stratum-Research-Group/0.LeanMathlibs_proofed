import LargeCharacteristic.Mixed.LogGerm.DropDefs
import LargeCharacteristic.Mixed.LogGerm.ConeDc
import LargeCharacteristic.Mixed.LogGerm.DropBridgeDim
import LargeCharacteristic.Mixed.LogGerm.DropBridgeConeMap

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeDefs

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

abbrev logDropCone : Type u :=
  coneCompletion (logGrRedGrading x Y e N nY nE)

abbrev logDropConeMk : logGrRed x Y e N nY nE →+* logDropCone x Y e N nY nE :=
  algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE)

def logDropConeE (j : Fin s) : logDropCone x Y e N nY nE :=
  logDropConeMk x Y e N nY nE (logGrRedE x Y e N nY nE j)

end DropBridgeDefs

section DropBridgeCone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem logDropBridge_setting (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    IsLogConeSetting (e := e) g p₀ (d + 2) x Y u w N nY nE ∧
      IsDomain (logConeBase x Y e N nY nE) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hNq : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (logEpStar D e g g j : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left, hS.w_eq j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right, hS.ep_eq j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
  have hset : IsLogConeSetting (e := e) g p₀ (d + 2) x Y u w N nY nE :=
    { germ := hS.germ
      preLift := hS.lift.isLogPreLift g hS.germ
      N_pos := hS.N_pos
      nY_pos := fun j => by
        have h := (hS.lift.2.2.1 j).1
        rw [hS.w_eq j] at h
        exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h
      mem := fun i => by
        rw [hweights, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne']
        exact hS.mem.2 i
      allowed := by
        rcases hS.allowed with h | h
        · left
          obtain ⟨j, hj⟩ := Function.ne_iff.1 h
          refine ⟨j, ?_⟩
          have h0 : (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := hS.mem.1 j
          have h0' : (0 : ℚ) ≤ logEpStar D e g g j := by exact_mod_cast h0
          have hpos : 0 < logEpStar D e g g j := lt_of_le_of_ne h0' (Ne.symm hj)
          rw [hS.ep_eq j] at hpos
          exact_mod_cast (div_pos_iff_of_pos_right hNq).1 hpos
        · exact Or.inr h
      lift := hS.lift
      w_eq := hS.w_eq }
  refine ⟨hset, ?_⟩
  obtain ⟨-, κ, hκ, ⟨Φ⟩⟩ := logConeBase_equiv hset.toIsLogConeData
  let _ := hκ
  have : IsDomain (MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) :=
    NoZeroDivisors.to_isDomain _
  exact Function.Injective.isDomain Φ.toRingHom Φ.injective

theorem logDropBridge_isLocalRing (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    IsLocalRing (logDropCone x Y e N nY nE) := by
  obtain ⟨hset, hdom⟩ := logDropBridge_setting hS
  have hdata := (logGrRed_isConeCompletionData hset.toIsLogConeData).1
  have := hS.germ.isNoetherianRing
  have : Nontrivial (logConeBase x Y e N nY nE) := inferInstance
  have : IsLocalRing (logConeBase x Y e N nY nE) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  exact coneCompletion_isLocalRing hdata

theorem logDropBridge_coneMap (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [IsLocalRing (logDropCone x Y e N nY nE)] :
    ∃ π : logDropRing x Y e N nY nE →+* logDropCone x Y e N nY nE,
      Function.Surjective π ∧
      (∀ z : logVertexAlgebra x Y e N nY nE, π (logDropMk x Y e N nY nE z) =
        logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z))) ∧
      RingHom.ker π ≤
        (Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0}).radical := by
  exact dropBridgeConeMap_exists (logDropBridge_setting hS).1.toIsLogConeData hG.isNoetherianRing
    hG.isAdicComplete

theorem logDropBridge_dim_quotient (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)] :
    ringKrullDim (logDropCone x Y e N nY nE ⧸ Ideal.span (Set.range (logDropConeE x Y e N nY nE))) +
      (s : WithBot ℕ∞) = ringKrullDim (logDropCone x Y e N nY nE) := by
  exact logDropBridgeDim_eq (logDropBridge_setting hS).1.toIsLogConeData

theorem logDropBridge_isLogGerm (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)] :
    IsLogGerm (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) p₀ (d + 2) ∧
      ringKrullDim (logDropCone x Y e N nY nE) = ringKrullDim D ∧
      ringChar (ResidueField (logDropCone x Y e N nY nE)) = ringChar (ResidueField D) := by
  classical
  obtain ⟨hset, hdom⟩ := logDropBridge_setting hS
  have hD := hS.germ
  have := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  obtain ⟨hPprime, κ', hκ', ⟨α⟩⟩ := logConeBase_equiv hset.toIsLogConeData
  have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ := hPprime.ne_top
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hPtop
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have : IsDomain (MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    NoZeroDivisors.to_isDomain _
  obtain ⟨hcd, -⟩ := logGrRed_isConeCompletionData hset.toIsLogConeData
  obtain ⟨hloc, hnoeth, hcompl, ψ, hψ, hfin, htf⟩ :=
    coneCompletion_structure (logGrRedGrading x Y e N nY nE) hcd
  obtain ⟨hres, hmax, hposdeg, -, -⟩ :=
    coneCompletion_baseChange (logGrRedGrading x Y e N nY nE) hcd ψ hψ hfin
  have hred := (coneComponent_spec (logGrRedGrading x Y e N nY nE) hcd).2.2.2.2.2.2
  let ι : logConeBase x Y e N nY nE →+* logDropCone x Y e N nY nE :=
    (algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE)).comp
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    have h := congrArg (fun q => q (MvPolynomial.C c)) hψ
    simpa [MvPolynomial.coe_C, ι] using h

  have hmemA : ∀ c : logConeBase x Y e N nY nE,
      c ∈ maximalIdeal (logConeBase x Y e N nY nE) ↔ MvPowerSeries.constantCoeff (α c) = 0 := by
    intro c
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← MulEquiv.isUnit_map α.toMulEquiv,
      MvPowerSeries.isUnit_iff_constantCoeff]
    simp only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, isUnit_iff_ne_zero, not_not]
  let f₀ : κ' →+* ResidueField (logDropCone x Y e N nY nE) :=
    (residue _).comp (ι.comp (α.symm.toRingHom.comp MvPowerSeries.C))
  have hf₀ : Function.Bijective f₀ := by
    refine ⟨f₀.injective, fun z => ?_⟩
    obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := hres z₀
    refine ⟨MvPowerSeries.constantCoeff (α c), ?_⟩
    have h1 : c - α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c))) ∈
        maximalIdeal (logConeBase x Y e N nY nE) := by
      rw [hmemA, map_sub, RingEquiv.apply_symm_apply, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
    have h2 := (hmax _).2 h1
    change residue _ (ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c))))) = residue _ z₀
    refine Ideal.Quotient.eq.2 ?_
    have h3 : z₀ - ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) =
        (z₀ - ι c) + ι (c - α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) := by
      rw [map_sub]
      ring
    have h4 : ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) - z₀ =
        -(z₀ - ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c))))) := by ring
    rw [h4, Ideal.neg_mem_iff, h3]
    exact Ideal.add_mem _ hc h2
  let β : κ' ≃+* ResidueField (logDropCone x Y e N nY nE) := RingEquiv.ofBijective f₀ hf₀
  have hβ : ∀ k, β k = residue _ (ψ (MvPowerSeries.C (α.symm (MvPowerSeries.C k)))) := fun k => by
    rw [hψC]
    rfl
  have hX : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal (logDropCone x Y e N nY nE) := fun v => by
    have h := congrArg (fun q => q (MvPolynomial.X v)) hψ
    simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h]
    exact hposdeg _ _ (hcd.deg_pos v) (hcd.map_X v)
  have hC : ∀ c ∈ maximalIdeal (logConeBase x Y e N nY nE),
      ψ (MvPowerSeries.C c) ∈ maximalIdeal (logDropCone x Y e N nY nE) := fun c hc => by
    rw [hψC]
    exact (hmax c).2 hc
  obtain ⟨hproj, htfv, -⟩ := coneDc_isProjection α β ψ hβ hX hC hfin htf
  have hdimC := unmixed_ringKrullDim hproj htfv
  have hcard : Fintype.card (LogConeVar a nE ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) =
      a + f + s := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hc1 : (Finset.univ.filter fun j => nE j = 0).card = Fintype.card {j : Fin s // ¬ 0 < nE j} := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      simp
    have hc2 := Fintype.card_subtype_compl (fun j : Fin s => 0 < nE j)
    have hc3 := Fintype.card_subtype_le (fun j : Fin s => 0 < nE j)
    rw [Fintype.card_fin] at hc2 hc3
    rw [hc1, hc2]
    omega
  have hdimeq : ringKrullDim (logDropCone x Y e N nY nE) = ringKrullDim D := by
    rw [hdimC, hcard, hS.lift.2.1]

  let g₀ : ResidueField D →+* ResidueField (logDropCone x Y e N nY nE) :=
    Ideal.Quotient.lift (maximalIdeal D)
      ((residue (logDropCone x Y e N nY nE)).comp
        (ι.comp (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))))
      (fun z hz => by
        simp only [RingHom.comp_apply, residue_eq_zero_iff]
        refine (hmax _).2 ?_
        exact (map_maximalIdeal_of_surjective
          (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))
          Ideal.Quotient.mk_surjective) ▸ Ideal.mem_map_of_mem _ hz)
  have hchar : ringChar (ResidueField (logDropCone x Y e N nY nE)) = ringChar (ResidueField D) := by
    have : CharP (ResidueField D) (ringChar (ResidueField D)) := ringChar.charP _
    have : CharP (ResidueField (logDropCone x Y e N nY nE)) (ringChar (ResidueField D)) :=
      (RingHom.charP_iff_charP g₀ _).1 this
    exact ringChar.eq _ _
  have hpA : (((ringChar (ResidueField D) : ℕ) : D) : D) ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
    have hker := logConeKer_eq hset.toIsLogConeData
    unfold logConeKer at hker
    rw [hker]
    rcases hset.allowed with ⟨j, hj⟩ | h0
    · rcases hD.vertical with h0 | ⟨-, hall⟩
      · rw [h0]
        exact Ideal.zero_mem _
      · have hej : e j ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) :=
          Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
        exact (Ideal.span_singleton_le_iff_mem _).2 hej (hall j)
    · rw [h0]
      exact Ideal.zero_mem _
  obtain ⟨n, hn, hDn, -⟩ := hD.equidimensional
  refine ⟨⟨hnoeth, hcompl, hred, ?_, ⟨n, hn, hdimeq.trans hDn, fun Q hQ => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    hdimeq, hchar⟩
  · have : Infinite (ResidueField D) := hD.infinite_residueField
    exact Infinite.of_injective g₀ g₀.injective
  · have hQ' : Q ∈ associatedPrimes (logDropCone x Y e N nY nE) (logDropCone x Y e N nY nE) := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      have hann : Module.annihilator (logDropCone x Y e N nY nE) (logDropCone x Y e N nY nE) = ⊥ := by
        ext r
        simp only [Module.mem_annihilator, smul_eq_mul, Ideal.mem_bot]
        exact ⟨fun h => by simpa using h 1, fun h y => by simp [h]⟩
      rw [hann]
      exact hQ
    rw [unmixed_ringKrullDim_quotient hproj htfv Q hQ', hcard, ← hS.lift.2.1, hDn]
  · rw [hchar]
    exact hD.prime_residueChar
  · rw [hchar]
    exact hD.le_residueChar
  · left
    rw [hchar]
    have h1 : (((ringChar (ResidueField D) : ℕ) : logDropCone x Y e N nY nE)) =
        ι (Ideal.Quotient.mk _ ((ringChar (ResidueField D) : ℕ) : D)) := by
      rw [map_natCast, map_natCast]
    rw [h1, Ideal.Quotient.eq_zero_iff_mem.2 hpA, map_zero]
  · intro j
    by_cases hj : 0 < nE j
    · have h1 : logDropConeE x Y e N nY nE j =
          algebraMap _ (logDropCone x Y e N nY nE)
            (logGrRedConeMap x Y e N nY nE (MvPolynomial.X (Sum.inr ⟨j, hj⟩))) := by
        simp [logDropConeE, logGrRedConeMap, logGrRedE, logConeGen]
      rw [h1]
      exact hposdeg _ _ (hcd.deg_pos _) (hcd.map_X _)
    · have hE : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
        apply Subtype.ext
        rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
        simp only [logVertexE, Laurent.monomial, Function.comp_apply, Algebra.algebraMap_self,
          RingHom.id_apply, Nat.eq_zero_of_not_pos hj, Nat.cast_zero, neg_zero]
        rfl
      have h1 : logDropConeE x Y e N nY nE j = ι (Ideal.Quotient.mk _ (e j)) := by
        simp only [logDropConeE, logGrRedE, hE, ι, RingHom.comp_apply]
        rfl
      rw [h1]
      refine (hmax _).2 ?_
      exact (map_maximalIdeal_of_surjective
        (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))
        Ideal.Quotient.mk_surjective) ▸ Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal j)
  · exact logDropBridge_dim_quotient hS

end DropBridgeCone

end LargeCharacteristic.Mixed

end
