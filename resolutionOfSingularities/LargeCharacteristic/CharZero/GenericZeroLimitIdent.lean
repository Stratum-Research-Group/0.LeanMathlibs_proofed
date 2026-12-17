import LargeCharacteristic.Excellent.GenericParts
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open IsLocalRing

theorem genericZeroLimit_charZero_of_ringHom {k S : Type*} [Field k] [CharZero k] [CommRing S]
    [Nontrivial S] (f : k →+* S) : CharZero S :=
  charZero_of_injective_ringHom f.injective

theorem genericZeroLimit_completion_ident {k O : Type*} [Field k] [CharZero k] [CommRing O]
    [IsLocalRing O] [IsNoetherianRing O] (f : k →+* O) {n : ℕ} (t : Fin n → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (hn : ringKrullDim O = n) :
    ∃ ψ : O →+* MvPowerSeries (Fin n) (ResidueField O), LocalInvariant.IsLocalCompletion ψ ∧
      ∀ i, ψ (t i) = MvPowerSeries.X i := by
  classical
  have := completion_isNoetherianRing O
  have hL := LocalInvariant.isLocalCompletion_adicCompletion O
  have : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal O) O))
      (AdicCompletion (maximalIdeal O) O) := hL.isAdicComplete
  have : CharZero (ResidueField (AdicCompletion (maximalIdeal O) O)) :=
    genericZeroLimit_charZero_of_ringHom
      (((residue (AdicCompletion (maximalIdeal O) O)).comp
        (algebraMap O (AdicCompletion (maximalIdeal O) O))).comp f)
  obtain ⟨ι, hι⟩ := exists_coefficientField (D := AdicCompletion (maximalIdeal O) O)
  have hmD := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hL
  let t' : Fin n → AdicCompletion (maximalIdeal O) O :=
    fun i => algebraMap O (AdicCompletion (maximalIdeal O) O) (t i)
  have hspan' : Ideal.span (Set.range t') = maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    rw [← hmD]
    have h3 := congrArg (Ideal.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) ht
    rw [Ideal.map_span] at h3
    rw [← h3, ← Set.range_comp]
    rfl
  have hnD : ringKrullDim (AdicCompletion (maximalIdeal O) O) = n :=
    (completion_ringKrullDim O).trans hn
  obtain ⟨Φ, hΦC, hΦX, -, -⟩ := Descent.liftProjection_exists_projection ι hι hnD t' Fin.elim0
    (by simpa using hspan') (fun i => i.elim0)
  have hbij := cohen_bijective ι hι hnD t' hspan' Φ hΦC hΦX
  let eΦ := RingEquiv.ofBijective Φ hbij
  have hres : Function.Surjective
      (ResidueField.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
    intro c
    obtain ⟨d, rfl⟩ := residue_surjective c
    obtain ⟨a, ha⟩ := hL.surjective_mod_pow 1 (Ideal.Quotient.mk _ d)
    refine ⟨residue O a, ?_⟩
    rw [ResidueField.map_residue]
    have h1 : algebraMap O (AdicCompletion (maximalIdeal O) O) a - d ∈
        maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
      have := Ideal.Quotient.eq.mp ha
      simpa using this
    exact Ideal.Quotient.eq.mpr h1
  let eκ : ResidueField O ≃+* ResidueField (AdicCompletion (maximalIdeal O) O) :=
    RingEquiv.ofBijective _ ⟨(ResidueField.map _).injective, hres⟩
  let eM : MvPowerSeries (Fin n) (ResidueField (AdicCompletion (maximalIdeal O) O)) ≃+*
      MvPowerSeries (Fin n) (ResidueField O) :=
    RingEquiv.ofRingHom (MvPowerSeries.map eκ.symm.toRingHom) (MvPowerSeries.map eκ.toRingHom)
      (by ext f n; simp) (by ext f n; simp)
  let α := eΦ.symm.trans eM
  refine ⟨α.toRingHom.comp (algebraMap O _),
    Excellent.excGeneric_isLocalCompletion_ringEquiv hL α, fun i => ?_⟩
  have h2 : eΦ.symm (t' i) = MvPowerSeries.X i := by
    rw [RingEquiv.symm_apply_eq]
    exact (hΦX i).symm
  show eM (eΦ.symm (t' i)) = _
  rw [h2]
  simp [eM]

theorem genericZeroLimit_exists_identification (k : Type*) [Field k] [CharZero k] {R : Type u}
    [CommRing R] [Algebra k R] [IsRegularRing R] (y : Ideal R) [y.IsPrime] {h : ℕ}
    (z : Fin h → R) (hyz : y = Ideal.span (Set.range z)) (hh : y.height = h)
    (hC : IsRegularRing (R ⧸ y)) (x : Ideal R) [x.IsPrime] (hyx : y ≤ x) :
    ∃ (e : ℕ) (ψ : Localization.AtPrime x →+* MvPowerSeries (Fin h ⊕ Fin e) x.ResidueField),
      LocalInvariant.IsLocalCompletion ψ ∧
      (∀ j, ψ (algebraMap R (Localization.AtPrime x) (z j)) = MvPowerSeries.X (Sum.inl j)) ∧
      ringKrullDim (Localization.AtPrime x) = ((h + e : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨e, u, hspan, hdim⟩ := Excellent.excGeneric_rsp y z hyz hh hC x hyx
  let f : Fin h ⊕ Fin e → Localization.AtPrime x :=
    Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u
  have hspan' : Ideal.span (Set.range (f ∘ finSumFinEquiv.symm)) =
      maximalIdeal (Localization.AtPrime x) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hspan
  obtain ⟨ψ0, hψ0, hψ0X⟩ := genericZeroLimit_completion_ident
    ((algebraMap R (Localization.AtPrime x)).comp (algebraMap k R)) (f ∘ finSumFinEquiv.symm)
    hspan' hdim
  let α := (MvPowerSeries.renameEquiv (IsLocalRing.ResidueField (Localization.AtPrime x))
    (finSumFinEquiv.symm : Fin (h + e) ≃ Fin h ⊕ Fin e)).toRingEquiv
  refine ⟨e, α.toRingHom.comp ψ0, Excellent.excGeneric_isLocalCompletion_ringEquiv hψ0 α,
    fun j => ?_, hdim⟩
  have h1 : ψ0 (algebraMap R (Localization.AtPrime x) (z j)) =
      MvPowerSeries.X (finSumFinEquiv (Sum.inl j)) := by
    have := hψ0X (finSumFinEquiv (Sum.inl j))
    simpa [f] using this
  simp only [RingHom.comp_apply, h1]
  show MvPowerSeries.renameEquiv _ _ _ = _
  simp [MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_X]

theorem genericZeroLimit_identification_at (k : Type*) [Field k] [CharZero k] {R : Type u}
    [CommRing R] [Algebra k R] [IsNoetherianRing R] (y : Ideal R) [y.IsPrime] {h : ℕ}
    (z : Fin h → R) (hyz : y = Ideal.span (Set.range z)) (hh : y.height = h) :
    ∃ ψ : Localization.AtPrime y →+* MvPowerSeries (Fin h) y.ResidueField,
      LocalInvariant.IsLocalCompletion ψ ∧
      ∀ j, ψ (algebraMap R (Localization.AtPrime y) (z j)) = MvPowerSeries.X j := by
  have hspan : Ideal.span (Set.range fun j => algebraMap R (Localization.AtPrime y) (z j)) =
      maximalIdeal (Localization.AtPrime y) := by
    have h1 : Ideal.map (algebraMap R (Localization.AtPrime y)) (Ideal.span (Set.range z)) =
        maximalIdeal (Localization.AtPrime y) := by
      rw [← hyz]
      exact IsLocalization.AtPrime.map_eq_maximalIdeal y (Localization.AtPrime y)
    rw [Ideal.map_span, ← Set.range_comp] at h1
    exact h1
  have hdim : ringKrullDim (Localization.AtPrime y) = (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y), hh]
    rfl
  exact genericZeroLimit_completion_ident
    ((algebraMap R (Localization.AtPrime y)).comp (algebraMap k R)) _ hspan hdim

end LargeCharacteristic.CharZero

end
