import LargeCharacteristic.Invariant.SpecialisationCG

noncomputable section

universe u

open MvPowerSeries

namespace LargeCharacteristic.CharZero

variable {σ k : Type*} [Fintype σ] [Field k] [CharZero k]

private theorem specCGZero_specZMap_C (z : MvPowerSeries σ k) (hz : constantCoeff z = 0) (c : k) :
    specZMap z hz (PowerSeries.C c) = C c := by
  have := (PowerSeries.substAlgHom (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero hz)).commutes c
  simpa [specZMap, MvPowerSeries.algebraMap_apply] using this

private theorem specCGZero_specZMap_X (z : MvPowerSeries σ k) (hz : constantCoeff z = 0) :
    specZMap z hz PowerSeries.X = z := by
  exact PowerSeries.substAlgHom_X _

private theorem specCGZero_eval_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (P : Polynomial R) (f : R →+* S) (g : S →+* T) (x : S) :
    g ((P.map f).eval x) = (P.map (g.comp f)).eval (g x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem specCG_exists (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) :
    ∃ (α : MvPowerSeries σ k ≃+* MvPowerSeries σ k) (z : MvPowerSeries σ k)
      (hz : constantCoeff z = 0),
      Function.Injective ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)) ∧
      ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)).Finite ∧
      ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
        (G.map (specZMap z hz)).eval (X s) ∈ q.comap α.toRingHom ∧
        (G.derivative.map (specZMap z hz)).eval (X s) ∉ q.comap α.toRingHom := by
  classical
  have hqtop : q ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
  have := sepFinite_quotient_isLocalRing q hqtop
  have := sepFinite_quotient_isAdicComplete q hqtop
  have hmC : ∀ x, Ideal.Quotient.mk q x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ q) ↔
      x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hu : IsUnit x := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
        exact hx
      exact (IsLocalRing.mem_maximalIdeal _).1 h (hu.map _)
    · intro h
      rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk q)
        Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ h
  have hmV : ∀ x : MvPowerSeries σ k, x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ↔
      constantCoeff x = 0 := fun x => by
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
  have hres : ∀ x y : MvPowerSeries σ k, x - y ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) →
      IsLocalRing.residue _ (Ideal.Quotient.mk q x) =
        IsLocalRing.residue _ (Ideal.Quotient.mk q y) := by
    intro x y h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmC]
    exact h
  have hj₀ : Function.Bijective fun c => IsLocalRing.residue _ (Ideal.Quotient.mk q (C c)) := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · simp only at hab
      rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmC, hmV,
        ← map_sub, constantCoeff_C] at hab
      exact sub_eq_zero.1 hab
    · obtain ⟨y', rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y'
      refine ⟨constantCoeff f, hres _ _ ?_⟩
      rw [hmV, map_sub, constantCoeff_C, sub_self]

  have hex : ∃ z : MvPowerSeries σ k, constantCoeff z = 0 ∧ z ∉ q := by
    by_contra h
    push Not at h
    have hle : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ≤ q := fun x hx => h x ((hmV x).1 hx)
    have hqm : q = IsLocalRing.maximalIdeal _ := le_antisymm (IsLocalRing.le_maximalIdeal hqtop) hle
    have : q.IsMaximal := hqm ▸ IsLocalRing.maximalIdeal.isMaximal _
    let := Ideal.Quotient.field q
    rw [ringKrullDim_eq_zero_of_field] at hq
    exact zero_ne_one hq
  obtain ⟨z, hz, hzq⟩ := hex
  refine ⟨RingEquiv.refl _, z, hz, ?_⟩
  have hcq : q.comap (RingEquiv.refl (MvPowerSeries σ k)).toRingHom = q := by
    ext x
    rfl
  rw [hcq]
  set Φ := (Ideal.Quotient.mk q).comp (specZMap z hz) with hΦ
  have hΦC : ∀ c, Φ (PowerSeries.C c) = Ideal.Quotient.mk q (C c) := fun c => by
    rw [hΦ, RingHom.comp_apply, specCGZero_specZMap_C]
  have hΦX : Φ PowerSeries.X = Ideal.Quotient.mk q z := by
    rw [hΦ, RingHom.comp_apply, specCGZero_specZMap_X]
  obtain ⟨hfin, hinj⟩ := sepFinite_finite_injective hq Φ (by simpa only [hΦC] using hj₀)
    (by rw [hΦX, hmC, hmV]; exact hz)
    (by rw [hΦX]; exact fun h => hzq (Ideal.Quotient.eq_zero_iff_mem.1 h))
  refine ⟨hinj, hfin, fun s => ?_⟩
  let _ : Algebra (PowerSeries k) (MvPowerSeries σ k ⧸ q) := Φ.toAlgebra
  have : Module.Finite (PowerSeries k) (MvPowerSeries σ k ⧸ q) := hfin
  have : Module.IsTorsionFree (PowerSeries k) (MvPowerSeries σ k ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : CharZero (PowerSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (PowerSeries k)).injective
  set y := Ideal.Quotient.mk q (X s : MvPowerSeries σ k) with hy
  have hint : IsIntegral (PowerSeries k) y := Algebra.IsIntegral.isIntegral y
  have haeval : ∀ P : Polynomial (PowerSeries k),
      Ideal.Quotient.mk q ((P.map (specZMap z hz)).eval (X s)) = Polynomial.aeval y P := by
    intro P
    rw [specCGZero_eval_map, Polynomial.aeval_def, Polynomial.eval_map]
    rfl
  refine ⟨minpoly (PowerSeries k) y, minpoly.monic hint, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, haeval]
    exact minpoly.aeval _ _
  · rw [← Ideal.Quotient.eq_zero_iff_mem, haeval]
    intro h
    have hdvd := minpoly.isIntegrallyClosed_dvd hint h
    have hpos : (minpoly (PowerSeries k) y).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
    have hne : (minpoly (PowerSeries k) y).derivative ≠ 0 := Polynomial.derivative_ne_zero.2 hpos
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd hne)
      (not_le.2 (Polynomial.natDegree_derivative_lt hpos))

end LargeCharacteristic.CharZero

end
