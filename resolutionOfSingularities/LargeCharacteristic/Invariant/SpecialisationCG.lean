import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Invariant.SepParamCore

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

def specZMap (z : MvPowerSeries σ k) (hz : constantCoeff z = 0) :
    PowerSeries k →+* MvPowerSeries σ k :=
  (PowerSeries.substAlgHom (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero hz)).toRingHom

private theorem specCG_specZMap_C (z : MvPowerSeries σ k) (hz : constantCoeff z = 0) (c : k) :
    specZMap z hz (PowerSeries.C c) = C c := by
  have := (PowerSeries.substAlgHom (R := k) (PowerSeries.HasSubst.of_constantCoeff_zero hz)).commutes c
  simpa [specZMap, MvPowerSeries.algebraMap_apply] using this

private theorem specCG_specZMap_X (z : MvPowerSeries σ k) (hz : constantCoeff z = 0) :
    specZMap z hz PowerSeries.X = z := by
  exact PowerSeries.substAlgHom_X _

private theorem specCG_eval_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (P : Polynomial R) (f : R →+* S) (g : S →+* T) (x : S) :
    g ((P.map f).eval x) = (P.map (g.comp f)).eval (g x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem specCG_exists {p : ℕ} [Fact p.Prime] [CharP k p] (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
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
  have : CharP (MvPowerSeries σ k ⧸ q) p :=
    charP_of_injective_algebraMap (algebraMap k (MvPowerSeries σ k ⧸ q)).injective p
  have : CharP (MvPowerSeries σ k) p :=
    charP_of_injective_algebraMap (algebraMap k (MvPowerSeries σ k)).injective p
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
      IsLocalRing.residue _ (Ideal.Quotient.mk q x) = IsLocalRing.residue _ (Ideal.Quotient.mk q y) := by
    intro x y h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmC]
    exact h
  let j₀ : k →+* MvPowerSeries σ k ⧸ q := (Ideal.Quotient.mk q).comp C
  have hj₀ : Function.Bijective fun c => IsLocalRing.residue _ (j₀ c) := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · simp only [j₀, RingHom.comp_apply] at hab
      rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmC, hmV,
        ← map_sub, constantCoeff_C] at hab
      exact sub_eq_zero.1 hab
    · obtain ⟨y', rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y'
      refine ⟨constantCoeff f, hres _ _ ?_⟩
      rw [hmV, map_sub, constantCoeff_C, sub_self]
  obtain ⟨Φ₀, hΦ₀res, hΦ₀X, hΦ₀X0, hG⟩ := sepCore_exists (p := p) hq j₀ hj₀
  obtain ⟨hfin₀, hinj₀⟩ := sepFinite_finite_injective hq Φ₀
    (by simpa only [hΦ₀res] using hj₀) hΦ₀X hΦ₀X0

  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) k
  let vl : B → MvPowerSeries σ k := fun b => (Ideal.Quotient.mk_surjective (Φ₀ (PowerSeries.C b))).choose
  have hvl : ∀ b, Ideal.Quotient.mk q (vl b) = Φ₀ (PowerSeries.C b) := fun b =>
    (Ideal.Quotient.mk_surjective (Φ₀ (PowerSeries.C b))).choose_spec
  have hvlm : ∀ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k)) (vl b) =
      ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k))).comp C) (b : k) := by
    intro b
    rw [RingHom.comp_apply, Ideal.Quotient.eq, ← hmC, map_sub, hvl,
      ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, hΦ₀res]
    rfl
  obtain ⟨i₀, ⟨hi₀m, hi₀b⟩, -⟩ := hB.existsUnique_lift (IsLocalRing.maximalIdeal (MvPowerSeries σ k))
    ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k))).comp C) vl hvlm
  have hi₀sub : ∀ c, i₀ c - C c ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := fun c => by
    rw [← Ideal.Quotient.eq, ← RingHom.comp_apply _ i₀, hi₀m, RingHom.comp_apply]
  have hi₀cc : ∀ c, constantCoeff (i₀ c) = c := fun c => by
    have := (hmV _).1 (hi₀sub c)
    rwa [map_sub, constantCoeff_C, sub_eq_zero] at this
  have hi₀q : (Ideal.Quotient.mk q).comp i₀ = Φ₀.comp PowerSeries.C := by
    refine eq_of_residue_comp_eq hB (RingHom.ext fun c => ?_) (fun b => ?_)
    · simp only [RingHom.comp_apply]
      rw [hΦ₀res, hres _ _ (hi₀sub c)]
      rfl
    · simp only [RingHom.comp_apply, hi₀b, hvl]

  obtain ⟨α₀, ⟨hα₀C, hα₀X, hα₀m⟩, -⟩ := substitution_existsUnique (σ := σ) i₀
    (IsLocalRing.maximalIdeal (MvPowerSeries σ k)) X
    (fun s => (hmV _).2 (constantCoeff_X s))
  have hα₀bij : Function.Bijective α₀ := by
    refine substitution_bijective_of_linearIndependent α₀ (fun g hg => ?_) ?_ ?_
    · have h1 := hα₀m 1
      rw [pow_one, pow_one, seriesMaximalIdeal_eq] at h1
      rw [seriesMaximalIdeal_eq] at hg ⊢
      exact h1 (Ideal.mem_map_of_mem _ hg)
    · have : (fun c : k => constantCoeff (α₀ (C c))) = id := funext fun c => by
        rw [← RingHom.comp_apply α₀ C, hα₀C, hi₀cc, id]
      rw [this]
      exact Function.bijective_id
    · have : (fun s => linearPart (α₀ (X s))) = fun s => Pi.single s (1 : k) := funext fun s => by
        rw [hα₀X, linearPart_X]
      rw [this]
      exact (Pi.basisFun k σ).linearIndependent
  let α : MvPowerSeries σ k ≃+* MvPowerSeries σ k := RingEquiv.ofBijective α₀ hα₀bij
  have hαC : ∀ c, α (C c) = i₀ c := fun c => by
    show α₀ (C c) = i₀ c
    rw [← RingHom.comp_apply α₀ C, hα₀C]
  have hαX : ∀ s, α (X s) = X s := fun s => hα₀X s

  obtain ⟨zt, hzt⟩ := Ideal.Quotient.mk_surjective (Φ₀ PowerSeries.X)
  have hztm : zt ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := (hmC zt).1 (hzt ▸ hΦ₀X)
  have hz : constantCoeff (α.symm zt) = 0 := by
    rw [← hmV]
    by_contra h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h
    have := h.map α
    rw [RingEquiv.apply_symm_apply] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 hztm this
  refine ⟨α, α.symm zt, hz, ?_⟩
  set q₁ := q.comap α.toRingHom with hq₁
  have hqq : q = q₁.map (α : MvPowerSeries σ k →+* MvPowerSeries σ k) := by
    rw [hq₁]
    exact (Ideal.map_comap_of_surjective _ α.surjective q).symm
  let αb : MvPowerSeries σ k ⧸ q₁ ≃+* MvPowerSeries σ k ⧸ q := Ideal.quotientEquiv q₁ q α hqq
  have hαb : ∀ x, αb (Ideal.Quotient.mk q₁ x) = Ideal.Quotient.mk q (α x) := fun x => rfl
  have hcomp : (αb : _ →+* _).comp ((Ideal.Quotient.mk q₁).comp (specZMap (α.symm zt) hz)) = Φ₀ := by
    symm
    refine sepFinite_ext (fun c => Eq.symm ?_) (Eq.symm ?_) hΦ₀X
    · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, specCG_specZMap_C, hαb, hαC]
      rw [← RingHom.comp_apply (Ideal.Quotient.mk q) i₀, hi₀q, RingHom.comp_apply]
    · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, specCG_specZMap_X, hαb,
        RingEquiv.apply_symm_apply, hzt]
  have hΦ₁ : (Ideal.Quotient.mk q₁).comp (specZMap (α.symm zt) hz) =
      (αb.symm : _ →+* _).comp Φ₀ := by
    rw [← hcomp, ← RingHom.comp_assoc]
    ext x
    simp
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [hΦ₁]
    exact αb.symm.injective.comp hinj₀
  · rw [hΦ₁]
    exact (RingHom.Finite.of_surjective _ αb.symm.surjective).comp hfin₀
  · obtain ⟨G, hGm, hG0, hG1⟩ := hG (Ideal.Quotient.mk q (α (X s)))
    refine ⟨G, hGm, ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply αb.injective
      rw [map_zero, ← RingEquiv.coe_toRingHom, ← RingHom.comp_apply, specCG_eval_map, RingHom.comp_assoc, hcomp]
      rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hαb]
      exact hG0
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      intro h
      apply hG1
      have h' := congrArg αb h
      rw [map_zero, ← RingEquiv.coe_toRingHom, ← RingHom.comp_apply, specCG_eval_map, RingHom.comp_assoc, hcomp] at h'
      rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hαb] at h'
      exact h'

end LargeCharacteristic
