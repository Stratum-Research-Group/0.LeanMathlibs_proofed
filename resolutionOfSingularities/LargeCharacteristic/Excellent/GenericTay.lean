import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.MonicSystem
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.Ultraproduct
import LargeCharacteristic.Excellent.GenericTayAux
import LargeCharacteristic.Excellent.GenericTayDer
import LargeCharacteristic.Excellent.GenericTayIdent
import LargeCharacteristic.Invariant.TayInvariance
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.GenericityTay
import LargeCharacteristic.PowerSeriesComplete

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

namespace Excellent

open MvPowerSeries

theorem genericTay_constantCoeff_tay {p : ℕ} {k k' β σ : Type*} [Field k] [Field k'] {h : ℕ}
    {j : k →+* k'} {b : β → k} {s : Set β}
    {θ : MvPowerSeries (Fin h) k →+* MvPowerSeries (Fin h ⊕ (s ⊕ σ)) k'} (hθ : IsTayMap p j b s θ)
    (f : MvPowerSeries (Fin h) k) : constantCoeff (θ f) = j (constantCoeff f) := by
  obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
  have hm : f - C (constantCoeff f) ∈ Ideal.span (Set.range (X : Fin h → MvPowerSeries (Fin h) k)) := by
    rw [← PowerSeriesComplete.maximalIdeal_eq_span, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, map_sub,
      constantCoeff_C, sub_self]
  have hθm := genericTay_map_mem_span θ (X : Fin h → MvPowerSeries (Fin h) k) (fun m => X (Sum.inl m)) hθ.apply_X hm
  have hle : Ideal.span (Set.range fun m : Fin h => (X (Sum.inl m) : MvPowerSeries (Fin h ⊕ (s ⊕ σ)) k')) ≤
      RingHom.ker constantCoeff := by
    rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact constantCoeff_X _
  have h0 : constantCoeff (θ (f - C (constantCoeff f))) = 0 := hle hθm
  have e1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e1]
  rw [map_add, map_add, h0, add_zero, hθC, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hT.constantCoeff_apply]

theorem excGeneric_exists_tay {p N : ℕ} [Fact p.Prime] [NeZero N] {R : Type u} [CommRing R]
    [CharP R p] [IsRegularRing R] (hR : IsExcellentRing R) {ι : Type*} [Finite ι]
    (y : Ideal R) [y.IsPrime] {h : ℕ} (z : Fin h → R) (hyz : y = Ideal.span (Set.range z))
    (hh : y.height = h) (hC : IsRegularRing (R ⧸ y)) (hinf : Infinite y.ResidueField)
    (F : MonicSystem R ι) (g : Gauge N) (hg : g.Good p)
    {I : Type u} (U : Ultrafilter I) (x : I → PrimeSpectrum R) (hyx : ∀ i, y ≤ (x i).asIdeal)
    (hU : ∀ a : R, a ∉ y → ∀ᶠ i in (U : Filter I), a ∉ (x i).asIdeal)
    {e₀ : ℕ} (hN : h + e₀ + 1 ≤ N)
    (ψ : ∀ i, Localization.AtPrime (x i).asIdeal →+*
      MvPowerSeries (Fin h ⊕ Fin e₀) (x i).asIdeal.ResidueField)
    (hψ : ∀ᶠ i in (U : Filter I), LocalInvariant.IsLocalCompletion (ψ i) ∧
      ∀ j, ψ i (algebraMap R (Localization.AtPrime (x i).asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j))
    (Φ : (∀ i, MvPowerSeries (Fin h ⊕ Fin e₀) (x i).asIdeal.ResidueField) →+*
      MvPowerSeries (Fin h ⊕ Fin e₀) (Ultraproduct U fun i => (x i).asIdeal.ResidueField))
    (hΦ : ∀ (f : ∀ i, MvPowerSeries (Fin h ⊕ Fin e₀) (x i).asIdeal.ResidueField)
      (n : Fin h ⊕ Fin e₀ →₀ ℕ), MvPowerSeries.coeff n (Φ f) =
        Ultraproduct.mk U (fun i => (x i).asIdeal.ResidueField) fun i => MvPowerSeries.coeff n (f i)) :
    ∃ (n : ℕ) (ψy : Localization.AtPrime y →+* MvPowerSeries (Fin n) y.ResidueField),
      LocalInvariant.IsLocalCompletion ψy ∧
      (F.map (ψy.comp (algebraMap R (Localization.AtPrime y)))).inv g ≤
        (F.map (Φ.comp (RingHom.pi fun i =>
          (ψ i).comp (algebraMap R (Localization.AtPrime (x i).asIdeal))))).inv g := by
  classical
  have hp := (Fact.out : p.Prime)
  have hKp : CharP y.ResidueField p := PBasis.charP_residueField y
  set Th : R →+* MvPowerSeries (Fin h ⊕ Fin e₀) (Ultraproduct U fun i => (x i).asIdeal.ResidueField) :=
    Φ.comp (RingHom.pi fun i => (ψ i).comp (algebraMap R (Localization.AtPrime (x i).asIdeal)))
    with hThdef
  have hTh : ∀ r n, coeff n (Th r) = Ultraproduct.mk U (fun i => (x i).asIdeal.ResidueField)
      fun i => coeff n (ψ i (algebraMap R _ r)) := fun r n => hΦ _ n
  have hThz : ∀ m, Th (z m) = X (Sum.inl m) := fun m =>
    genericTay_th_X hTh (hψ.mono fun i hi => hi.2 m)
  have hunit : ∀ a, a ∉ y → constantCoeff (Th a) ≠ 0 := fun a ha =>
    genericTay_th_constantCoeff_ne_zero hTh (hU a ha)
  have hzero : ∀ a ∈ y, constantCoeff (Th a) = 0 := by
    intro a ha
    rw [hyz] at ha
    have hm := genericTay_map_mem_span Th z (fun m => X (Sum.inl m)) hThz ha
    have hle : Ideal.span (Set.range fun m : Fin h =>
        (X (Sum.inl m) : MvPowerSeries (Fin h ⊕ Fin e₀) (Ultraproduct U fun i => (x i).asIdeal.ResidueField))) ≤
        RingHom.ker constantCoeff := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact constantCoeff_X _
    exact hle hm
  obtain ⟨ThL, j, hThL, hj⟩ := genericTay_exists_residueHom y Th hunit hzero
  have hThLa : ∀ r, ThL (algebraMap R _ r) = Th r := fun r => RingHom.congr_fun hThL r
  have hkp : CharP (Ultraproduct U fun i => (x i).asIdeal.ResidueField) p :=
    charP_of_injective_ringHom j.injective p
  have hres : ∀ r : R, algebraMap R y.ResidueField r =
      IsLocalRing.residue (Localization.AtPrime y) (algebraMap R (Localization.AtPrime y) r) := fun r =>
    IsScalarTower.algebraMap_apply R (Localization.AtPrime y) y.ResidueField r
  obtain ⟨B, hB⟩ := genericTay_exists_pBasis (p := p) y
  obtain ⟨ψy, hψyc, hψyz, hψyB, hψycc⟩ := excGenericTay_exists_identification hR y z hyz hh hC B hB

  have ha0 : ∀ r : B, constantCoeff (Th r) = j (algebraMap R y.ResidueField r) := fun r => by
    rw [← hThLa, ← hj, hres]

  have hder : ∀ T : Finset B, ∃ L : T → (MvPowerSeries (Fin h ⊕ Fin e₀)
      (Ultraproduct U fun i => (x i).asIdeal.ResidueField) →+ _),
      (∀ t f g, L t (f * g) = constantCoeff f * L t g + constantCoeff g * L t f) ∧
      (∀ t m, L t (X (Sum.inl m)) = 0) ∧ ∀ t t' : T, L t (Th (t' : B)) = if t' = t then 1 else 0 := by
    intro T
    have hind : IsPIndependent p fun t : T => algebraMap R y.ResidueField ((t : B) : R) :=
      PBasis.isPIndependent_comp_injective hp.pos hB.isPIndependent
        (f := fun t : T => (t : B)) Subtype.val_injective
    obtain ⟨a, hay, ha⟩ := excGenericTay_derivations hR y z hyz hC
      (fun t : T => ((t : B) : R)) hind
    let Cd : I → Prop := fun i => a ∉ (x i).asIdeal ∧ (LocalInvariant.IsLocalCompletion (ψ i) ∧
      ∀ j, ψ i (algebraMap R (Localization.AtPrime (x i).asIdeal) (z j)) = X (Sum.inl j))
    have hCd : ∀ᶠ i in (U : Filter I), Cd i := (hU a hay).and hψ
    let Lf : ∀ i, T → (MvPowerSeries (Fin h ⊕ Fin e₀) (x i).asIdeal.ResidueField →+
        (x i).asIdeal.ResidueField) := fun i =>
      if hc : Cd i then (ha (x i).asIdeal (hyx i) hc.1 (ψ i) hc.2.1 hc.2.2).choose else fun _ => 0
    have hLf : ∀ i (hc : Cd i), Lf i = (ha (x i).asIdeal (hyx i) hc.1 (ψ i) hc.2.1 hc.2.2).choose :=
      fun i hc => dif_pos hc
    obtain ⟨L', hL'1, hL'2⟩ := genericTay_glue Lf (hCd.mono fun i hc => by
      rw [hLf i hc]
      exact (ha (x i).asIdeal (hyx i) hc.1 (ψ i) hc.2.1 hc.2.2).choose_spec.1)
    refine ⟨L', hL'1, fun t m => ?_, fun t t' => ?_⟩
    · rw [← hThz m, hL'2 t (fun i => ψ i (algebraMap R _ (z m))) _ (hTh (z m)), ← map_zero
        (Ultraproduct.mk U fun i => (x i).asIdeal.ResidueField)]
      apply genericTay_mk_congr
      filter_upwards [hCd] with i hc
      rw [hc.2.2 m, hLf i hc]
      exact (ha (x i).asIdeal (hyx i) hc.1 (ψ i) hc.2.1 hc.2.2).choose_spec.2.1 t m
    · rw [hL'2 t (fun i => ψ i (algebraMap R _ ((t' : B) : R))) _ (hTh _)]
      have hv : ∀ᶠ i in (U : Filter I), Lf i t (ψ i (algebraMap R _ ((t' : B) : R))) =
          if t' = t then 1 else 0 := hCd.mono fun i hc => by
        rw [hLf i hc]
        have := (ha (x i).asIdeal (hyx i) hc.1 (ψ i) hc.2.1 hc.2.2).choose_spec.2.2 t t'
        by_cases htt : t' = t
        · rw [if_pos htt] at this ⊢
          exact this
        · rw [if_neg htt] at this ⊢
          exact this
      rw [genericTay_mk_congr hv]
      by_cases htt : t' = t
      · simp only [if_pos htt]
        exact map_one _
      · simp only [if_neg htt]
        exact map_zero _
  obtain ⟨s, hs, e', Γ, ⟨E⟩, hind, hΓz, hΓcc, hΓθ⟩ :=
    genericTay_exists_coordinates j (b := fun r : B => algebraMap R y.ResidueField r)
      (fun r : B => Th r) ha0 hder
  obtain ⟨θ, hθ⟩ := genericity_exists_isTayMap (ζ := Fin h) (σ := Fin e') hB j s hind

  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime y) =
      Ideal.span (Set.range fun m => algebraMap R (Localization.AtPrime y) (z m)) := by
    have e := congrArg (Ideal.map (algebraMap R (Localization.AtPrime y))) hyz
    rw [← Localization.AtPrime.map_eq_maximalIdeal, e, Ideal.map_span, ← Set.range_comp]
    rfl
  have hcomp : (Γ.toRingHom.comp θ).comp ψy = ThL := by
    refine genericTay_ringHom_ext (p := p) (fun m => algebraMap R (Localization.AtPrime y) (z m)) hmax
      (fun m => ?_) (fun m => ?_) (fun r : B => algebraMap R (Localization.AtPrime y) r) ?_
      (fun r => ?_) (fun q => ?_)
    · simp only [RingHom.comp_apply, hψyz, hθ.apply_X, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hΓz, hThLa, hThz]
    · simp only [RingHom.comp_apply, hψyz, hθ.apply_X, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hΓz, constantCoeff_X]
    · have : (fun r : B => IsLocalRing.residue (Localization.AtPrime y)
          (algebraMap R (Localization.AtPrime y) r)) = fun r : B => algebraMap R y.ResidueField r :=
        funext fun r => (hres r).symm
      rw [this]
      exact hB.isPGenerating
    · simp only [RingHom.comp_apply, hψyB, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hΓθ θ hθ r, hThLa]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hΓcc, genericTay_constantCoeff_tay hθ, hψycc, hj]
  have hThdecomp : Th = Γ.toRingHom.comp (θ.comp (ψy.comp (algebraMap R (Localization.AtPrime y)))) := by
    rw [← hThL, ← hcomp]
    rfl
  have hcard : Fintype.card (Fin h ⊕ (s ⊕ Fin e')) + 1 ≤ N := by
    rw [Fintype.card_congr E, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hN
  refine ⟨h, ψy, hψyc, ?_⟩
  rw [hThdecomp, ← MonicSystem.map_map F (θ.comp (ψy.comp (algebraMap R (Localization.AtPrime y))))
    Γ.toRingHom, ← MonicSystem.map_map F (ψy.comp (algebraMap R (Localization.AtPrime y))) θ,
    MonicSystem.inv_map_ringEquiv _ Γ E]
  exact (F.map (ψy.comp (algebraMap R (Localization.AtPrime y)))).riTay_inv_le hθ g hg hcard

end Excellent

end LargeCharacteristic

end
