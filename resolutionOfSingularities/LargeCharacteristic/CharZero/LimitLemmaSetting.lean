import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.CharZero.LimitLemmaLattice
import LargeCharacteristic.CharZero.LimitLemmaCount

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open MvPowerSeries Module LargeCharacteristic.LimitLemma

abbrev limitLemmaSetting_mk {p n : ℕ} (F : Type u) [Field F] [CharP F p] [IsSepClosed F]
    (C : Centre (Fin n) (LaurentSeries F)) : Setting.{u} p n where
  k := F
  K' := LaurentSeries F
  xi := 0
  xi_isIntegral _ := isIntegral_zero
  xi_nonunit _ _ _ := by simp
  centre := C

theorem limitLemmaSetting_io_eq {p n : ℕ} (S : Setting.{u} p n) (hxi : S.xi = 0) :
    S.io = MvPowerSeries.map (algebraMap (PowerSeries S.k) S.K') := by
  have h : S.IsExpansion (MvPowerSeries.map (algebraMap (PowerSeries S.k) S.K')) :=
    { apply_C := fun a => map_C _ a
      apply_X := fun i => by rw [map_X, hxi, Pi.zero_apply, map_zero, zero_add]
      isIntegral_coeff := fun g e => by rw [coeff_map]; exact isIntegral_algebraMap }
  exact S.isExpansion_eq S.io_isExpansion h

section Mk

variable {p n : ℕ} {F : Type u} [Field F] [CharP F p] [IsSepClosed F]
  (C : Centre (Fin n) (LaurentSeries F))

theorem limitLemmaSetting_mk_io :
    (limitLemmaSetting_mk (p := p) F C).io =
      MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ F) := by
  rw [limitLemmaSetting_io_eq _ rfl]
  rfl

theorem limitLemmaSetting_mk_centre : (limitLemmaSetting_mk (p := p) F C).centre = C := rfl

theorem limitLemmaSetting_pow_le_Fbar {a : ℝ} {M : ℕ} (hM0 : 0 < M) (hM : ∀ i, a ≤ M * C.w i) :
    seriesMaximalIdeal (Fin n) F ^ M ≤ (limitLemmaSetting_mk (p := p) F C).Fbar a := by
  intro f hf
  have hred : (limitLemmaSetting_mk (p := p) F C).red (MvPowerSeries.map (PowerSeries.C (R := F)) f) = f := by
    ext d
    rw [Setting.red, coeff_map, coeff_map, PowerSeries.constantCoeff_C]
  rw [← hred]
  apply Ideal.mem_map_of_mem
  show (limitLemmaSetting_mk (p := p) F C).io (MvPowerSeries.map (PowerSeries.C (R := F)) f) ∈ C.ideal a
  apply limitLemmaCount_pow_le_ideal C hM0 hM
  rw [← limitLemmaCount_trunc_eq_zero_iff (L := LaurentSeries F) M, limitLemmaSetting_mk_io,
    limitLemmaCount_trunc_map, limitLemmaCount_trunc_map]
  have h0 := (limitLemmaCount_trunc_eq_zero_iff (L := F) M f).mpr hf
  funext γ
  simp only [h0, Pi.zero_apply, map_zero]

theorem limitLemmaSetting_trunc_Fbar {a : ℝ} {M : ℕ} (hM0 : 0 < M) (hM : ∀ i, a ≤ M * C.w i) :
    (((limitLemmaSetting_mk (p := p) F C).Fbar a).restrictScalars F).map
        (limitLemmaCount_trunc F M) =
      limitLemmaLattice_redSpan
        (((C.ideal a).restrictScalars (LaurentSeries F)).map (limitLemmaCount_trunc (LaurentSeries F) M)) := by
  set S := limitLemmaSetting_mk (p := p) F C with hS
  have hsurj : Function.Surjective S.red := fun f =>
    ⟨MvPowerSeries.map (PowerSeries.C (R := F)) f, by
      ext d; rw [Setting.red, coeff_map, coeff_map, PowerSeries.constantCoeff_C]⟩
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h, hh, rfl⟩ := (Ideal.mem_map_iff_of_surjective S.red hsurj).mp hf
    apply Submodule.subset_span
    refine ⟨limitLemmaCount_trunc (PowerSeries F) M h, ⟨S.io h, hh, ?_⟩, ?_⟩
    · rw [limitLemmaSetting_mk_io, limitLemmaCount_trunc_map]
    · rw [Setting.red, limitLemmaCount_trunc_map]
  · rw [limitLemmaLattice_redSpan, Submodule.span_le]
    rintro _ ⟨v, ⟨g, hg, hgv⟩, rfl⟩
    refine ⟨S.red (limitLemmaCount_lift (PowerSeries F) M v), ?_, ?_⟩
    · apply Ideal.mem_map_of_mem
      show S.io (limitLemmaCount_lift (PowerSeries F) M v) ∈ C.ideal a
      have hio : S.io (limitLemmaCount_lift (PowerSeries F) M v) =
          limitLemmaCount_lift (LaurentSeries F) M (fun γ => HahnSeries.ofPowerSeries ℤ F (v γ)) := by
        rw [limitLemmaSetting_mk_io, limitLemmaCount_map_lift]
      have hdiff : S.io (limitLemmaCount_lift (PowerSeries F) M v) - g ∈
          seriesMaximalIdeal (Fin n) (LaurentSeries F) ^ M := by
        rw [← limitLemmaCount_trunc_eq_zero_iff, map_sub, hio, limitLemmaCount_trunc_lift]
        exact sub_eq_zero.mpr hgv.symm
      have h1 := limitLemmaCount_pow_le_ideal C hM0 hM hdiff
      have h2 := (C.ideal a).add_mem h1 hg
      rwa [sub_add_cancel] at h2
    · show limitLemmaCount_trunc F M (S.red (limitLemmaCount_lift (PowerSeries F) M v)) = _
      rw [Setting.red, limitLemmaCount_map_lift, limitLemmaCount_trunc_lift]

open Classical in

theorem limitLemmaSetting_finrank_trunc_Fbar {a : ℝ} {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ i, a ≤ M * C.w i) :
    finrank F ((((limitLemmaSetting_mk (p := p) F C).Fbar a).restrictScalars F).map
        (limitLemmaCount_trunc F M)) =
      Fintype.card {γ : limitLemmaCount_exps (Fin n) M // a ≤ exponentWeight C.w γ.1} := by
  rw [limitLemmaSetting_trunc_Fbar C hM0 hM, limitLemmaLattice_finrank_redSpan,
    limitLemmaCount_finrank]

theorem limitLemmaSetting_mem_Fbar_iff {a : ℝ} {M : ℕ} (hM0 : 0 < M) (hM : ∀ i, a ≤ M * C.w i)
    (f : MvPowerSeries (Fin n) F) :
    f ∈ (limitLemmaSetting_mk (p := p) F C).Fbar a ↔
      limitLemmaCount_trunc F M f ∈ (((limitLemmaSetting_mk (p := p) F C).Fbar a).restrictScalars F).map
        (limitLemmaCount_trunc F M) := by
  constructor
  · intro hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f', hf', heq⟩
    have hd : f - f' ∈ seriesMaximalIdeal (Fin n) F ^ M := by
      rw [← limitLemmaCount_trunc_eq_zero_iff, map_sub, heq, sub_self]
    have h1 := limitLemmaSetting_pow_le_Fbar C hM0 hM hd
    have h2 := Ideal.add_mem _ h1 hf'
    rwa [sub_add_cancel] at h2

end Mk

theorem limitLemmaSetting_transport {p n : ℕ} (S : Setting.{u} p n)
    (hK : Function.Bijective (algebraMap (LaurentSeries S.k) S.K')) (hxi : S.xi = 0) :
    ∃ C : Centre (Fin n) (LaurentSeries S.k), C.w = S.centre.w ∧
      ∀ a, (limitLemmaSetting_mk (p := p) S.k C).Fbar a = S.Fbar a := by
  set e : LaurentSeries S.k ≃+* S.K' := RingEquiv.ofBijective (algebraMap _ _) hK with he
  let Φ : MvPowerSeries (Fin n) (LaurentSeries S.k) ≃+* MvPowerSeries (Fin n) S.K' :=
    RingEquiv.ofRingHom (MvPowerSeries.map e.toRingHom) (MvPowerSeries.map e.symm.toRingHom)
      (RingHom.ext fun f => MvPowerSeries.ext fun d => by simp)
      (RingHom.ext fun f => MvPowerSeries.ext fun d => by simp)
  have hΦ : ∀ f, Φ f = MvPowerSeries.map e.toRingHom f := fun f => rfl
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters S.centre.isParameters
  let ψ : MvPowerSeries (Fin n) (LaurentSeries S.k) ≃+* MvPowerSeries (Fin n) (LaurentSeries S.k) :=
    (Φ.trans φ.toRingEquiv).trans Φ.symm
  have hψC : ∀ c, ψ (algebraMap (LaurentSeries S.k) (MvPowerSeries (Fin n) (LaurentSeries S.k)) c) =
      algebraMap (LaurentSeries S.k) (MvPowerSeries (Fin n) (LaurentSeries S.k)) c := by
    intro c
    show Φ.symm (φ (Φ (C c))) = C c
    have h1 : Φ (C c) = C (e c) := by rw [hΦ, map_C]; rfl
    rw [h1]
    have h2 : φ (C (e c)) = C (e c) := φ.commutes (e c)
    rw [h2, RingEquiv.symm_apply_eq, h1]
  let φ' : MvPowerSeries (Fin n) (LaurentSeries S.k) ≃ₐ[LaurentSeries S.k]
      MvPowerSeries (Fin n) (LaurentSeries S.k) := AlgEquiv.ofRingEquiv hψC
  let Y' : Fin n → MvPowerSeries (Fin n) (LaurentSeries S.k) := fun i => Φ.symm (S.centre.Y i)
  have hY' : ∀ i, φ' (Y' i) = X i := by
    intro i
    show Φ.symm (φ (Φ (Φ.symm (S.centre.Y i)))) = X i
    rw [RingEquiv.apply_symm_apply, hφ i, RingEquiv.symm_apply_eq, hΦ, map_X]
  let C' : Centre (Fin n) (LaurentSeries S.k) :=
    ⟨Y', S.centre.w, FormalInverseFunction.isParameters_of_isStraightenable ⟨φ', hY'⟩,
      S.centre.nonneg⟩
  have hmono : ∀ b, Φ (familyMonomial Y' b) = familyMonomial S.centre.Y b := by
    intro b
    simp only [familyMonomial, map_prod, map_pow, Y', RingEquiv.apply_symm_apply]
  have hideal : ∀ a, Ideal.map (Φ : _ →+* _) (C'.ideal a) = S.centre.ideal a := by
    intro a
    rw [Centre.ideal, Centre.ideal, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (hmono b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨familyMonomial Y' b, ⟨b, hb, rfl⟩, hmono b⟩
  refine ⟨C', rfl, fun a => ?_⟩
  have hio : ∀ h : S.Lam, Φ ((limitLemmaSetting_mk (p := p) S.k C').io h) = S.io h := by
    intro h
    rw [limitLemmaSetting_mk_io, limitLemmaSetting_io_eq S hxi, hΦ]
    ext d
    simp only [coeff_map]
    rw [IsScalarTower.algebraMap_apply (PowerSeries S.k) (LaurentSeries S.k) S.K',
      LaurentSeries.coe_algebraMap]
    rfl
  have hL : (limitLemmaSetting_mk (p := p) S.k C').idealL a = S.idealL a := by
    ext h
    show _ ∈ C'.ideal a ↔ S.io h ∈ S.centre.ideal a
    rw [← hio, ← hideal a, Ideal.map_comap_of_equiv, Ideal.mem_comap, RingEquiv.symm_apply_apply]
  change Ideal.map _ ((limitLemmaSetting_mk (p := p) S.k C').idealL a) = Ideal.map S.red (S.idealL a)
  rw [hL]
  rfl

end LargeCharacteristic.CharZero

end
