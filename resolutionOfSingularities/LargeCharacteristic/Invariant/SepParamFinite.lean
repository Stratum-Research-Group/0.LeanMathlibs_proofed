import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

section Quotient

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R]

theorem sepFinite_quotient_isLocalRing (J : Ideal R) (hJ : J ≠ ⊤) : IsLocalRing (R ⧸ J) :=
  haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

private theorem sepFinite_quotient_mem_smul_top_iff (J : Ideal R) (n : ℕ) (y : R ⧸ J) :
    y ∈ (maximalIdeal R ^ n • (⊤ : Submodule R (R ⧸ J))) ↔
      ∃ x ∈ maximalIdeal R ^ n, Ideal.Quotient.mk J x = y := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  exact Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

private theorem sepFinite_quotient_isPrecomplete (J : Ideal R) :
    IsPrecomplete (maximalIdeal R) (R ⧸ J) := by
  refine ⟨fun f hf => ?_⟩
  have hd : ∀ n, ∃ d ∈ maximalIdeal R ^ n, Ideal.Quotient.mk J d = f (n + 1) - f n := by
    intro n
    have h := hf (Nat.le_succ n)
    rw [SModEq.comm, SModEq.sub_mem] at h
    exact (sepFinite_quotient_mem_smul_top_iff J n _).1 h
  choose d hdm hdf using hd
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (f 0)
  let g : ℕ → R := fun n => x₀ + ∑ i ∈ Finset.range n, d i
  have hg : ∀ n, Ideal.Quotient.mk J (g n) = f n := by
    intro n
    induction n with
    | zero => simp [g, hx₀]
    | succ n ih =>
      have : g (n + 1) = g n + d n := by simp only [g, Finset.sum_range_succ]; ring
      rw [this, map_add, ih, hdf n]; ring
  have hgc : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (maximalIdeal R ^ m • (⊤ : Submodule R R))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h := Finset.sum_range_add_sum_Ico (fun i => d i) hmn
    have : g m - g n = -∑ i ∈ Finset.Ico m n, d i := by
      simp only [g]; rw [← h]; ring
    rw [this]
    exact neg_mem (Ideal.sum_mem _ fun i hi =>
      Ideal.pow_le_pow_right (Finset.mem_Ico.1 hi).1 (hdm i))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hgc
  refine ⟨Ideal.Quotient.mk J L, fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rw [SModEq.sub_mem, ← hg n, ← map_sub]
  exact (sepFinite_quotient_mem_smul_top_iff J n _).2 ⟨_, h, rfl⟩

theorem sepFinite_quotient_isAdicComplete (J : Ideal R) (hJ : J ≠ ⊤) :
    letI := sepFinite_quotient_isLocalRing J hJ
    IsAdicComplete (maximalIdeal (R ⧸ J)) (R ⧸ J) := by
  let _ := sepFinite_quotient_isLocalRing J hJ
  have hmap : (maximalIdeal R).map (algebraMap R (R ⧸ J)) = maximalIdeal (R ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← hmap, IsAdicComplete.map_algebraMap_iff]
  have := sepFinite_quotient_isPrecomplete J
  exact {}

end Quotient

theorem sepFinite_map_pow_le {k S : Type*} [Field k] [CommRing S]
    (f : PowerSeries k →+* S) (I : Ideal S) (hf : f PowerSeries.X ∈ I) (N : ℕ) :
    (seriesMaximalIdeal Unit k ^ N).map f ≤ I ^ N := by
  rw [seriesMaximalIdeal_eq]
  change (maximalIdeal (PowerSeries k) ^ N).map f ≤ I ^ N
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  exact Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hf) N

variable {k C : Type*} [Field k] [CommRing C] [IsDomain C] [IsLocalRing C] [IsNoetherianRing C]
  [IsAdicComplete (maximalIdeal C) C]

theorem sepFinite_radical_span (hdim : ringKrullDim C = 1) {z : C} (hz : z ∈ maximalIdeal C)
    (hz0 : z ≠ 0) : (Ideal.span {z}).radical = maximalIdeal C := by
  have : Ring.KrullDimLE 1 C := ⟨hdim.le⟩
  apply le_antisymm
  · exact (maximalIdeal.isMaximal C).isPrime.radical_le_iff.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hPp⟩ => ?_
    have hne : P ≠ ⊥ := fun h => hz0 (by
      have := hP (Ideal.mem_span_singleton_self z)
      rwa [h, Ideal.mem_bot] at this)
    have hmax := hPp.isMaximal_of_ne_bot hne
    exact (IsLocalRing.eq_maximalIdeal hmax).ge

theorem sepFinite_ext {f g : PowerSeries k →+* C}
    (hC : ∀ c, f (PowerSeries.C c) = g (PowerSeries.C c)) (hX : f PowerSeries.X = g PowerSeries.X)
    (hm : f PowerSeries.X ∈ maximalIdeal C) : f = g := by
  obtain ⟨Φ, -, hu⟩ := substitution_existsUnique (σ := Unit) (f.comp (MvPowerSeries.C))
    (maximalIdeal C) (fun _ => f PowerSeries.X) (fun _ => hm)
  have h1 := hu f ⟨rfl, fun _ => rfl, sepFinite_map_pow_le f _ hm⟩
  have h2 := hu g ⟨RingHom.ext fun c => (hC c).symm, fun _ => hX.symm,
    sepFinite_map_pow_le g _ (hX ▸ hm)⟩
  rw [h1, h2]

theorem sepFinite_finite_injective (hdim : ringKrullDim C = 1) (Φ : PowerSeries k →+* C)
    (hres : Function.Bijective fun c : k => residue C (Φ (PowerSeries.C c)))
    (hz : Φ PowerSeries.X ∈ maximalIdeal C) (hz0 : Φ PowerSeries.X ≠ 0) :
    Φ.Finite ∧ Function.Injective Φ := by
  let e : k ≃+* ResidueField C :=
    RingEquiv.ofBijective ((residue C).comp (Φ.comp PowerSeries.C)) hres
  let ι : ResidueField C →+* C := (Φ.comp PowerSeries.C).comp (e.symm : ResidueField C →+* k)
  have hι : ∀ c, residue C (ι c) = c := fun c => e.apply_symm_apply c
  obtain ⟨Φ', ⟨hΦ'C, hΦ'X, -⟩, -⟩ := substitution_existsUnique (σ := Fin 1) ι (maximalIdeal C)
    (fun _ => Φ PowerSeries.X) (fun _ => hz)
  have hn : ringKrullDim C = ((1 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  have hrange : Set.range (fun _ : Fin 1 => Φ PowerSeries.X) = {Φ PowerSeries.X} :=
    Set.range_const
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn (fun _ => Φ PowerSeries.X) (fun _ => hz)
    (by rw [hrange]; exact sepFinite_radical_span hdim hz hz0) Φ' hΦ'C hΦ'X
  let eU : Unit ≃ Fin 1 := Equiv.ofUnique Unit (Fin 1)
  let ψ : PowerSeries k →+* MvPowerSeries (Fin 1) (ResidueField C) :=
    (renameEquiv (R := ResidueField C) eU).toRingEquiv.toRingHom.comp
      (MvPowerSeries.map (σ := Unit) (e : k →+* ResidueField C))
  have hψbij : Function.Bijective ψ := by
    refine (renameEquiv (R := ResidueField C) eU).bijective.comp ⟨fun a b h => ?_, fun b => ?_⟩
    · refine MvPowerSeries.ext fun n => ?_
      have := congrArg (MvPowerSeries.coeff n) h
      simp only [MvPowerSeries.coeff_map] at this
      exact e.injective this
    · refine ⟨MvPowerSeries.map (σ := Unit) (e.symm : ResidueField C →+* k) b, ?_⟩
      refine MvPowerSeries.ext fun n => ?_
      simp
  have hΦeq : Φ = Φ'.comp ψ := by
    refine sepFinite_ext (fun c => ?_) ?_ hz
    · have h1 : ψ (PowerSeries.C c) = MvPowerSeries.C (e c) := by
        change (renameEquiv (R := ResidueField C) eU)
          (MvPowerSeries.map (σ := Unit) (e : k →+* ResidueField C) (MvPowerSeries.C c)) = _
        rw [MvPowerSeries.map_C]
        simp [renameEquiv, rename_C]
      rw [RingHom.comp_apply, h1, ← RingHom.comp_apply Φ' MvPowerSeries.C, hΦ'C]
      simp only [ι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    · have h1 : ψ PowerSeries.X = MvPowerSeries.X (eU ()) := by
        change (renameEquiv (R := ResidueField C) eU)
          (MvPowerSeries.map (σ := Unit) (e : k →+* ResidueField C) (MvPowerSeries.X ())) = _
        rw [MvPowerSeries.map_X]
        simp [renameEquiv, rename_X]
      rw [RingHom.comp_apply, h1, hΦ'X]
  refine ⟨?_, ?_⟩
  · rw [hΦeq]
    exact hfin.comp (RingHom.Finite.of_surjective ψ hψbij.2)
  · rw [hΦeq]
    exact hinj.comp hψbij.1

end LargeCharacteristic
