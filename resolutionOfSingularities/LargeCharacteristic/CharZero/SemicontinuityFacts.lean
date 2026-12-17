import LargeCharacteristic.LocalInvariant.SemicontinuityProof
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.MonicSystemSpecialisation
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

namespace LargeCharacteristic.CharZero

open IsLocalRing MvPowerSeries

universe u

private theorem semicontinuityFacts_mem_pow_iff {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (e : R ≃+* S) (j : ℕ) (x : R) :
    e x ∈ maximalIdeal S ^ j ↔ x ∈ maximalIdeal R ^ j := by
  have hunit : ∀ x : R, IsUnit (e x) ↔ IsUnit x := fun x =>
    ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩
  have hmax : (maximalIdeal R).map e = maximalIdeal S := by
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      rwa [hunit]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      rwa [← hunit, e.apply_symm_apply]
  rw [← hmax, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x', hx', h⟩
    rwa [e.injective h] at hx'
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem semicontinuityFacts_mem_map_pow_iff {V : Type*} [CommRing V] [IsDomain V]
    (q : Ideal V) [q.IsPrime] (j : ℕ) (a : V) :
    algebraMap V (Localization.AtPrime q) a ∈ maximalIdeal (Localization.AtPrime q) ^ j ↔
      ∃ s ∉ q, s * a ∈ q ^ j := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  constructor
  · intro h
    obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, hxs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mp h
    refine ⟨s, hs, ?_⟩
    have e1 : algebraMap V (Localization.AtPrime q) (s * a) =
        algebraMap V (Localization.AtPrime q) x := by
      rw [mul_comm, map_mul]
      exact hxs
    rw [IsLocalization.injective (M := q.primeCompl) (Localization.AtPrime q)
      q.primeCompl_le_nonZeroDivisors e1]
    exact hx
  · rintro ⟨s, hs, hsa⟩
    have h1 := Ideal.mem_map_of_mem (algebraMap V (Localization.AtPrime q)) hsa
    have hu : IsUnit (algebraMap V (Localization.AtPrime q) s) :=
      IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)
    rwa [map_mul, Ideal.unit_mul_mem_iff_mem _ hu] at h1

theorem semicontinuityFacts_primeCompletion {k : Type u} [Field k] [CharZero k] {n : ℕ}
    (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime] :
    ∃ (κ : Type u) (_ : Field κ) (_ : CharZero κ) (m : ℕ)
      (θ : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin m) κ),
      MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) κ) q θ ∧ θ.Flat ∧
        (m : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ q) = n := by
  classical
  have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  have hreg : IsRegularRing (MvPowerSeries (Fin n) k) := mvPowerSeries_isRegularRing (k := k) (Fin n)
  have hLreg : IsRegularLocalRing (Localization.AtPrime q) :=
    hreg.isRegularLocalRing_localization q
  have hL : LocalInvariant.IsLocalCompletion (algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) :=
    LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime q)
  let F : MvPowerSeries (Fin n) k →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) :=
    (algebraMap (Localization.AtPrime q) _).comp (algebraMap _ (Localization.AtPrime q))
  have hAnoeth := completion_isNoetherianRing (Localization.AtPrime q)
  have hAreg : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :=
    (completion_isRegularLocalRing_iff (Localization.AtPrime q)).mpr hLreg
  have hAcomp := hL.isAdicComplete
  have hRchar : CharZero (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q))) :=
    charZero_of_injective_ringHom
      ((residue _).comp (F.comp (MvPowerSeries.C : k →+* MvPowerSeries (Fin n) k))).injective
  obtain ⟨m, hdim, ⟨e⟩⟩ := exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
  let θ := e.symm.toRingHom.comp F
  have heθ : ∀ a, e (θ a) = F a := fun a => e.apply_symm_apply _
  have hmem : ∀ (j : ℕ) (y : MvPowerSeries (Fin m) _),
      y ∈ seriesMaximalIdeal (Fin m) _ ^ j ↔ e y ∈ maximalIdeal _ ^ j := fun j y => by
    rw [seriesMaximalIdeal_eq, semicontinuityFacts_mem_pow_iff]
  have hθmem : ∀ (j : ℕ) (a : MvPowerSeries (Fin n) k),
      θ a ∈ seriesMaximalIdeal (Fin m) _ ^ j ↔ ∃ s ∉ q, s * a ∈ q ^ j := fun j a => by
    rw [hmem, heθ, ← semicontinuityFacts_mem_map_pow_iff q j a, ← hL.comap_pow j, Ideal.mem_comap]
    rfl
  refine ⟨_, inferInstance, hRchar, m, θ, ⟨?_, fun j => ⟨?_, hθmem j⟩⟩, ?_, ?_⟩
  · ext a
    have h1 := hθmem 1 a
    simp only [pow_one] at h1
    rw [Ideal.mem_comap, h1]
    constructor
    · rintro ⟨s, hs, hsa⟩
      exact ((inferInstance : q.IsPrime).mem_or_mem hsa).resolve_left hs
    · intro ha
      exact ⟨1, fun h => (inferInstance : q.IsPrime).ne_top ((Ideal.eq_top_iff_one q).mpr h),
        by rw [one_mul]; exact ha⟩
  · intro y
    obtain ⟨l, hl⟩ := hL.surjective_mod_pow j (Ideal.Quotient.mk _ (e y))
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl l
    refine ⟨a, s, s.2, ?_⟩
    rw [hmem, map_sub, map_mul, heθ, heθ]
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at hl
    have e1 : F s * e y - F a =
        F s * (e y - algebraMap _ _ (IsLocalization.mk' (Localization.AtPrime q) a s)) := by
      have h2 : F s * algebraMap _ _ (IsLocalization.mk' (Localization.AtPrime q) a s) = F a := by
        simp only [F, RingHom.comp_apply]
        rw [← map_mul, IsLocalization.mk'_spec']
      rw [mul_sub, h2]
    rw [e1]
    exact Ideal.mul_mem_left _ _ (by rw [← neg_sub]; exact neg_mem hl)
  · have h1 : (algebraMap (MvPowerSeries (Fin n) k) (Localization.AtPrime q)).Flat :=
      RingHom.flat_algebraMap_iff.mpr inferInstance
    have h2 : (algebraMap (Localization.AtPrime q) (AdicCompletion (maximalIdeal
        (Localization.AtPrime q)) (Localization.AtPrime q))).Flat :=
      RingHom.flat_algebraMap_iff.mpr inferInstance
    exact RingHom.Flat.comp (RingHom.Flat.comp h1 h2) (RingHom.Flat.of_bijective e.symm.bijective)
  · have h1 := completion_ringKrullDim (Localization.AtPrime q)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
    have h3 := mvPowerSeries_height_add_ringKrullDim_quotient (k := k) (Fin n) q
    rw [← hdim, h1, h2]
    simpa using h3

private theorem semicontinuityFacts_ringKrullDim_eq {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (f : MvPowerSeries (Fin m) k →+* E) (hf : f.Finite) (hinj : Function.Injective f) :
    ringKrullDim E = m := by
  letI := f.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin m) k) E := hf
  have : Algebra.IsIntegral (MvPowerSeries (Fin m) k) E := Algebra.IsIntegral.of_finite _ _
  rw [← ringKrullDim_eq_of_isIntegral hinj, ringKrullDim_mvPowerSeries, Fintype.card_fin]

private theorem semicontinuityFacts_ringKrullDim_lt {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (f : MvPowerSeries (Fin m) k →+* E) (hf : f.Finite) (hker : RingHom.ker f ≠ ⊥) :
    ringKrullDim E < m := by
  have : IsDomain (MvPowerSeries (Fin m) k) := NoZeroDivisors.to_isDomain _
  have hg : (RingHom.kerLift f).Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker f))
    have e : (RingHom.kerLift f).comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
      RingHom.ext fun x => RingHom.kerLift_mk f x
    rw [e]
    exact hf
  have heq : ringKrullDim (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) = ringKrullDim E := by
    letI := (RingHom.kerLift f).toAlgebra
    have : Module.Finite (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) E := hg
    have : Algebra.IsIntegral (MvPowerSeries (Fin m) k ⧸ RingHom.ker f) E :=
      Algebra.IsIntegral.of_finite _ _
    exact ringKrullDim_eq_of_isIntegral (RingHom.kerLift_injective f)
  have hdim : ringKrullDim (MvPowerSeries (Fin m) k) = m := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  have hlt := ringKrullDim_quotient_lt (RingHom.ker f) hker
    (by rw [hdim]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m))
  rw [← heq, ← hdim]
  exact hlt

private theorem semicontinuityFacts_torsionFree {m : ℕ} {k k' E : Type*} [Field k] [Field k']
    [CommRing E] (β : MvPowerSeries (Fin m) k →+* E) (hβ : β.Finite)
    (htf : ∀ v d, β v * d = 0 → v = 0 ∨ d = 0) (Φ : MvPowerSeries (Fin m) k' →+* E)
    (hΦ : Φ.Finite) : ∀ v d, Φ v * d = 0 → v = 0 ∨ d = 0 := by
  intro a d had
  by_contra hne
  obtain ⟨ha, hd⟩ := not_or.mp hne
  let A : Ideal E := LinearMap.ker (LinearMap.toSpanSingleton E E d)
  have hmemA : ∀ r, r ∈ A ↔ r * d = 0 := fun r => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hf1 : ((Ideal.Quotient.mk A).comp β).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hβ
  have hinj1 : Function.Injective ((Ideal.Quotient.mk A).comp β) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA] at hv
    exact (htf v d hv).resolve_right hd
  have hf2 : ((Ideal.Quotient.mk A).comp Φ).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hΦ
  have hker2 : RingHom.ker ((Ideal.Quotient.mk A).comp Φ) ≠ ⊥ := by
    intro h
    apply ha
    have hmem : a ∈ RingHom.ker ((Ideal.Quotient.mk A).comp Φ) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA]
      exact had
    rw [h] at hmem
    exact hmem
  have e1 := semicontinuityFacts_ringKrullDim_eq _ hf1 hinj1
  have e2 := semicontinuityFacts_ringKrullDim_lt _ hf2 hker2
  rw [e1] at e2
  exact lt_irrefl _ e2

private theorem semicontinuityFacts_map_maximalIdeal {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    (ψ : MvPowerSeries (Fin m) k →+* E) :
    (maximalIdeal (MvPowerSeries (Fin m) k)).map ψ = Ideal.span (Set.range fun i => ψ (X i)) := by
  rw [lengthBounds_maximalIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  rfl

private theorem semicontinuityFacts_length_eq {m : ℕ} {k E : Type*} [Field k] [CommRing E]
    [IsLocalRing E] [Algebra (MvPowerSeries (Fin m) k) E]
    [IsLocalHom (algebraMap (MvPowerSeries (Fin m) k) E)] (j : ℕ) :
    Module.length (MvPowerSeries (Fin m) k)
        (E ⧸ (maximalIdeal (MvPowerSeries (Fin m) k) ^ j •
          (⊤ : Submodule (MvPowerSeries (Fin m) k) E))) =
      Module.length E (E ⧸ (Ideal.span (Set.range fun i =>
          algebraMap (MvPowerSeries (Fin m) k) E (X i))) ^ j) *
        Module.length (ResidueField (MvPowerSeries (Fin m) k)) (ResidueField E) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, semicontinuityFacts_map_maximalIdeal,
    (Submodule.Quotient.restrictScalarsEquiv (MvPowerSeries (Fin m) k) _).length_eq]
  exact IsLocalRing.length_restrictScalars _ _ _

theorem semicontinuityFacts_rankResidueDegree {D₂ : Type*} [CommRing D₂] [IsLocalRing D₂]
    [IsNoetherianRing D₂] [IsAdicComplete (maximalIdeal D₂) D₂] [CharZero (ResidueField D₂)]
    {κ : Type*} [Field κ] {m : ℕ}
    (β : MvPowerSeries (Fin m) κ →+* D₂) [IsLocalHom β] (hfin : β.Finite)
    (htf : ∀ v d, β v * d = 0 → v = 0 ∨ d = 0) :
    letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
    ∃ φ₃ : MvPowerSeries (Fin m) (ResidueField D₂) →+* D₂,
      IsProjection D₂ φ₃ ∧ IsTorsionFreeVia D₂ φ₃ ∧ (∀ i, φ₃ (X i) = β (X i)) ∧
        Module.Finite κ (ResidueField D₂) ∧
        projectionRank D₂ φ₃ * Module.finrank κ (ResidueField D₂) =
          (letI := β.toModule; genericRank (MvPowerSeries (Fin m) κ) D₂) := by
  classical
  letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
  have hXm : ∀ i, β (X i) ∈ maximalIdeal D₂ := fun i => by
    have hX : (X i : MvPowerSeries (Fin m) κ) ∈ maximalIdeal (MvPowerSeries (Fin m) κ) := by
      rw [lengthBounds_maximalIdeal_eq_span]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact map_nonunit β _ hX
  obtain ⟨ι, hι⟩ := exists_coefficientField (D := D₂)
  obtain ⟨Φ, ⟨hΦC, hΦX, hΦm⟩, -⟩ :=
    substitution_existsUnique ι (maximalIdeal D₂) (fun i => β (X i)) hXm
  have hβinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (htf v 1 (by rw [hv, zero_mul])).resolve_right one_ne_zero
  have hdim : ringKrullDim D₂ = m := semicontinuityFacts_ringKrullDim_eq β hfin hβinj
  have hJm : Ideal.span (Set.range fun i => β (X i)) ≤ maximalIdeal D₂ :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXm i)
  have hrad : (Ideal.span (Set.range fun i => β (X i))).radical = maximalIdeal D₂ := by
    refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).mpr hJm) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hPmem => ?_
    have hP : P.IsPrime := hPmem.2
    letI := β.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin m) κ) D₂ := hfin
    have : Algebra.IsIntegral (MvPowerSeries (Fin m) κ) D₂ := Algebra.IsIntegral.of_finite _ _
    have hcomap : maximalIdeal (MvPowerSeries (Fin m) κ) =
        Ideal.under (MvPowerSeries (Fin m) κ) P := by
      refine (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_
      rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hPmem.1 (Ideal.subset_span ⟨i, rfl⟩)
    have hPmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
      (by rw [← hcomap]; exact IsLocalRing.maximalIdeal.isMaximal _)
    rw [IsLocalRing.eq_maximalIdeal hPmax]
  obtain ⟨hΦfin, hΦinj⟩ :=
    cohen_finite_injective ι hι hdim (fun i => β (X i)) hXm hrad Φ hΦC hΦX
  have hΦloc : IsLocalHom Φ := by
    refine ⟨fun y hy => ?_⟩
    by_contra hy'
    have hym : y ∈ seriesMaximalIdeal (Fin m) (ResidueField D₂) ^ 1 := by
      rw [pow_one, seriesMaximalIdeal_eq]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hy'
    have h1 := hΦm 1 (Ideal.mem_map_of_mem Φ hym)
    rw [pow_one] at h1
    exact ((IsLocalRing.mem_maximalIdeal _).mp h1) hy
  have hΦCc : ∀ c, Φ (MvPowerSeries.C c) = ι c := fun c => RingHom.congr_fun hΦC c
  have hproj : IsProjection D₂ Φ :=
    ⟨hΦinj, hΦloc, fun c => by rw [hΦCc, hι], hΦfin⟩
  have htf3 : IsTorsionFreeVia D₂ Φ := semicontinuityFacts_torsionFree β hfin htf Φ hΦfin
  letI algV : Algebra (MvPowerSeries (Fin m) κ) D₂ := β.toAlgebra
  letI algV₃ : Algebra (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ := Φ.toAlgebra
  have hlocV : IsLocalHom (algebraMap (MvPowerSeries (Fin m) κ) D₂) := ‹IsLocalHom β›
  have hlocV₃ : IsLocalHom (algebraMap (MvPowerSeries (Fin m) (ResidueField D₂)) D₂) := hΦloc
  have finV : Module.Finite (MvPowerSeries (Fin m) κ) D₂ := hfin
  have finV₃ : Module.Finite (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ := hΦfin
  have hresV₃ : Module.length (ResidueField (MvPowerSeries (Fin m) (ResidueField D₂)))
      (ResidueField D₂) = 1 := by
    have hs : Function.Surjective (algebraMap
        (ResidueField (MvPowerSeries (Fin m) (ResidueField D₂))) (ResidueField D₂)) := by
      intro y
      refine ⟨residue _ (MvPowerSeries.C y), ?_⟩
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      exact hproj.residue_apply_C y
    rw [Module.length_eq_of_surjective hs]
    exact Module.length_eq_one _ _
  have hresV : Module.length (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) =
      Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) :=
    Module.length_eq_finrank _ _
  have hκV : Function.Bijective ((residue (MvPowerSeries (Fin m) κ)).comp
      (MvPowerSeries.C : κ →+* MvPowerSeries (Fin m) κ)) := by
    refine ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨f, rfl⟩ := residue_surjective y
    refine ⟨constantCoeff f, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
    simp
  have hfr : Module.finrank κ (ResidueField D₂) =
      Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) :=
    Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective _ hκV) (RingEquiv.refl _)
      (RingHom.ext fun c => rfl)
  have hfinκ : Module.Finite κ (ResidueField D₂) :=
    Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  refine ⟨Φ, hproj, htf3, hΦX, hfinκ, ?_⟩
  have hfx : (fun i => algebraMap (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ (X i)) =
      fun i => algebraMap (MvPowerSeries (Fin m) κ) D₂ (X i) := funext hΦX
  have hfun : (fun j : ℕ => ((Module.length (MvPowerSeries (Fin m) κ)
        (D₂ ⧸ (maximalIdeal (MvPowerSeries (Fin m) κ) ^ j •
          (⊤ : Submodule (MvPowerSeries (Fin m) κ) D₂)))).toNat : ℝ) / (j : ℝ) ^ m) =
      fun j : ℕ => (Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) : ℝ) *
        (((Module.length (MvPowerSeries (Fin m) (ResidueField D₂))
          (D₂ ⧸ (maximalIdeal (MvPowerSeries (Fin m) (ResidueField D₂)) ^ j •
            (⊤ : Submodule (MvPowerSeries (Fin m) (ResidueField D₂)) D₂)))).toNat : ℝ) /
              (j : ℝ) ^ m) := by
    funext j
    rw [semicontinuityFacts_length_eq, semicontinuityFacts_length_eq, hresV₃, hresV, mul_one, hfx,
      ENat.toNat_mul, ENat.toNat_natCast]
    push_cast
    ring
  have hV := LocalInvariant.length_quotient_pow_tendsto (κ := κ) (n := m) D₂
  have hV₃ := (LocalInvariant.length_quotient_pow_tendsto (κ := ResidueField D₂) (n := m) D₂).const_mul
    (Module.finrank (ResidueField (MvPowerSeries (Fin m) κ)) (ResidueField D₂) : ℝ)
  rw [hfun] at hV
  have hlim := tendsto_nhds_unique hV₃ hV
  have hfact : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [mul_div_assoc', div_left_inj' hfact] at hlim
  rw [hfr]
  unfold projectionRank
  rw [mul_comm]
  exact_mod_cast hlim

private theorem semicontinuityFacts_decomp {σ : Type*} (D : Option σ →₀ ℕ) :
    D = D.some.mapDomain some + Finsupp.single none (D none) := by
  ext o
  cases o with
  | none =>
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨s, hs⟩
      exact Option.some_ne_none s hs
  | some s =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective σ),
      Finsupp.single_eq_of_ne (Option.some_ne_none s), Finsupp.some_apply, add_zero]

private theorem semicontinuityFacts_exp_eq_single_iff {σ : Type*} (d : σ →₀ ℕ) (j : ℕ) (s : σ) :
    d.mapDomain some + Finsupp.single none j = Finsupp.single (some s) 1 ↔
      d = Finsupp.single s 1 ∧ j = 0 := by
  constructor
  · intro h
    have hj : j = 0 := by
      have h1 := congrArg (fun f : Option σ →₀ ℕ => f none) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_of_ne (Option.some_ne_none s).symm]
        at h1
      · simpa using h1
      · rintro ⟨t, ht⟩
        exact Option.some_ne_none t ht
    refine ⟨?_, hj⟩
    rw [hj, Finsupp.single_zero, add_zero, ← Finsupp.mapDomain_single] at h
    exact Finsupp.mapDomain_injective (Option.some_injective σ) h
  · rintro ⟨rfl, rfl⟩
    rw [Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]

private theorem semicontinuityFacts_ofPowerSeries_eq_zero_iff {k : Type*} [Field k]
    (f : ℕ → k) : HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk f) = 0 ↔ ∀ j, f j = 0 := by
  rw [← map_zero (HahnSeries.ofPowerSeries ℤ k),
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)).eq_iff, PowerSeries.ext_iff]
  simp

private theorem semicontinuityFacts_theta_X {k : Type*} [Field k] {σ : Type*}
    (θ : MvPowerSeries (Option σ) k →+* MvPowerSeries σ (LaurentSeries k))
    (hθ : ∀ (a : MvPowerSeries (Option σ) k) (d : σ →₀ ℕ),
      coeff d (θ a) = HahnSeries.ofPowerSeries ℤ k
        (PowerSeries.mk fun j => coeff (d.mapDomain some + Finsupp.single none j) a)) (s : σ) :
    θ (X (some s)) = X s := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [hθ, coeff_X]
  by_cases hd : d = Finsupp.single s 1
  · rw [if_pos hd]
    have h1 : (PowerSeries.mk fun j => coeff (d.mapDomain some + Finsupp.single none j)
        (X (some s) : MvPowerSeries (Option σ) k)) = 1 := by
      ext j
      rw [PowerSeries.coeff_mk, coeff_X, PowerSeries.coeff_one]
      by_cases hj : j = 0
      · rw [if_pos ((semicontinuityFacts_exp_eq_single_iff d j s).2 ⟨hd, hj⟩), if_pos hj]
      · rw [if_neg (fun h => hj ((semicontinuityFacts_exp_eq_single_iff d j s).1 h).2), if_neg hj]
    rw [h1, map_one]
  · rw [if_neg hd, semicontinuityFacts_ofPowerSeries_eq_zero_iff]
    intro j
    rw [coeff_X, if_neg (fun h => hd ((semicontinuityFacts_exp_eq_single_iff d j s).1 h).1)]

private theorem semicontinuityFacts_theta_coeff {k : Type*} [Field k] {ε τ : Type*}
    (θ : MvPowerSeries (Option (ε ⊕ τ)) k →+* MvPowerSeries (ε ⊕ τ) (LaurentSeries k))
    (hθ : ∀ (a : MvPowerSeries (Option (ε ⊕ τ)) k) (d : ε ⊕ τ →₀ ℕ),
      coeff d (θ a) = HahnSeries.ofPowerSeries ℤ k
        (PowerSeries.mk fun j => coeff (d.mapDomain some + Finsupp.single none j) a))
    (a : MvPowerSeries (Option (ε ⊕ τ)) k) :
    (∀ D : Option (ε ⊕ τ) →₀ ℕ, (∀ t, D (some (Sum.inr t)) = 0) → coeff D a = 0) ↔
      ∀ d : ε ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d (θ a) = 0 := by
  constructor
  · intro h d hd
    rw [hθ, semicontinuityFacts_ofPowerSeries_eq_zero_iff]
    intro j
    apply h
    intro t
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective _),
      Finsupp.single_eq_of_ne (Option.some_ne_none _), hd t, add_zero]
  · intro h D hD
    have h1 := h D.some (fun t => by rw [Finsupp.some_apply]; exact hD t)
    rw [hθ, semicontinuityFacts_ofPowerSeries_eq_zero_iff] at h1
    have h2 := h1 (D none)
    rwa [← semicontinuityFacts_decomp D] at h2

private def semicontinuityFacts_reindex (e : ℕ) (τ : Type*) : Fin (e + 1) ⊕ τ ≃ Option (Fin e ⊕ τ) where
  toFun := Sum.elim (fun i => Fin.cases none (fun j => some (Sum.inl j)) i)
    (fun t => some (Sum.inr t))
  invFun := fun o => Option.elim o (Sum.inl 0) (Sum.elim (fun j => Sum.inl j.succ) Sum.inr)
  left_inv := by
    rintro (i | t)
    · cases i using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (_ | (j | t)) <;> simp

private theorem semicontinuityFacts_coeff_rename {α β R : Type*} [CommSemiring R] (E : α ≃ β)
    (a : MvPowerSeries α R) (x : β →₀ ℕ) :
    coeff x (MvPowerSeries.renameEquiv R E a) = coeff (x.equivMapDomain E.symm) a := by
  have h : x = Finsupp.embDomain E.toEmbedding (x.equivMapDomain E.symm) := by
    ext b
    obtain ⟨c, rfl⟩ := E.surjective b
    rw [show E c = E.toEmbedding c from rfl, Finsupp.embDomain_apply_self,
      Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  conv_lhs => rw [h]
  exact coeff_embDomain_rename E.toEmbedding a _

private theorem semicontinuityFacts_rename_coeff {k : Type*} [Field k] (e : ℕ) (τ : Type*)
    (a : MvPowerSeries (Fin (e + 1) ⊕ τ) k) :
    (∀ d : Fin (e + 1) ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d a = 0) ↔
      ∀ D : Option (Fin e ⊕ τ) →₀ ℕ, (∀ t, D (some (Sum.inr t)) = 0) →
        coeff D (MvPowerSeries.renameEquiv k (semicontinuityFacts_reindex e τ) a) = 0 := by
  have hr : ∀ t : τ, semicontinuityFacts_reindex e τ (Sum.inr t) = some (Sum.inr t) := fun t => rfl
  constructor
  · intro h D hD
    rw [semicontinuityFacts_coeff_rename]
    apply h
    intro t
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, hr]
    exact hD t
  · intro h d hd
    have h1 := h (d.equivMapDomain (semicontinuityFacts_reindex e τ)) (fun t => by
      rw [Finsupp.equivMapDomain_apply, ← hr t, Equiv.symm_apply_apply]
      exact hd t)
    rw [semicontinuityFacts_coeff_rename] at h1
    have hb : (d.equivMapDomain (semicontinuityFacts_reindex e τ)).equivMapDomain
        (semicontinuityFacts_reindex e τ).symm = d := by
      ext c
      simp [Finsupp.equivMapDomain_apply]
    rwa [hb] at h1

private theorem semicontinuityFacts_chain_aux {N : ℕ} [NeZero N] (g : Gauge N)
    (hg : GoodLarge g) (τ : Type*) [Fintype τ] (e : ℕ) :
    ∀ (k : Type u) [Field k] [CharZero k], e + Fintype.card τ + 1 ≤ N →
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (χ : MvPowerSeries (Fin e ⊕ τ) k →+* MvPowerSeries τ K),
      (∀ t, χ (X (Sum.inr t)) = X t) ∧
      (∀ a, (∀ d : Fin e ⊕ τ →₀ ℕ, (∀ t, d (Sum.inr t) = 0) → coeff d a = 0) ↔
        constantCoeff (χ a) = 0) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries (Fin e ⊕ τ) k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  induction e with
  | zero =>
    intro k _ _ _
    refine ⟨k, inferInstance, inferInstance,
      (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ)).toRingEquiv.toRingHom,
      fun t => ?_, fun a => ?_, fun F => ?_⟩
    · show MvPowerSeries.rename (Equiv.emptySum (Fin 0) τ) (X (Sum.inr t)) = X t
      rw [MvPowerSeries.rename_X]
      simp
    · rw [← coeff_zero_eq_constantCoeff_apply]
      show _ ↔ coeff 0 (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ) a) = 0
      rw [semicontinuityFacts_coeff_rename, Finsupp.equivMapDomain_zero]
      constructor
      · intro h
        exact h 0 fun t => rfl
      · intro h d hd
        have hd0 : d = 0 := by
          ext i
          cases i with
          | inl i => exact i.elim0
          | inr t => exact hd t
        rw [hd0]
        exact h
    · exact (F.inv_map_ringEquiv
        (MvPowerSeries.renameEquiv k (Equiv.emptySum (Fin 0) τ)).toRingEquiv
        (Equiv.emptySum (Fin 0) τ) g).ge
  | succ e ih =>
    intro k _ _ hcard
    have : CharZero (LaurentSeries k) :=
      charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
    obtain ⟨θ, hQ, hQdim, hθc, hθcoeff⟩ := LocalInvariant.laurentCompletion_exists (k := k) (Fin e ⊕ τ)
    haveI := hQ
    obtain ⟨K, hK, hK0, χ', hX', hc', hinv'⟩ := ih (LaurentSeries k) (by omega)
    let R := (MvPowerSeries.renameEquiv k (semicontinuityFacts_reindex e τ)).toRingEquiv
    refine ⟨K, hK, hK0, χ'.comp (θ.comp R.toRingHom), fun t => ?_, fun a => ?_, fun F => ?_⟩
    · show χ' (θ (MvPowerSeries.rename (semicontinuityFacts_reindex e τ) (X (Sum.inr t)))) = X t
      rw [MvPowerSeries.rename_X]
      rw [show semicontinuityFacts_reindex e τ (Sum.inr t) = some (Sum.inr t) from rfl,
        semicontinuityFacts_theta_X θ hθcoeff, hX']
    · rw [RingHom.comp_apply, ← hc', semicontinuityFacts_rename_coeff]
      exact semicontinuityFacts_theta_coeff θ hθcoeff _
    · have hσ : Fintype.card (Option (Fin e ⊕ τ)) + 1 ≤ N := by
        rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
        omega
      have hstep : F.inv g ≤ (F.map (θ.comp R.toRingHom)).inv g := by
        rw [← F.inv_map_ringEquiv R (semicontinuityFacts_reindex e τ) g, ← MonicSystem.map_map]
        exact CharZero.MonicSystem.sc1_inv_le _ g hg hσ _ hQdim θ hθc
      calc F.inv g ≤ (F.map (θ.comp R.toRingHom)).inv g := hstep
        _ ≤ ((F.map (θ.comp R.toRingHom)).map χ').inv g := hinv' _
        _ = (F.map (χ'.comp (θ.comp R.toRingHom))).inv g := by rw [MonicSystem.map_map]

private theorem semicontinuityFacts_span_eq {k : Type u} [Field k] (e : ℕ) (τ : Type*) :
    Ideal.span (Set.range fun t : τ => (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ τ) k)) =
      Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k)) ''
        {b | ∃ t, b (Sum.inr t) ≠ 0}) := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    exact Ideal.subset_span ⟨Finsupp.single (Sum.inr t) 1, ⟨t, by simp⟩, (X_def _).symm⟩
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨t, ht⟩, rfl⟩
    have hle : Finsupp.single (Sum.inr t) 1 ≤ b :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht)
    have hm : (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k) =
        monomial (b - Finsupp.single (Sum.inr t) 1) 1 * X (Sum.inr t) := by
      rw [X_def, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
    show (monomial b (1 : k) : MvPowerSeries (Fin e ⊕ τ) k) ∈ _
    rw [hm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem semicontinuityFacts_laurentChain {N : ℕ} [NeZero N] (g : Gauge N) (hg : GoodLarge g)
    {k : Type u} [Field k] [CharZero k] (e : ℕ) (τ : Type*) [Fintype τ]
    (hcard : e + Fintype.card τ + 1 ≤ N) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (χ : MvPowerSeries (Fin e ⊕ τ) k →+* MvPowerSeries τ K),
      (∀ t, χ (X (Sum.inr t)) = X t) ∧
      (∀ a, a ∈ Ideal.span (Set.range fun t : τ => (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ τ) k)) ↔
        χ a ∈ seriesMaximalIdeal τ K) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries (Fin e ⊕ τ) k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  obtain ⟨K, hK, hK0, χ, hX, hc, hinv⟩ := semicontinuityFacts_chain_aux g hg τ e k hcard
  refine ⟨K, hK, hK0, χ, hX, fun a => ?_, hinv⟩
  have hU : ∀ b c : Fin e ⊕ τ →₀ ℕ, b ∈ {b : Fin e ⊕ τ →₀ ℕ | ∃ t, b (Sum.inr t) ≠ 0} → b ≤ c →
      c ∈ {b : Fin e ⊕ τ →₀ ℕ | ∃ t, b (Sum.inr t) ≠ 0} := by
    rintro b c ⟨t, ht⟩ hbc
    exact ⟨t, fun h0 => ht (Nat.eq_zero_of_le_zero (h0 ▸ Finsupp.le_def.1 hbc (Sum.inr t)))⟩
  rw [semicontinuityFacts_span_eq, centreIdeal_mem_span_monomial_iff hU, mem_seriesMaximalIdeal, ← hc]
  constructor
  · intro h d hd
    by_contra hne
    obtain ⟨t, ht⟩ := h d hne
    exact ht (hd t)
  · intro h b hb
    by_contra hn
    exact hb (h b fun t => by
      by_contra ht
      exact hn ⟨t, ht⟩)

open Classical in

theorem semicontinuityFacts_plusChain {N : ℕ} [NeZero N] (g : Gauge N) (hg : GoodLarge g)
    {k : Type u} [Field k] [CharZero k] {σ : Type*} [Fintype σ] (C : Centre σ k)
    (hcard : Fintype.card σ + 1 ≤ N) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (χ : MvPowerSeries σ k →+* MvPowerSeries C.plusIndices K),
      (∀ s : C.plusIndices, χ (C.Y s) = X s) ∧
      (∀ a, a ∈ C.plusIdeal ↔ χ a ∈ seriesMaximalIdeal C.plusIndices K) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  classical
  let e := Fintype.card {s : σ // s ∉ C.plusIndices}
  let eσ : σ ≃ Fin e ⊕ C.plusIndices :=
    (Equiv.sumCompl (fun s => s ∈ C.plusIndices)).symm.trans
      ((Equiv.sumComm _ _).trans
        (Equiv.sumCongr (Fintype.equivFin {s : σ // s ∉ C.plusIndices}) (Equiv.refl _)))
  have heσ : ∀ t : C.plusIndices, eσ (t : σ) = Sum.inr t := fun t => by
    simp [eσ, Equiv.sumCompl_symm_apply_of_pos, t.2]
  have hcard' : e + Fintype.card C.plusIndices + 1 ≤ N := by
    have h1 : Fintype.card σ = e + Fintype.card C.plusIndices := by
      rw [Fintype.card_congr eσ, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨α₀, hα₀⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  let β : MvPowerSeries σ k ≃+* MvPowerSeries (Fin e ⊕ C.plusIndices) k :=
    (α₀.trans (MvPowerSeries.renameEquiv k eσ)).toRingEquiv
  have hβY : ∀ s, β (C.Y s) = X (eσ s) := fun s => by
    simp [β, hα₀, MvPowerSeries.renameEquiv, MvPowerSeries.rename_X]
  obtain ⟨K, hK, hK0, χ₀, hX, hmem, hinv⟩ :=
    semicontinuityFacts_laurentChain (k := k) g hg e C.plusIndices hcard'
  refine ⟨K, hK, hK0, χ₀.comp β.toRingHom, fun s => ?_, fun a => ?_, fun {ι} _ F => ?_⟩
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hβY, heσ, hX]
  · have hmap : C.plusIdeal.map β.toRingHom = Ideal.span (Set.range fun t : C.plusIndices =>
        (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ C.plusIndices) k)) := by
      rw [Centre.plusIdeal, Ideal.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨⟨s, hs⟩, ?_⟩
        show X (Sum.inr ⟨s, hs⟩) = β (C.Y s)
        rw [hβY, ← heσ ⟨s, hs⟩]
      · rintro ⟨t, rfl⟩
        refine ⟨C.Y t, ⟨t, t.2, rfl⟩, ?_⟩
        show β (C.Y t) = X (Sum.inr t)
        rw [hβY, heσ]
    rw [RingHom.comp_apply, ← hmem, ← hmap]
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro h
      have h2 := Ideal.comap_map_of_bijective β.toRingHom β.bijective (I := C.plusIdeal)
      rw [← h2]
      exact h
  · have h1 := hinv (F.map β.toRingHom)
    rw [MonicSystem.map_map, LocalInvariant.plusChain_inv_map_ringEquiv g F β eσ] at h1
    exact h1

end LargeCharacteristic.CharZero

end
