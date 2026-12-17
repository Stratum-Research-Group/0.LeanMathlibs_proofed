import LargeCharacteristic.Invariant.SpecialisationSetting
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ExpansionRing
import LargeCharacteristic.LimitLemma.AdicSubstitution

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open MvPowerSeries LimitLemma IsLocalRing

open IsLocalRing

section Cohen

variable {k₁ D : Type*} [Field k₁] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

theorem specSettingZero_powerSeries_equiv (ι : k₁ →+* D)
    (hres : ∀ x : D, ∃ c, x - ι c ∈ maximalIdeal D) (I : Ideal D) [IsAdicComplete I D]
    (hI : ∀ x ∈ maximalIdeal D, ∃ N : ℕ, x ^ N ∈ I) :
    ∃ Φ : PowerSeries k₁ ≃+* D, (∀ c, Φ (PowerSeries.C c) = ι c) ∧
      maximalIdeal D = Ideal.span {Φ PowerSeries.X} := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hm : maximalIdeal D = Ideal.span {π} := hπ.maximalIdeal_eq
  have hπm : π ∈ maximalIdeal D := by rw [hm]; exact Ideal.mem_span_singleton_self π
  let _ : Algebra k₁ D := ι.toAlgebra
  obtain ⟨Φ₀, hΦC, hΦX⟩ := AdicSubst.exists_ringHom (σ := Unit) (τ := Empty) (A := k₁) I
    (fun _ => (MvPowerSeries.C π : MvPowerSeries Empty D)) (fun _ => by simpa using hI π hπm)
  let Φ : PowerSeries k₁ →+* D := (MvPowerSeries.constantCoeff (σ := Empty) (R := D)).comp Φ₀
  have hC : ∀ c, Φ (PowerSeries.C c) = ι c := fun c => by
    have h1 : (PowerSeries.C c : PowerSeries k₁) = MvPowerSeries.C c := rfl
    simp only [Φ, RingHom.comp_apply, h1, hΦC, MvPowerSeries.constantCoeff_C]
    rfl
  have hX : Φ PowerSeries.X = π := by
    have h1 : (PowerSeries.X : PowerSeries k₁) = MvPowerSeries.X () := rfl
    simp only [Φ, RingHom.comp_apply, h1, hΦX, MvPowerSeries.constantCoeff_C]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra h0
    have hu : IsUnit (PowerSeries.divXPowOrder f) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact fun h => h0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h)
    have h1 := congrArg Φ (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    rw [map_mul, map_pow, hX, hf] at h1
    exact mul_ne_zero (pow_ne_zero _ hπ.ne_zero) (hu.map Φ).ne_zero h1
  have hstep : ∀ y : D, ∃ c : k₁, ∃ y' : D, y = ι c + π * y' := by
    intro y
    obtain ⟨c, hc⟩ := hres y
    rw [hm, Ideal.mem_span_singleton'] at hc
    obtain ⟨y', hy'⟩ := hc
    exact ⟨c, y', by linear_combination -hy'⟩
  choose cf yf hcy using hstep
  have hsurj : Function.Surjective Φ := by
    intro x
    let r : ℕ → D := fun n => Nat.rec x (fun _ y => yf y) n
    have hr : ∀ n, r (n + 1) = yf (r n) := fun n => rfl
    let f : PowerSeries k₁ := PowerSeries.mk fun n => cf (r n)
    have htr : ∀ n, x = Φ (f.trunc n : PowerSeries k₁) + π ^ n * r n := by
      intro n
      induction n with
      | zero => simp [r]
      | succ n ih =>
        rw [PowerSeries.trunc_succ, Polynomial.coe_add, map_add, Polynomial.coe_monomial,
          PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow, hC, hX, hr,
          PowerSeries.coeff_mk]
        linear_combination ih + π ^ n * hcy (r n)
    have hmem : ∀ n, x - Φ f ∈ maximalIdeal D ^ n := by
      intro n
      have h1 := congrArg Φ (PowerSeries.eq_X_pow_mul_shift_add_trunc n f)
      rw [map_add, map_mul, map_pow, hX] at h1
      have h2 : x - Φ f =
          π ^ n * (r n - Φ (PowerSeries.mk fun i => PowerSeries.coeff (i + n) f)) := by
        rw [h1]
        nth_rw 1 [htr n]
        ring
      rw [h2]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπm n)
    have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D)
      (IsLocalRing.maximalIdeal.isMaximal D).ne_top
    have : x - Φ f ∈ (⊥ : Ideal D) := by
      rw [← hbot]
      exact Ideal.mem_iInf.mpr hmem
    exact ⟨f, (sub_eq_zero.mp ((Ideal.mem_bot).mp this)).symm⟩
  refine ⟨RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩, hC, ?_⟩
  show maximalIdeal D = Ideal.span {Φ PowerSeries.X}
  rw [hX, hm]

theorem specSettingZero_exists_const [IsAlgClosed k₁] {E : Type*} [CommRing E] [IsLocalRing E]
    [Algebra (PowerSeries k₁) E] [Module.Finite (PowerSeries k₁) E]
    (hX : algebraMap (PowerSeries k₁) E PowerSeries.X ∈ maximalIdeal E) (x : E) :
    ∃ c : k₁, x - algebraMap (PowerSeries k₁) E (PowerSeries.C c) ∈ maximalIdeal E := by
  classical
  let mk := Ideal.Quotient.mk (maximalIdeal E)
  let f : k₁ →+* E ⧸ maximalIdeal E :=
    mk.comp ((algebraMap (PowerSeries k₁) E).comp PowerSeries.C)
  have hcomp : f.comp PowerSeries.constantCoeff = mk.comp (algebraMap (PowerSeries k₁) E) := by
    ext1 a
    simp only [f, RingHom.comp_apply]
    rw [Ideal.Quotient.eq]
    obtain ⟨b, hb⟩ : PowerSeries.X ∣ PowerSeries.C (PowerSeries.constantCoeff a) - a := by
      rw [PowerSeries.X_dvd_iff]
      simp
    rw [← map_sub, hb, map_mul]
    exact Ideal.mul_mem_right _ _ hX
  have hint : f.IsIntegral := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := PowerSeries k₁) x
    refine ⟨P.map PowerSeries.constantCoeff, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral f hint).2 (mk x)
  refine ⟨c, ?_⟩
  have : mk x = mk (algebraMap (PowerSeries k₁) E (PowerSeries.C c)) := hc.symm
  exact Ideal.Quotient.eq.mp this

end Cohen

section Point

variable {σ : Type*} {k : Type u} [Fintype σ] [Field k]

theorem specSettingZero_exists_point_of_field {k₁ : Type u} [Field k₁] [IsAlgClosed k₁]
    [CharZero k₁] (j₀ : k →+* k₁) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    ∃ (S : Setting.{u} 0 (Fintype.card σ)) (j₁ : k →+* S.k) (T : MvPowerSeries σ k →+* S.K'),
      IsAlgClosed S.k ∧ (∀ g, T g = 0 ↔ g ∈ q) ∧
      (∀ a, T (specZMap z hz a) = algebraMap (PowerSeries S.k) S.K' (PowerSeries.map j₁ a)) ∧
      (∀ s, T (X s) = S.xi (Fintype.equivFin σ s)) ∧
      (∀ g, IsIntegral (PowerSeries S.k) (T g)) := by
  classical
  let f₀ : PowerSeries k →+* AlgebraicClosure (LaurentSeries k₁) :=
    (algebraMap (PowerSeries k₁) (AlgebraicClosure (LaurentSeries k₁))).comp (PowerSeries.map j₀)
  have hf₀ : Function.Injective f₀ := by
    have h1 : Function.Injective
        (algebraMap (PowerSeries k₁) (AlgebraicClosure (LaurentSeries k₁))) := by
      rw [IsScalarTower.algebraMap_eq (PowerSeries k₁) (LaurentSeries k₁)
        (AlgebraicClosure (LaurentSeries k₁))]
      exact (algebraMap (LaurentSeries k₁) (AlgebraicClosure (LaurentSeries k₁))).injective.comp
        (IsFractionRing.injective _ _)
    have h2 : Function.Injective (PowerSeries.map j₀) := fun a b h =>
      PowerSeries.ext fun n => j₀.injective (by simpa using congrArg (PowerSeries.coeff n) h)
    exact h1.comp h2
  obtain ⟨ψ, hψinj, hψA⟩ := specSetting_exists_embedding q z hz hinj hfin f₀ hf₀
  have hevalψ : ∀ (P : Polynomial (PowerSeries k)) (s : σ),
      ψ (Ideal.Quotient.mk q ((P.map (specZMap z hz)).eval (X s))) =
        P.eval₂ f₀ (ψ (Ideal.Quotient.mk q (X s))) := by
    intro P s
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun a => hψA a
  have hψ0 : ∀ g, ψ (Ideal.Quotient.mk q g) = 0 ↔ g ∈ q := by
    intro g
    rw [← map_zero ψ, hψinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hg₀ : (algebraMap (LaurentSeries k₁) (AlgebraicClosure (LaurentSeries k₁))).comp
      ((algebraMap (PowerSeries k₁) (LaurentSeries k₁)).comp (PowerSeries.map j₀)) = f₀ :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁)
      (AlgebraicClosure (LaurentSeries k₁)) _).symm
  have hsep : ∀ s, IsSeparable (LaurentSeries k₁) (ψ (Ideal.Quotient.mk q (X s))) := by
    intro s
    obtain ⟨G, -, hG0, hG1⟩ := hG s
    apply specSetting_isSeparable (Algebra.IsIntegral.isIntegral _)
      (P := G.map ((algebraMap (PowerSeries k₁) (LaurentSeries k₁)).comp (PowerSeries.map j₀)))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg₀, ← hevalψ, (hψ0 _).mpr hG0]
    · rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg₀, ← hevalψ]
      exact fun h => hG1 ((hψ0 _).mp h)
  let K₁ : IntermediateField (LaurentSeries k₁) (AlgebraicClosure (LaurentSeries k₁)) :=
    IntermediateField.adjoin _ (Set.range fun s => ψ (Ideal.Quotient.mk q (X s)))
  have : FiniteDimensional (LaurentSeries k₁) K₁ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsSeparable (LaurentSeries k₁) K₁ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (LaurentSeries k₁)
      (AlgebraicClosure (LaurentSeries k₁))).mpr
      (by rintro _ ⟨s, rfl⟩; exact hsep s)
  have hmem : ∀ g, ψ (Ideal.Quotient.mk q g) ∈ K₁ := fun g =>
    specSetting_mem_subring q z hz hfin K₁.toSubalgebra.toSubring ψ
      (fun a => by
        rw [hψA]
        show algebraMap _ _ (PowerSeries.map j₀ a) ∈ K₁
        rw [IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁)
          (AlgebraicClosure (LaurentSeries k₁))]
        exact K₁.algebraMap_mem _)
      (fun s => IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩) g
  let T : MvPowerSeries σ k →+* K₁ :=
    { toFun := fun g => ⟨ψ (Ideal.Quotient.mk q g), hmem g⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hTval : ∀ g, (T g : AlgebraicClosure (LaurentSeries k₁)) = ψ (Ideal.Quotient.mk q g) :=
    fun _ => rfl
  have hRval : ∀ r : PowerSeries k₁, ((algebraMap (PowerSeries k₁) K₁ r : K₁) :
      AlgebraicClosure (LaurentSeries k₁)) =
        algebraMap (PowerSeries k₁) (AlgebraicClosure (LaurentSeries k₁)) r := fun _ => rfl
  have hintΩ : ∀ g, IsIntegral (PowerSeries k₁) (ψ (Ideal.Quotient.mk q g)) := by
    intro g
    obtain ⟨P, hPm, hP⟩ := (RingHom.Finite.to_isIntegral hfin) (Ideal.Quotient.mk q g)
    refine ⟨P.map (PowerSeries.map j₀), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (PowerSeries k₁) (AlgebraicClosure (LaurentSeries k₁))).comp
        (PowerSeries.map j₀) = ψ.comp ((Ideal.Quotient.mk q).comp (specZMap z hz)) :=
      RingHom.ext fun a => (hψA a).symm
    rw [this, ← Polynomial.hom_eval₂, hP, map_zero]
  have hTint : ∀ g, IsIntegral (PowerSeries k₁) (T g) := fun g =>
    (isIntegral_algHom_iff (K₁.val.restrictScalars (PowerSeries k₁)) Subtype.val_injective).mp
      (hintΩ g)
  have hT0 : ∀ g, T g = 0 ↔ g ∈ q := fun g =>
    ⟨fun h => (hψ0 g).mp (by rw [← hTval, h]; rfl), fun h => Subtype.ext ((hψ0 g).mpr h)⟩
  have hTA : ∀ a, T (specZMap z hz a) = algebraMap (PowerSeries k₁) K₁ (PowerSeries.map j₀ a) :=
    fun a => Subtype.ext (by rw [hTval, hRval, hψA]; rfl)
  have hz1 : T z = algebraMap (PowerSeries k₁) K₁ PowerSeries.X := by
    rw [← specSetting_specZMap_X z hz, hTA, PowerSeries.map_X]
  let xi : Fin (Fintype.card σ) → K₁ := fun i => T (X ((Fintype.equivFin σ).symm i))
  have hxi_nonunit : ∀ i (y : K₁), IsIntegral (PowerSeries k₁) y → xi i * y ≠ 1 := by
    intro i y hy hxy
    obtain ⟨M, hM⟩ := specSetting_pow_mem q z hz hfin ((Fintype.equivFin σ).symm i)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hM
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have hxM : xi i ^ M = algebraMap (PowerSeries k₁) K₁ PowerSeries.X * T h := by
      simp only [xi]
      rw [← map_pow, ← hab, map_add, (hT0 a).mpr ha, zero_add, map_mul, hz1, mul_comm]
    apply specSetting_not_isIntegral_of_mul_eq_one (k₁ := k₁) (L := K₁) (y := T h * y ^ M)
    · calc algebraMap (PowerSeries k₁) K₁ PowerSeries.X * (T h * y ^ M)
            = xi i ^ M * y ^ M := by rw [hxM]; ring
        _ = (xi i * y) ^ M := (mul_pow _ _ _).symm
        _ = 1 := by rw [hxy, one_pow]
    · exact (hTint h).mul (hy.pow M)
  let S : Setting.{u} 0 (Fintype.card σ) :=
    { k := k₁
      K' := K₁
      xi := xi
      xi_isIntegral := fun i => hTint _
      xi_nonunit := hxi_nonunit
      centre := Centre.standard (fun _ => 0) (fun _ => le_rfl) }
  have hTX : ∀ s, T (X s) = S.xi (Fintype.equivFin σ s) := fun s => by
    simp [S, xi]
  exact ⟨S, j₀, T, inferInstanceAs (IsAlgClosed k₁), hT0, hTA, hTX, hTint⟩

end Point

section Main

variable {σ : Type*} {k : Type u} [Fintype σ] [Field k] [CharZero k]

theorem specSettingZero_exists (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    ∃ (S : Setting.{u} 0 (Fintype.card σ)) (j₀ : k →+* S.k) (j : MvPowerSeries σ k →+* S.Lam)
      (ζ : PowerSeries S.k),
      Function.Bijective (algebraMap (LaurentSeries S.k) S.K') ∧ S.xi = 0 ∧
      S.red.comp j = (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp
        (MvPowerSeries.map j₀) ∧
      (∀ g ∈ q, S.io (j g) ∈ seriesMaximalIdeal (Fin (Fintype.card σ)) S.K') ∧
      (∀ g ∉ q, constantCoeff (S.io (j g)) ≠ 0) ∧
      S.io (C ζ - j z) ∈ seriesMaximalIdeal (Fin (Fintype.card σ)) S.K' ∧
      (∀ i : Fin (Fintype.card σ), (X i : S.BB) ∈
        Ideal.span (S.io '' (j '' (q : Set (MvPowerSeries σ k)))) ⊔
          Ideal.span {S.io (C ζ - j z)}) ∧
      ∃ ta : S.Lam ≃+* S.Lam, (∀ a : PowerSeries S.k, ta (C a) = C a) ∧
        j = ta.toRingHom.comp (specLamMap S j₀) := by
  classical
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  obtain ⟨S₁, j₀, T, hac, hT0, hTA, hTX, hTint⟩ :=
    specSettingZero_exists_point_of_field (algebraMap k (AlgebraicClosure k)) q z hz hinj hfin hG
  have hcc := specSetting_constantCoeff_eq q z hz hfin S₁ j₀ T hT0 hTA hTX hTint
  have hXm := specSetting_X_mem q z hz hG S₁ j₀ T hT0 hTA hTX
  have hE₁ := S₁.io_isExpansion
  obtain ⟨Φ, hΦC, hΦm⟩ := specSettingZero_powerSeries_equiv (D := S₁.Oint)
    ((algebraMap (PowerSeries S₁.k) S₁.Oint).comp PowerSeries.C)
    (fun x => specSettingZero_exists_const S₁.lam_mem_maximalIdeal x) S₁.lamIdeal
    (fun x hx => S₁.exists_pow_mem_lamIdeal hx)
  have hΦC' : ∀ c, Φ.symm (algebraMap (PowerSeries S₁.k) S₁.Oint (PowerSeries.C c)) =
      PowerSeries.C c := fun c => by
    rw [RingEquiv.symm_apply_eq]; exact (hΦC c).symm
  have hΦloc : ∀ x ∈ maximalIdeal S₁.Oint, PowerSeries.constantCoeff (Φ.symm x) = 0 := by
    intro x hx
    rw [hΦm, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, RingEquiv.symm_apply_apply, map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have : IsFractionRing S₁.Oint S₁.K' :=
    integralClosure.isFractionRing_of_finite_extension (A := PowerSeries S₁.k) (LaurentSeries S₁.k)
      S₁.K'
  let ιO : PowerSeries S₁.k →+* LaurentSeries S₁.k := algebraMap _ _
  have hιO : Function.Injective ιO := IsFractionRing.injective _ _
  have hιΦ : Function.Injective (ιO.comp Φ.symm.toRingHom) := hιO.comp Φ.symm.injective
  let Ψ : S₁.K' →+* LaurentSeries S₁.k :=
    IsFractionRing.lift (A := S₁.Oint) (K := S₁.K') (g := ιO.comp Φ.symm.toRingHom) hιΦ
  have hΨ : ∀ x : S₁.Oint, Ψ (x : S₁.K') = ιO (Φ.symm x) := fun x =>
    IsFractionRing.lift_algebraMap (A := S₁.Oint) (K := S₁.K') hιΦ x
  let S : Setting.{u} 0 (Fintype.card σ) :=
    { k := S₁.k
      K' := LaurentSeries S₁.k
      instAlgK := Algebra.id _
      xi := 0
      xi_isIntegral := fun _ => isIntegral_zero
      xi_nonunit := fun _ _ _ h => by simp at h
      centre := Centre.standard (fun _ => 0) (fun _ => le_rfl) }
  have hSio : S.io = MvPowerSeries.map ιO := by
    refine S.isExpansion_eq S.io_isExpansion ⟨fun a => ?_, fun i => ?_, fun g e => ?_⟩
    · rw [MvPowerSeries.map_C]
      try rfl
    · rw [MvPowerSeries.map_X]; simp [S]
    · rw [MvPowerSeries.coeff_map]; exact isIntegral_algebraMap
  have hSinj : Function.Injective S.io := S.io_injective
  let ν : MvPowerSeries (Fin (Fintype.card σ)) S₁.Oint →+* S₁.BB :=
    MvPowerSeries.map (integralClosure (PowerSeries S₁.k) S₁.K').val.toRingHom
  have hν : Function.Injective ν := fun a b h => by
    ext e
    have := congrArg (coeff e) h
    simpa [ν] using this
  let ρ₁ : MvPowerSeries σ k →+* S₁.BB := S₁.io.comp (specLamMap S₁ j₀)
  let Lf : MvPowerSeries σ k → MvPowerSeries (Fin (Fintype.card σ)) S₁.Oint :=
    fun g e => ⟨coeff e (ρ₁ g), hE₁.isIntegral_coeff _ e⟩
  have hνL : ∀ g, ν (Lf g) = ρ₁ g := fun g => by
    ext e : 1
    rw [MvPowerSeries.coeff_map]
    rfl
  let Lh : MvPowerSeries σ k →+* MvPowerSeries (Fin (Fintype.card σ)) S₁.Oint :=
    { toFun := Lf
      map_one' := hν (by rw [hνL, map_one, map_one])
      map_mul' := fun a b => hν (by rw [hνL, map_mul, map_mul, hνL, hνL])
      map_zero' := hν (by rw [hνL, map_zero, map_zero])
      map_add' := fun a b => hν (by rw [hνL, map_add, map_add, hνL, hνL]) }
  let j : MvPowerSeries σ k →+* S.Lam := (MvPowerSeries.map Φ.symm.toRingHom).comp Lh
  have hkey : ∀ g, S.io (j g) = MvPowerSeries.map Ψ (ρ₁ g) := by
    intro g
    rw [hSio, ← hνL g]
    ext e : 1
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    exact (hΨ (coeff e (Lf g))).symm
  let ζ : PowerSeries S₁.k := Φ.symm (algebraMap (PowerSeries S₁.k) S₁.Oint PowerSeries.X)
  have hℓ : S.io (C ζ - j z) =
      MvPowerSeries.map Ψ (S₁.io (C (PowerSeries.X (R := S₁.k)) - specLamMap S₁ j₀ z)) := by
    rw [map_sub, map_sub, hkey, map_sub, hE₁.apply_C, hSio, MvPowerSeries.map_C,
      MvPowerSeries.map_C]
    congr 2
    exact (hΨ _).symm
  have hev : ∀ g, constantCoeff (S.io (j g)) = Ψ (T g) := by
    intro g
    rw [hkey, MvPowerSeries.constantCoeff_map]
    exact congrArg Ψ (hcc g)
  have hjC : ∀ c : k, j (C c) = C (PowerSeries.C (j₀ c)) := by
    intro c
    apply hSinj
    rw [hkey, hSio, MvPowerSeries.map_C]
    have h2 : specLamMap S₁ j₀ (C c) = C (PowerSeries.C (j₀ c)) := by simp [specLamMap]
    simp only [ρ₁, RingHom.comp_apply, h2, hE₁.apply_C, MvPowerSeries.map_C]
    congr 1
    exact (hΨ (algebraMap (PowerSeries S₁.k) S₁.Oint (PowerSeries.C (j₀ c)))).trans
      (by rw [hΦC'])
  have hjX : ∀ s, j (X s) = C (Φ.symm (S₁.xiO (Fintype.equivFin σ s))) +
      X (Fintype.equivFin σ s) := by
    intro s
    apply hSinj
    rw [hkey, hSio]
    have h2 : specLamMap S₁ j₀ (X s) = X (Fintype.equivFin σ s) := by simp [specLamMap]
    have h3 : Ψ (S₁.xi (Fintype.equivFin σ s)) =
        ιO (Φ.symm (S₁.xiO (Fintype.equivFin σ s))) := hΨ (S₁.xiO (Fintype.equivFin σ s))
    simp only [ρ₁, RingHom.comp_apply, h2, hE₁.apply_X, map_add, MvPowerSeries.map_C,
      MvPowerSeries.map_X, h3]
  have hXdvd : ∀ t : PowerSeries S₁.k, PowerSeries.constantCoeff t = 0 →
      t ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S₁.k)) := fun t ht => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    exact ht
  let ξ' : Fin (Fintype.card σ) → PowerSeries S₁.k := fun i => Φ.symm (S₁.xiO i)
  have hξ' : ∀ i, PowerSeries.constantCoeff (ξ' i) = 0 := fun i =>
    hΦloc _ (S₁.xiO_mem_maximalIdeal i)
  obtain ⟨τ₁, hτ₁C, hτ₁X⟩ := AdicSubst.exists_ringHom (σ := Fin (Fintype.card σ))
    (τ := Fin (Fintype.card σ)) (A := PowerSeries S₁.k)
    (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S₁.k)) (fun i => C (ξ' i) + X i)
    (fun i => ⟨1, by rw [pow_one]; exact hXdvd _ (by simp [hξ' i])⟩)
  obtain ⟨τ₂, hτ₂C, hτ₂X⟩ := AdicSubst.exists_ringHom (σ := Fin (Fintype.card σ))
    (τ := Fin (Fintype.card σ)) (A := PowerSeries S₁.k)
    (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S₁.k)) (fun i => X i - C (ξ' i))
    (fun i => ⟨1, by rw [pow_one]; exact hXdvd _ (by simp [hξ' i])⟩)
  have hτ₁C' : ∀ r, τ₁ (C r) = C r := fun r => by rw [hτ₁C]; rfl
  have hτ₂C' : ∀ r, τ₂ (C r) = C r := fun r => by rw [hτ₂C]; rfl
  have h21 : τ₂.comp τ₁ = RingHom.id _ :=
    (AdicSubst.ringHom_eq_of_isHausdorff (Ideal.span {PowerSeries.X}) (RingHom.id _)
      (τ₂.comp τ₁) (fun r => by simp [hτ₁C', hτ₂C'])
      (fun i => by simp [hτ₁X, hτ₂X, hτ₂C']) (fun i => ⟨1, by simp⟩)).symm
  have h12 : τ₁.comp τ₂ = RingHom.id _ :=
    (AdicSubst.ringHom_eq_of_isHausdorff (Ideal.span {PowerSeries.X}) (RingHom.id _)
      (τ₁.comp τ₂) (fun r => by simp [hτ₁C', hτ₂C'])
      (fun i => by simp [hτ₁X, hτ₂X, hτ₁C']) (fun i => ⟨1, by simp⟩)).symm
  have hjta : j = τ₁.comp (specLamMap S j₀) := by
    refine AdicSubst.ringHom_eq_of_isHausdorff (Ideal.span {PowerSeries.X}) j
      (τ₁.comp (specLamMap S j₀)) (fun c => ?_) (fun s => ?_) (fun s => ⟨1, ?_⟩)
    · have h2 : specLamMap S j₀ (C c) = C (PowerSeries.C (j₀ c)) := by simp [specLamMap]
      show j (C c) = τ₁ (specLamMap S j₀ (C c))
      rw [h2, hτ₁C', hjC]
    · have h2 : specLamMap S j₀ (X s) = X (Fintype.equivFin σ s) := by simp [specLamMap]
      show j (X s) = τ₁ (specLamMap S j₀ (X s))
      rw [h2, hτ₁X, hjX]
    · rw [pow_one, hjX]
      exact hXdvd _ (by simp; exact hξ' (Fintype.equivFin σ s))
  refine ⟨S, j₀, j, ζ, Function.bijective_id, rfl, ?_, fun g hg => ?_, fun g hg => ?_, ?_,
    fun i => ?_, ⟨RingEquiv.ofRingHom τ₁ τ₂ h12 h21, fun a => hτ₁C' a, hjta.trans (RingHom.ext fun _ => rfl)⟩⟩
  · refine AdicSubst.ringHom_eq_of_isNilpotent (S.red.comp j)
      ((renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp
        (MvPowerSeries.map j₀)) ?_ ?_ ?_
    · intro c
      rw [RingHom.comp_apply, hjC]
      simp [Setting.red]
    · intro s
      rw [RingHom.comp_apply, hjX]
      simp [Setting.red, hΦloc _ (S₁.xiO_mem_maximalIdeal _)]
    · intro s
      rw [RingHom.comp_apply, hjX]
      simp [Setting.red, hΦloc _ (S₁.xiO_mem_maximalIdeal _)]
  · rw [mem_seriesMaximalIdeal, hev, (hT0 g).mpr hg, map_zero]
  · rw [hev]
    exact fun h => hg ((hT0 g).mp ((map_eq_zero_iff Ψ Ψ.injective).mp h))
  · rw [mem_seriesMaximalIdeal, hℓ, MvPowerSeries.constantCoeff_map, map_sub, map_sub,
      hcc, hE₁.apply_C, constantCoeff_C]
    rw [← specSetting_specZMap_X z hz, hTA, PowerSeries.map_X, sub_self, map_zero]
  · have h := Ideal.mem_map_of_mem (MvPowerSeries.map Ψ) (hXm i)
    rw [MvPowerSeries.map_X, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, ← hℓ] at h
    convert h using 3
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, (hkey g).symm⟩
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, hkey g⟩

end Main

end LargeCharacteristic.CharZero

end
