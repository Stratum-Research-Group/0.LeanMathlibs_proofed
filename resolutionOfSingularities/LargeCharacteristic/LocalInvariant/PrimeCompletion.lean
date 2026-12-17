import LargeCharacteristic.Invariant.Specialization
import LargeCharacteristic.SeriesParameters
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.PowerSeriesRing

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

namespace LocalInvariant

universe u

private theorem primeCompletion_mem_pow_iff {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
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

private theorem primeCompletion_mem_map_pow_iff {V : Type*} [CommRing V] [IsDomain V]
    (q : Ideal V) [q.IsPrime] (j : ℕ) (a : V) :
    algebraMap V (Localization.AtPrime q) a ∈ maximalIdeal (Localization.AtPrime q) ^ j ↔
      ∃ s ∉ q, s * a ∈ q ^ j := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  constructor
  · intro h
    obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, hxs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mp h
    refine ⟨s, hs, ?_⟩
    have e1 : algebraMap V (Localization.AtPrime q) (s * a) = algebraMap V (Localization.AtPrime q) x := by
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

theorem primeCompletion_exists {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime] :
    ∃ (κ : Type u) (_ : Field κ) (_ : CharP κ p) (m : ℕ)
      (θ : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin m) κ),
      MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) κ) q θ ∧ θ.Flat ∧
        (m : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ q) = n := by
  classical
  have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  have hreg : IsRegularRing (MvPowerSeries (Fin n) k) := mvPowerSeries_isRegularRing (k := k) (Fin n)
  have hLreg : IsRegularLocalRing (Localization.AtPrime q) :=
    hreg.isRegularLocalRing_localization q
  have hL : IsLocalCompletion (algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) :=
    isLocalCompletion_adicCompletion (Localization.AtPrime q)
  let F : MvPowerSeries (Fin n) k →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) :=
    (algebraMap (Localization.AtPrime q) _).comp (algebraMap _ (Localization.AtPrime q))
  have hLchar : CharP (Localization.AtPrime q) p :=
    charP_of_injective_ringHom ((algebraMap _ (Localization.AtPrime q)).comp (MvPowerSeries.C : k →+* MvPowerSeries (Fin n) k)).injective p
  have hAnoeth := completion_isNoetherianRing (Localization.AtPrime q) p
  have hAreg : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :=
    (completion_isRegularLocalRing_iff (Localization.AtPrime q) p).mpr hLreg
  have hAcomp := hL.isAdicComplete
  have hAchar : CharP (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) p :=
    charP_of_injective_ringHom (F.comp (MvPowerSeries.C : k →+* MvPowerSeries (Fin n) k)).injective p
  have hRchar : CharP (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q))) p :=
    charP_of_injective_ringHom ((residue _).comp (F.comp (MvPowerSeries.C : k →+* MvPowerSeries (Fin n) k))).injective p
  obtain ⟨m, hdim, ⟨e⟩⟩ := exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing (p := p)
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
  let θ := e.symm.toRingHom.comp F
  have heθ : ∀ a, e (θ a) = F a := fun a => e.apply_symm_apply _
  have hmem : ∀ (j : ℕ) (y : MvPowerSeries (Fin m) _),
      y ∈ seriesMaximalIdeal (Fin m) _ ^ j ↔ e y ∈ maximalIdeal _ ^ j := fun j y => by
    rw [seriesMaximalIdeal_eq, primeCompletion_mem_pow_iff]
  have hθmem : ∀ (j : ℕ) (a : MvPowerSeries (Fin n) k),
      θ a ∈ seriesMaximalIdeal (Fin m) _ ^ j ↔ ∃ s ∉ q, s * a ∈ q ^ j := fun j a => by
    rw [hmem, heθ, ← primeCompletion_mem_map_pow_iff q j a, ← hL.comap_pow j, Ideal.mem_comap]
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
    have e1 : F s * e y - F a = F s * (e y - algebraMap _ _ (IsLocalization.mk' (Localization.AtPrime q) a s)) := by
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
  · have h1 := completion_ringKrullDim (Localization.AtPrime q) p
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
    have h3 := mvPowerSeries_height_add_ringKrullDim_quotient (k := k) (Fin n) q
    rw [← hdim, h1, h2]
    simpa using h3

section Properties

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {k κ : Type*} [Field k] [Field κ]
  {q : Ideal (MvPowerSeries σ k)} [q.IsPrime] {θ : MvPowerSeries σ k →+* MvPowerSeries τ κ}

private theorem primeCompletion_isUnit
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) {s : MvPowerSeries σ k}
    (hs : s ∉ q) : IsUnit (θ s) := by
  by_contra h
  apply hs
  rw [← hθ.1, Ideal.mem_comap, seriesMaximalIdeal_eq]
  exact (IsLocalRing.mem_maximalIdeal _).mpr h

private theorem primeCompletion_map_pow_le {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (β : A →+* B) [IsLocalHom β] (n : ℕ) {z : A}
    (hz : z ∈ maximalIdeal A ^ n) : β z ∈ maximalIdeal B ^ n := by
  have hm : (maximalIdeal A).map β ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => ((IsLocalRing.mem_maximalIdeal _).mp hx) (isUnit_of_map_unit β x hu)
  have h := Ideal.mem_map_of_mem β hz
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hm n h

theorem primeCompletion_injective
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) :
    Function.Injective θ := by
  have : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hmem : ∀ n : ℕ, algebraMap _ (Localization.AtPrime q) a ∈
      maximalIdeal (Localization.AtPrime q) ^ n := by
    intro n
    obtain ⟨s, hs, hsa⟩ := ((hθ.2 n).2 a).mp (by rw [ha]; exact zero_mem _)
    have h1 : algebraMap _ (Localization.AtPrime q) (s * a) ∈
        maximalIdeal (Localization.AtPrime q) ^ n := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hsa
    have hu : IsUnit (algebraMap _ (Localization.AtPrime q) s) :=
      IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)
    rwa [map_mul, Ideal.unit_mul_mem_iff_mem _ hu] at h1
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (Localization.AtPrime q))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h0 : algebraMap _ (Localization.AtPrime q) a = 0 := by
    have h : algebraMap _ (Localization.AtPrime q) a ∈
        ⨅ n : ℕ, maximalIdeal (Localization.AtPrime q) ^ n := Ideal.mem_iInf.mpr hmem
    rw [hbot] at h
    exact h
  exact IsLocalization.injective (M := q.primeCompl) (Localization.AtPrime q)
    q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)

theorem primeCompletion_map_eq
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) :
    q.map θ = seriesMaximalIdeal τ κ := by
  have hle : q.map θ ≤ seriesMaximalIdeal τ κ := Ideal.map_le_iff_le_comap.mpr hθ.1.ge
  refine le_antisymm hle ?_
  have hfg : (seriesMaximalIdeal τ κ).FG := IsNoetherian.noetherian _
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := seriesMaximalIdeal τ κ) hfg ?_ ?_
  · rw [seriesMaximalIdeal_eq, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · intro y hy
    obtain ⟨a, s, hs, h⟩ := (hθ.2 2).1 y
    have hu := primeCompletion_isUnit hθ hs
    have ha : θ a ∈ seriesMaximalIdeal τ κ := by
      have e : θ s * y - (θ s * y - θ a) = θ a := by ring
      rw [← e]
      exact sub_mem (Ideal.mul_mem_left _ _ hy) (Ideal.pow_le_self two_ne_zero h)
    have haq : a ∈ q := by rw [← hθ.1]; exact ha
    have hy' : θ s * y ∈ q.map θ ⊔ seriesMaximalIdeal τ κ • seriesMaximalIdeal τ κ := by
      have e : θ s * y = θ a + (θ s * y - θ a) := by ring
      rw [e]
      refine Submodule.add_mem_sup (Ideal.mem_map_of_mem _ haq) ?_
      rwa [smul_eq_mul, ← pow_two]
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hy'

theorem primeCompletion_lift
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ)
    {B : Type*} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (r : MvPowerSeries σ k →+* B) (hq : ∀ g ∈ q, r g ∈ maximalIdeal B)
    (hu : ∀ g ∉ q, IsUnit (r g)) :
    ∃ β : MvPowerSeries τ κ →+* B, β.comp θ = r ∧ IsLocalHom β := by
  classical
  have hψu : ∀ (n : ℕ) (s : q.primeCompl),
      IsUnit (((Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n)).comp θ) s) :=
    fun n s => by
      rw [RingHom.comp_apply]
      exact (primeCompletion_isUnit hθ s.2).map _
  let ψ : ∀ n : ℕ, Localization.AtPrime q →+* MvPowerSeries τ κ ⧸ seriesMaximalIdeal τ κ ^ n :=
    fun n => IsLocalization.lift (M := q.primeCompl) (hψu n)
  have hru : ∀ s : q.primeCompl, IsUnit (r s) := fun s => hu s s.2
  let R : Localization.AtPrime q →+* B := IsLocalization.lift (M := q.primeCompl) hru
  let ρ : ∀ n : ℕ, Localization.AtPrime q →+* B ⧸ maximalIdeal B ^ n :=
    fun n => (Ideal.Quotient.mk (maximalIdeal B ^ n)).comp R
  have hψsurj : ∀ n, Function.Surjective (ψ n) := by
    intro n y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, s, hs, h⟩ := (hθ.2 n).1 y
    refine ⟨IsLocalization.mk' (Localization.AtPrime q) a (⟨s, hs⟩ : q.primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    simp only [RingHom.comp_apply]
    rw [← map_mul, Ideal.Quotient.eq, ← neg_sub]
    exact neg_mem h
  have hker : ∀ n, RingHom.ker (ψ n) ≤ RingHom.ker (ρ n) := by
    intro n z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have h1 : (Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n)) (θ a) = 0 := by
      have h := (IsLocalization.lift_mk'_spec (hψu n) a 0 s).mp hz
      simpa using h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    obtain ⟨s', hs', hsa⟩ := ((hθ.2 n).2 a).mp h1
    have h2 : r (s' * a) ∈ maximalIdeal B ^ n := by
      have hle : (q ^ n).map r ≤ maximalIdeal B ^ n := by
        rw [Ideal.map_pow]
        have hm : q.map r ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.mpr fun g hg => hq g hg
        exact Ideal.pow_right_mono hm n
      exact hle (Ideal.mem_map_of_mem r hsa)
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (hu s' hs')] at h2
    have h3 : r a = r s * R (IsLocalization.mk' (Localization.AtPrime q) a s) :=
      (IsLocalization.lift_mk'_spec hru a _ s).mp rfl
    rw [h3] at h2
    show (Ideal.Quotient.mk (maximalIdeal B ^ n)) (R (IsLocalization.mk' _ a s)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.unit_mul_mem_iff_mem _ (hru s)).mp h2
  let f : ∀ n : ℕ, MvPowerSeries τ κ →+* B ⧸ maximalIdeal B ^ n := fun n =>
    ((ψ n).liftOfRightInverse (Function.surjInv (hψsurj n))
      (Function.rightInverse_surjInv (hψsurj n)) ⟨ρ n, hker n⟩).comp
      (Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n))
  have hf_spec : ∀ (n : ℕ) (z : Localization.AtPrime q) (y : MvPowerSeries τ κ),
      ψ n z = Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n) y → f n y = ρ n z := by
    intro n z y hzy
    show ((ψ n).liftOfRightInverse (Function.surjInv (hψsurj n))
      (Function.rightInverse_surjInv (hψsurj n)) ⟨ρ n, hker n⟩)
        (Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n) y) = ρ n z
    rw [← hzy, RingHom.liftOfRightInverse_comp_apply]
  have hψ_alg : ∀ (n : ℕ) (a : MvPowerSeries σ k),
      ψ n (algebraMap _ (Localization.AtPrime q) a) =
        Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ n) (θ a) := by
    intro n a
    simp only [ψ, IsLocalization.lift_eq, RingHom.comp_apply]
  have hρ_alg : ∀ (n : ℕ) (a : MvPowerSeries σ k),
      ρ n (algebraMap _ (Localization.AtPrime q) a) = Ideal.Quotient.mk (maximalIdeal B ^ n) (r a) := by
    intro n a
    simp only [ρ, R, IsLocalization.lift_eq, RingHom.comp_apply]
  have hcompat : ∀ {a b : ℕ} (hle : a ≤ b),
      (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp (f b) = f a := by
    intro a b hle
    refine RingHom.ext fun y => ?_
    obtain ⟨z, hz⟩ := hψsurj b (Ideal.Quotient.mk _ y)
    have hψab : ψ a = (Ideal.Quotient.factorPow (seriesMaximalIdeal τ κ) hle).comp (ψ b) := by
      refine IsLocalization.ringHom_ext q.primeCompl (RingHom.ext fun x => ?_)
      simp only [RingHom.comp_apply, hψ_alg]
      rfl
    have hza : ψ a z = Ideal.Quotient.mk (seriesMaximalIdeal τ κ ^ a) y := by
      rw [hψab, RingHom.comp_apply, hz]
      rfl
    rw [RingHom.comp_apply, hf_spec b z y hz, hf_spec a z y hza]
    rfl
  let β : MvPowerSeries τ κ →+* B := IsAdicComplete.liftRingHom (maximalIdeal B) f hcompat
  have hβ : ∀ (n : ℕ) (y : MvPowerSeries τ κ),
      Ideal.Quotient.mk (maximalIdeal B ^ n) (β y) = f n y := fun n y =>
    IsAdicComplete.mk_liftRingHom (maximalIdeal B) f hcompat n y
  refine ⟨β, ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, RingHom.comp_apply, hβ,
      hf_spec n _ (θ a) (hψ_alg n a), hρ_alg]
  · refine ⟨fun y hy => ?_⟩
    by_contra hy'
    have hym : y ∈ seriesMaximalIdeal τ κ := by
      rw [seriesMaximalIdeal_eq]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hy'
    have h0 : Ideal.Quotient.mk (maximalIdeal B ^ 1) (β y) = 0 := by
      rw [hβ, hf_spec 1 0 y, map_zero]
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact hym
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one] at h0
    exact ((IsLocalRing.mem_maximalIdeal _).mp h0) hy

theorem primeCompletion_hom_ext
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ)
    {B : Type*} [CommRing B] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
    (β₁ β₂ : MvPowerSeries τ κ →+* B) [IsLocalHom β₁] [IsLocalHom β₂]
    (h : β₁.comp θ = β₂.comp θ) : β₁ = β₂ := by
  refine RingHom.ext fun y => ?_
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, s, hs, hy⟩ := (hθ.2 n).1 y
  rw [seriesMaximalIdeal_eq] at hy
  have hu : IsUnit (β₁ (θ s)) := (primeCompletion_isUnit hθ hs).map β₁
  have h1 := primeCompletion_map_pow_le β₁ n hy
  have h2 := primeCompletion_map_pow_le β₂ n hy
  have hs' : β₂ (θ s) = β₁ (θ s) := (RingHom.congr_fun h s).symm
  have ha' : β₂ (θ a) = β₁ (θ a) := (RingHom.congr_fun h a).symm
  rw [map_sub, map_mul] at h1 h2
  rw [hs', ha'] at h2
  have h3 := sub_mem h1 h2
  have e : β₁ (θ s) * β₁ y - β₁ (θ a) - (β₁ (θ s) * β₂ y - β₁ (θ a)) =
      β₁ (θ s) * (β₁ y - β₂ y) := by ring
  rw [e] at h3
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h3

end Properties

end LocalInvariant

end LargeCharacteristic

end
