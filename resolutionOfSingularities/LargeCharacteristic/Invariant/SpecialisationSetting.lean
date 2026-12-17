import LargeCharacteristic.Invariant.SpecialisationCG
import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.Foundations.SeparablePoint

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries LimitLemma

universe u

variable {p : ℕ} {σ : Type*} {k : Type u} [Fintype σ] [Field k]

def specLamMap (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) :
    MvPowerSeries σ k →+* S.Lam :=
  (renameEquiv (PowerSeries S.k) (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp
    (MvPowerSeries.map ((PowerSeries.C (R := S.k)).comp j₀))

theorem specSetting_sub_eq_mul {k k₁ : Type*} [Field k] [Field k₁] (j₀ : k →+* k₁)
    (a : PowerSeries k) :
    PowerSeries.C (PowerSeries.map j₀ a) - PowerSeries.map (PowerSeries.C.comp j₀) a =
      (PowerSeries.C (PowerSeries.X (R := k₁)) - PowerSeries.X) *
        PowerSeries.mk (fun m => PowerSeries.mk fun i => j₀ (PowerSeries.coeff (i + m + 1) a)) := by
  ext m i
  rcases m with _ | m <;> rcases i with _ | i <;>
    simp [sub_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
      -PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_C, PowerSeries.coeff_zero_X_mul, add_assoc, add_comm,
      add_left_comm]

private theorem specSetting_cut {σ k : Type*} [Field k] (s : σ) (K : ℕ) (g : MvPowerSeries σ k) :
    ∃ h : MvPowerSeries σ k, ∀ d, coeff d (g - X s ^ K * h) = if d s < K then coeff d g else 0 := by
  classical
  let r : MvPowerSeries σ k := fun d => if d s < K then coeff d g else 0
  have hr : ∀ d, coeff d r = if d s < K then coeff d g else 0 := fun d => rfl
  have hdvd : X s ^ K ∣ g - r := by
    rw [MvPowerSeries.X_pow_dvd_iff]
    intro d hd
    simp [hr, hd]
  obtain ⟨h, hh⟩ := hdvd
  refine ⟨h, fun d => ?_⟩
  rw [← hh, sub_sub_cancel, hr]

private theorem specSetting_trunc_aux {σ k : Type*} [Field k] (K : ℕ) (T : Finset σ)
    (g : MvPowerSeries σ k) :
    ∃ r : MvPowerSeries σ k, g - r ∈ Ideal.span (Set.range fun s => (X s : MvPowerSeries σ k) ^ K) ∧
      ∀ d : σ →₀ ℕ, (∃ s ∈ T, K ≤ d s) → coeff d r = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨g, by simp, by simp⟩
  | insert s T hs ih =>
    obtain ⟨r, hr, hr0⟩ := ih
    obtain ⟨h, hh⟩ := specSetting_cut s K r
    refine ⟨r - X s ^ K * h, ?_, ?_⟩
    · have : g - (r - X s ^ K * h) = (g - r) + X s ^ K * h := by ring
      rw [this]
      exact Ideal.add_mem _ hr (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩))
    · rintro d ⟨t, ht, hKt⟩
      rw [hh]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simp [not_lt.mpr hKt]
      · rw [hr0 d ⟨t, ht, hKt⟩]; simp

theorem specSetting_exists_poly {σ k : Type*} [Fintype σ] [Field k] (K : ℕ)
    (g : MvPowerSeries σ k) :
    ∃ P : MvPolynomial σ k,
      g - (P : MvPowerSeries σ k) ∈ Ideal.span (Set.range fun s => (X s : MvPowerSeries σ k) ^ K) := by
  classical
  obtain ⟨r, hr, hr0⟩ := specSetting_trunc_aux K Finset.univ g
  refine ⟨MvPowerSeries.trunc' k (Finsupp.equivFunOnFinite.symm fun _ => K) r, ?_⟩
  convert hr using 2
  ext d
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
  split_ifs with hd
  · rfl
  · rw [Finsupp.le_def] at hd
    simp only [not_forall, not_le] at hd
    obtain ⟨s, hs⟩ := hd
    exact (hr0 d ⟨s, Finset.mem_univ _, by simpa using hs.le⟩).symm

theorem specSetting_specZMap_X {σ k : Type*} [Fintype σ] [Field k] (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0) : specZMap z hz PowerSeries.X = z := by
  simp [specZMap, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hz)]

theorem specSetting_specZMap_C {σ k : Type*} [Fintype σ] [Field k] (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0) (c : k) : specZMap z hz (PowerSeries.C c) = C c := by
  simp [specZMap, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

theorem specSetting_pow_mem {σ k : Type*} [Fintype σ] [Field k] (q : Ideal (MvPowerSeries σ k))
    [q.IsPrime] (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite) (s : σ) :
    ∃ M : ℕ, (X s : MvPowerSeries σ k) ^ M ∈ q ⊔ Ideal.span {z} := by
  classical
  let := ((Ideal.Quotient.mk q).comp (specZMap z hz)).toAlgebra
  have : Module.Finite (PowerSeries k) (MvPowerSeries σ k ⧸ q) := hfin
  have hrad : (X s : MvPowerSeries σ k) ∈ (q ⊔ Ideal.span {z}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hJP, hP⟩
    have hqP : q ≤ P := le_sup_left.trans hJP
    have hzP : z ∈ P := hJP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self z))
    have hP' : (P.map (Ideal.Quotient.mk q)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hcomap : (P.map (Ideal.Quotient.mk q)).comap (algebraMap (PowerSeries k)
        (MvPowerSeries σ k ⧸ q)) = IsLocalRing.maximalIdeal (PowerSeries k) := by
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top
      · rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_le, Set.singleton_subset_iff]
        show (Ideal.Quotient.mk q) (specZMap z hz PowerSeries.X) ∈ P.map (Ideal.Quotient.mk q)
        rw [specSetting_specZMap_X]
        exact Ideal.mem_map_of_mem _ hzP
    have : ((P.map (Ideal.Quotient.mk q)).comap (algebraMap (PowerSeries k)
        (MvPowerSeries σ k ⧸ q))).IsMaximal := by
      rw [hcomap]; exact IsLocalRing.maximalIdeal.isMaximal _
    have hmax : (P.map (Ideal.Quotient.mk q)).IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := PowerSeries k) _ inferInstance
    have hPeq : P = (P.map (Ideal.Quotient.mk q)).comap (Ideal.Quotient.mk q) := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hqP]
    have : P.IsMaximal := by
      rw [hPeq]; exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    rw [IsLocalRing.eq_maximalIdeal this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨M, hM⟩ := hrad
  exact ⟨M, hM⟩

theorem specSetting_mem_subring {σ k : Type*} [Fintype σ] [Field k] (q : Ideal (MvPowerSeries σ k))
    [q.IsPrime] (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite) {Ω : Type*} [CommRing Ω]
    (F : Subring Ω) (ψ : (MvPowerSeries σ k ⧸ q) →+* Ω)
    (hA : ∀ a, ψ (Ideal.Quotient.mk q (specZMap z hz a)) ∈ F)
    (hX : ∀ s, ψ (Ideal.Quotient.mk q (X s)) ∈ F) (g : MvPowerSeries σ k) :
    ψ (Ideal.Quotient.mk q g) ∈ F := by
  classical
  let := ((Ideal.Quotient.mk q).comp (specZMap z hz)).toAlgebra
  have : Module.Finite (PowerSeries k) (MvPowerSeries σ k ⧸ q) := hfin
  let C₀ : Submodule (PowerSeries k) (MvPowerSeries σ k ⧸ q) :=
    { carrier := {c | ψ c ∈ F}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add]; exact F.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact F.zero_mem
      smul_mem' := fun a c hc => by
        simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul]
        exact F.mul_mem (hA a) hc }
  have hpoly : ∀ P : MvPolynomial σ k, ψ (Ideal.Quotient.mk q (P : MvPowerSeries σ k)) ∈ F := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C, ← specSetting_specZMap_C z hz c]; exact hA _
    | add P Q hP hQ => simpa [MvPolynomial.coe_add] using F.add_mem hP hQ
    | mul_X P s hP => simpa [MvPolynomial.coe_mul, MvPolynomial.coe_X] using F.mul_mem hP (hX s)
  choose Ms hMs using fun s => specSetting_pow_mem q z hz hfin s
  have hM : ∀ s, (X s : MvPowerSeries σ k) ^ (∑ t, Ms t) ∈ q ⊔ Ideal.span {z} := fun s => by
    have hle : Ms s ≤ ∑ t, Ms t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    rw [← Nat.add_sub_cancel' hle, pow_add]
    exact Ideal.mul_mem_right _ _ (hMs s)
  have key : ∀ n : ℕ, ∃ (P : MvPolynomial σ k) (h : MvPowerSeries σ k),
      g - P - z ^ n * h ∈ q := by
    intro n
    obtain ⟨P, hP⟩ := specSetting_exists_poly ((∑ t, Ms t) * (1 + n)) g
    have hle : Ideal.span (Set.range fun s => (X s : MvPowerSeries σ k) ^ ((∑ t, Ms t) * (1 + n)))
        ≤ q ⊔ Ideal.span {z ^ n} := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      have h1 : (X s : MvPowerSeries σ k) ^ ((∑ t, Ms t) * (1 + n)) ∈
          (q ⊔ Ideal.span {z}) ^ (1 + n) := by
        rw [pow_mul]; exact Ideal.pow_mem_pow (hM s) _
      have h2 := Ideal.sup_pow_add_le_pow_sup_pow (I := q) (J := Ideal.span {z}) (n := 1) (m := n) h1
      rwa [pow_one, Ideal.span_singleton_pow] at h2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hP)
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine ⟨P, h, ?_⟩
    have : g - P - z ^ n * h = a := by linear_combination -hab
    rw [this]; exact ha
  have hXmem : (PowerSeries.X : PowerSeries k) ∈ IsLocalRing.maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.mem_span_singleton_self _
  have hmem : Submodule.Quotient.mk (p := C₀) (Ideal.Quotient.mk q g) ∈
      (⨅ n : ℕ, (IsLocalRing.maximalIdeal (PowerSeries k)) ^ n •
        (⊤ : Submodule (PowerSeries k) ((MvPowerSeries σ k ⧸ q) ⧸ C₀))) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨P, h, hq'⟩ := key n
    have hX' : algebraMap (PowerSeries k) (MvPowerSeries σ k ⧸ q) (PowerSeries.X ^ n) =
        Ideal.Quotient.mk q (z ^ n) := by
      show (Ideal.Quotient.mk q) (specZMap z hz (PowerSeries.X ^ n)) = _
      rw [map_pow, specSetting_specZMap_X]
    have hg : Ideal.Quotient.mk q g = Ideal.Quotient.mk q (P : MvPowerSeries σ k) +
        (PowerSeries.X ^ n : PowerSeries k) • Ideal.Quotient.mk q h := by
      rw [Algebra.smul_def, hX', ← map_mul, ← map_add, Ideal.Quotient.eq]
      convert hq' using 1; ring
    rw [hg, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr (hpoly P), zero_add,
      Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hXmem n) Submodule.mem_top
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _
    (IsLocalRing.maximalIdeal.isMaximal (PowerSeries k)).ne_top] at hmem
  exact (Submodule.Quotient.mk_eq_zero C₀).mp ((Submodule.mem_bot _).mp hmem)

theorem specSetting_exists_embedding {σ k : Type*} [Fintype σ] [Field k]
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite) {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] (f₀ : PowerSeries k →+* Ω) (hf₀ : Function.Injective f₀) :
    ∃ ψ : (MvPowerSeries σ k ⧸ q) →+* Ω, Function.Injective ψ ∧
      ∀ a, ψ (Ideal.Quotient.mk q (specZMap z hz a)) = f₀ a := by
  let := ((Ideal.Quotient.mk q).comp (specZMap z hz)).toAlgebra
  let := f₀.toAlgebra
  have : Module.Finite (PowerSeries k) (MvPowerSeries σ k ⧸ q) := hfin
  have : Module.IsTorsionFree (PowerSeries k) (MvPowerSeries σ k ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.IsTorsionFree (PowerSeries k) Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hf₀
  let ψ : (MvPowerSeries σ k ⧸ q) →ₐ[PowerSeries k] Ω := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, ?_, fun a => ψ.commutes a⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := PowerSeries k)
  ext a
  simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
  constructor
  · intro h
    apply hf₀
    rw [map_zero, ← h]
    exact (ψ.commutes a).symm
  · rintro rfl; simp

theorem specSetting_isSeparable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {x : Ω}
    (hx : IsIntegral K x) {P : Polynomial K} (hP : Polynomial.aeval x P = 0)
    (hP' : Polynomial.aeval x (Polynomial.derivative P) ≠ 0) : IsSeparable K x := by
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hx)]
  intro hd
  obtain ⟨h, hh⟩ := minpoly.dvd K x hP
  apply hP'
  rw [hh, Polynomial.derivative_mul, hd]
  simp [minpoly.aeval]

theorem specSetting_eq_zero_of_forall_dvd {k₁ L : Type*} [Field k₁] [Field L]
    [Algebra (LaurentSeries k₁) L] [Algebra (PowerSeries k₁) L]
    [IsScalarTower (PowerSeries k₁) (LaurentSeries k₁) L] [FiniteDimensional (LaurentSeries k₁) L]
    [Algebra.IsSeparable (LaurentSeries k₁) L] {d : L}
    (hd : ∀ N : ℕ, ∃ w : L, IsIntegral (PowerSeries k₁) w ∧
      d = algebraMap (PowerSeries k₁) L PowerSeries.X ^ N * w) : d = 0 := by
  have hnorm : ∀ w : L, IsIntegral (PowerSeries k₁) w → ∃ r : PowerSeries k₁,
      algebraMap (PowerSeries k₁) (LaurentSeries k₁) r = Algebra.norm (LaurentSeries k₁) w :=
    fun w hw => IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm _ hw)
  obtain ⟨w₀, hw₀, hd₀⟩ := hd 0
  rw [pow_zero, one_mul] at hd₀
  subst hd₀
  obtain ⟨r₀, hr₀⟩ := hnorm d hw₀
  have hdeg : 0 < Module.finrank (LaurentSeries k₁) L := Module.finrank_pos
  have hr₀d : ∀ N, (PowerSeries.X : PowerSeries k₁) ^ N ∣ r₀ := by
    intro N
    obtain ⟨w, hw, hdw⟩ := hd N
    obtain ⟨r, hr⟩ := hnorm w hw
    have h1 : algebraMap (PowerSeries k₁) (LaurentSeries k₁) r₀ = algebraMap _ _
        ((PowerSeries.X : PowerSeries k₁) ^ (N * Module.finrank (LaurentSeries k₁) L) * r) := by
      rw [hr₀, hdw, map_mul, map_pow,
        IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁) L,
        Algebra.norm_algebraMap, ← hr, map_mul, map_pow]
      ring
    rw [IsFractionRing.injective (PowerSeries k₁) (LaurentSeries k₁) h1]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_mul_of_pos_right N hdeg)) _
  have hr₀0 : r₀ = 0 := by
    ext m
    have := hr₀d (m + 1)
    rw [PowerSeries.X_pow_dvd_iff] at this
    simpa using this m (Nat.lt_succ_self m)
  have : Algebra.norm (LaurentSeries k₁) d = 0 := by rw [← hr₀, hr₀0, map_zero]
  exact Algebra.norm_eq_zero_iff.mp this

theorem specSetting_not_isIntegral_of_mul_eq_one {k₁ L : Type*} [Field k₁] [Field L]
    [Algebra (LaurentSeries k₁) L] [Algebra (PowerSeries k₁) L]
    [IsScalarTower (PowerSeries k₁) (LaurentSeries k₁) L] {y : L}
    (hy : algebraMap (PowerSeries k₁) L PowerSeries.X * y = 1) :
    ¬ IsIntegral (PowerSeries k₁) y := by
  intro hint
  set lam : LaurentSeries k₁ := algebraMap (PowerSeries k₁) (LaurentSeries k₁) PowerSeries.X
  have hlam : lam ≠ 0 := by
    intro h
    apply PowerSeries.X_ne_zero (R := k₁)
    exact IsFractionRing.injective (PowerSeries k₁) (LaurentSeries k₁) (by rw [map_zero]; exact h)
  rw [IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁) L] at hy
  have hy' : y = algebraMap (LaurentSeries k₁) L lam⁻¹ := by
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hy
  have h2 : IsIntegral (PowerSeries k₁) lam⁻¹ := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (PowerSeries k₁) (LaurentSeries k₁) L)
      (algebraMap (LaurentSeries k₁) L).injective]
    rw [IsScalarTower.coe_toAlgHom', ← hy']
    exact hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have hXr : PowerSeries.X * r = 1 := IsFractionRing.injective (PowerSeries k₁) (LaurentSeries k₁)
    (by rw [map_mul, hr, map_one]; exact mul_inv_cancel₀ hlam)
  have hu : IsUnit (PowerSeries.X : PowerSeries k₁) := ⟨⟨_, r, hXr, by rw [mul_comm]; exact hXr⟩, rfl⟩
  rw [PowerSeries.isUnit_iff_constantCoeff] at hu
  simp at hu

theorem specSetting_specLamMap_specZMap {p : ℕ} {σ : Type*} {k : Type u} [Fintype σ] [Field k]
    (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0) (a : PowerSeries k) :
    specLamMap S j₀ (specZMap z hz a) =
      PowerSeries.subst (specLamMap S j₀ z) (PowerSeries.map (PowerSeries.C.comp j₀) a) := by
  have hz' := PowerSeries.HasSubst.of_constantCoeff_zero hz
  have hz'' : constantCoeff (MvPowerSeries.map ((PowerSeries.C (R := S.k)).comp j₀) z) = 0 := by
    simp [hz]
  have hren : ∀ f : MvPowerSeries σ (PowerSeries S.k),
      (renameEquiv (PowerSeries S.k) (Fintype.equivFin σ)).toRingEquiv.toRingHom f =
        MvPowerSeries.subst (X ∘ ⇑(Fintype.equivFin σ)) f := fun f => by
    show rename _ f = _
    exact rename_eq_subst _ f
  unfold specLamMap specZMap
  rw [RingHom.comp_apply, RingHom.comp_apply, hren, hren, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, PowerSeries.coe_substAlgHom, PowerSeries.map_subst hz',
    PowerSeries.subst_def, PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero hz'').const (HasSubst.X_comp _)]

theorem specSetting_constantCoeff_eq (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) (T : MvPowerSeries σ k →+* S.K')
    (hT0 : ∀ g, T g = 0 ↔ g ∈ q)
    (hTA : ∀ a, T (specZMap z hz a) = algebraMap (PowerSeries S.k) S.K' (PowerSeries.map j₀ a))
    (hTX : ∀ s, T (X s) = S.xi (Fintype.equivFin σ s))
    (hTint : ∀ g, IsIntegral (PowerSeries S.k) (T g)) (g : MvPowerSeries σ k) :
    constantCoeff (S.io (specLamMap S j₀ g)) = T g := by
  classical
  have hE := S.io_isExpansion
  let θ : MvPowerSeries σ k →+* S.K' :=
    (constantCoeff : S.BB →+* S.K').comp (S.io.comp (specLamMap S j₀))
  have hθg : constantCoeff (S.io (specLamMap S j₀ g)) = θ g := rfl
  rw [hθg]
  have hθC : ∀ c : k, θ (C c) = T (C c) := by
    intro c
    have h1 : T (C c) = algebraMap _ S.K' (PowerSeries.C (j₀ c)) := by
      rw [← specSetting_specZMap_C z hz c, hTA, PowerSeries.map_C]
    have h2 : specLamMap S j₀ (C c) = C (PowerSeries.C (j₀ c)) := by
      simp [specLamMap]
    simp only [θ, RingHom.comp_apply, h2, hE.apply_C, constantCoeff_C, h1]
  have hθX : ∀ s, θ (X s) = T (X s) := by
    intro s
    have h2 : specLamMap S j₀ (X s) = X (Fintype.equivFin σ s) := by
      simp [specLamMap]
    simp only [θ, RingHom.comp_apply, h2, hE.apply_X, map_add, constantCoeff_C, constantCoeff_X,
      add_zero, hTX]
  have hpoly : ∀ P : MvPolynomial σ k, θ P = T P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C]; exact hθC c
    | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, map_add, hP, hQ]
    | mul_X P s hP => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hP, hθX]
  have hθint : ∀ g, IsIntegral (PowerSeries S.k) (θ g) := fun g => by
    have := hE.isIntegral_coeff (specLamMap S j₀ g) 0
    simpa [θ] using this
  choose Ms hMs using fun s => specSetting_pow_mem q z hz hfin s
  have hz1 : T z = algebraMap (PowerSeries S.k) S.K' PowerSeries.X := by
    rw [← specSetting_specZMap_X z hz, hTA, PowerSeries.map_X]
  have hM : ∀ s, ∃ h : MvPowerSeries σ k, T (X s) ^ (∑ t, Ms t) =
      algebraMap (PowerSeries S.k) S.K' PowerSeries.X * T h := by
    intro s
    have hle : Ms s ≤ ∑ t, Ms t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have hmem : (X s : MvPowerSeries σ k) ^ (∑ t, Ms t) ∈ q ⊔ Ideal.span {z} := by
      rw [← Nat.add_sub_cancel' hle, pow_add]; exact Ideal.mul_mem_right _ _ (hMs s)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine ⟨h, ?_⟩
    rw [← map_pow, ← hab, map_add, (hT0 a).mpr ha, zero_add, map_mul, hz1, mul_comm]
  choose hs hhs using hM
  have key : ∀ N : ℕ, ∀ f ∈ Ideal.span (Set.range fun s =>
      (X s : MvPowerSeries σ k) ^ ((∑ t, Ms t) * N)),
      (∃ w, IsIntegral (PowerSeries S.k) w ∧
        θ f = algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ N * w) ∧
      (∃ w, IsIntegral (PowerSeries S.k) w ∧
        T f = algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ N * w) := by
    intro N f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      have hT : T (X s ^ ((∑ t, Ms t) * N)) =
          algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ N * T (hs s) ^ N := by
        rw [map_pow, pow_mul, hhs s, mul_pow]
      have hθ' : θ (X s ^ ((∑ t, Ms t) * N)) = T (X s ^ ((∑ t, Ms t) * N)) := by
        rw [map_pow, map_pow, hθX]
      exact ⟨⟨_, (hTint _).pow N, hθ'.trans hT⟩, ⟨_, (hTint _).pow N, hT⟩⟩
    | zero => exact ⟨⟨0, isIntegral_zero, by simp⟩, ⟨0, isIntegral_zero, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩⟩ := hx
      obtain ⟨⟨w₃, hw₃, e₃⟩, ⟨w₄, hw₄, e₄⟩⟩ := hy
      exact ⟨⟨w₁ + w₃, hw₁.add hw₃, by rw [map_add, e₁, e₃, mul_add]⟩,
        ⟨w₂ + w₄, hw₂.add hw₄, by rw [map_add, e₂, e₄, mul_add]⟩⟩
    | smul r x _ hx =>
      obtain ⟨⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩⟩ := hx
      exact ⟨⟨θ r * w₁, (hθint r).mul hw₁, by rw [smul_eq_mul, map_mul, e₁]; ring⟩,
        ⟨T r * w₂, (hTint r).mul hw₂, by rw [smul_eq_mul, map_mul, e₂]; ring⟩⟩
  have hzero : θ g - T g = 0 := by
    apply specSetting_eq_zero_of_forall_dvd (k₁ := S.k)
    intro N
    obtain ⟨P, hP⟩ := specSetting_exists_poly ((∑ t, Ms t) * N) g
    obtain ⟨⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩⟩ := key N _ hP
    refine ⟨w₁ - w₂, hw₁.sub hw₂, ?_⟩
    rw [map_sub, hpoly P] at e₁
    rw [map_sub] at e₂
    linear_combination e₁ - e₂
  exact sub_eq_zero.mp hzero

theorem specSetting_X_mem (q : Ideal (MvPowerSeries σ k)) (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q)
    (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) (T : MvPowerSeries σ k →+* S.K')
    (hT0 : ∀ g, T g = 0 ↔ g ∈ q)
    (hTA : ∀ a, T (specZMap z hz a) = algebraMap (PowerSeries S.k) S.K' (PowerSeries.map j₀ a))
    (hTX : ∀ s, T (X s) = S.xi (Fintype.equivFin σ s)) (i : Fin (Fintype.card σ)) :
    (X i : S.BB) ∈
      Ideal.span (S.io '' (specLamMap S j₀ '' (q : Set (MvPowerSeries σ k)))) ⊔
        Ideal.span {S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
  classical
  have hE := S.io_isExpansion
  set s := (Fintype.equivFin σ).symm i with hs
  obtain ⟨G, -, hG0, hG1⟩ := hG s
  have hu0 : constantCoeff (specLamMap S j₀ z) = 0 := by
    simp [specLamMap, hz]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  let cl : PowerSeries k →+* S.Lam :=
    (C : PowerSeries S.k →+* S.Lam).comp (PowerSeries.map j₀)
  have hD : ∀ a, cl a - specLamMap S j₀ (specZMap z hz a) ∈
      Ideal.span {(C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
    intro a
    rw [specSetting_specLamMap_specZMap]
    have h := congrArg (PowerSeries.substAlgHom (R := PowerSeries S.k) hsub)
      (specSetting_sub_eq_mul j₀ a)
    simp only [map_sub, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C,
      PowerSeries.subst_X hsub] at h
    rw [Ideal.mem_span_singleton']
    exact ⟨_, by rw [mul_comm]; exact h.symm⟩
  have hcomp : (Ideal.Quotient.mk (Ideal.span {(C (PowerSeries.X (R := S.k)) -
      specLamMap S j₀ z)})).comp cl = (Ideal.Quotient.mk _).comp
        ((specLamMap S j₀).comp (specZMap z hz)) :=
    RingHom.ext fun a => Ideal.Quotient.eq.mpr (hD a)
  have hρX : specLamMap S j₀ (X s) = X i := by
    simp [specLamMap, hs]
  have hkey : (G.map cl).eval (X i) - specLamMap S j₀ ((G.map (specZMap z hz)).eval (X s)) ∈
      Ideal.span {(C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
    rw [← Ideal.Quotient.eq, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂,
      Polynomial.hom_eval₂, Polynomial.hom_eval₂, hρX, hcomp]
  let φ : PowerSeries k →+* S.K' := (algebraMap (PowerSeries S.k) S.K').comp (PowerSeries.map j₀)
  have hioC : S.io.comp cl = (C : S.K' →+* S.BB).comp φ :=
    RingHom.ext fun a => by simp [cl, φ, hE.apply_C]
  have hφ : φ = T.comp (specZMap z hz) := RingHom.ext fun a => (hTA a).symm
  have hξ : S.xi i = T (X s) := by rw [hTX, hs, Equiv.apply_symm_apply]
  have hev0 : (G.map φ).eval (S.xi i) = 0 := by
    rw [hξ, Polynomial.eval_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, (hT0 _).mpr hG0]
  have hev1 : (G.map φ).derivative.eval (S.xi i) ≠ 0 := by
    rw [Polynomial.derivative_map, hξ, Polynomial.eval_map, hφ, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map]
    exact fun h => hG1 ((hT0 _).mp h)
  obtain ⟨kk, hb⟩ := Polynomial.binomExpansion ((G.map φ).map (C : S.K' →+* S.BB)) (C (S.xi i)) (X i)
  have hA1 : ((G.map φ).map (C : S.K' →+* S.BB)).eval (C (S.xi i)) = C ((G.map φ).eval (S.xi i)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hA2 : ((G.map φ).map (C : S.K' →+* S.BB)).derivative.eval (C (S.xi i)) =
      C ((G.map φ).derivative.eval (S.xi i)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hio : S.io ((G.map cl).eval (X i)) =
      X i * (C ((G.map φ).derivative.eval (S.xi i)) + kk * X i) := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hioC, hE.apply_X, ← Polynomial.eval_map,
      ← Polynomial.map_map, hb, hA1, hA2, hev0, map_zero]
    ring
  have hv : IsUnit (C ((G.map φ).derivative.eval (S.xi i)) + kk * X i : S.BB) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simpa using hev1
  have hmem : S.io ((G.map cl).eval (X i)) ∈
      Ideal.span (S.io '' (specLamMap S j₀ '' (q : Set (MvPowerSeries σ k)))) ⊔
        Ideal.span {S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
    have h1 : S.io (specLamMap S j₀ ((G.map (specZMap z hz)).eval (X s))) ∈
        Ideal.span (S.io '' (specLamMap S j₀ '' (q : Set (MvPowerSeries σ k)))) :=
      Ideal.subset_span ⟨_, ⟨_, hG0, rfl⟩, rfl⟩
    have h2 := Ideal.mem_map_of_mem S.io hkey
    rw [Ideal.map_span, Set.image_singleton] at h2
    have := Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
    rwa [← map_add, add_sub_cancel] at this
  obtain ⟨v, hv'⟩ := hv
  have hXi : (X i : S.BB) = S.io ((G.map cl).eval (X i)) * ↑v⁻¹ := by
    rw [hio, ← hv', mul_assoc, Units.mul_inv, mul_one]
  rw [hXi]
  exact Ideal.mul_mem_right _ _ hmem

theorem specSetting_exists_of_field [Fact p.Prime] {k₁ : Type u} [Field k₁] [IsSepClosed k₁]
    [CharP k₁ p] (j₀ : k →+* k₁) (hj₀ : IsPSeparable p j₀)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    ∃ (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k), IsPSeparable p j₀ ∧
      (∀ g ∈ q, S.io (specLamMap S j₀ g) ∈ seriesMaximalIdeal (Fin (Fintype.card σ)) S.K') ∧
      (∀ g ∉ q, constantCoeff (S.io (specLamMap S j₀ g)) ≠ 0) ∧
      S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z) ∈
        seriesMaximalIdeal (Fin (Fintype.card σ)) S.K' ∧
      ∀ i : Fin (Fintype.card σ), (X i : S.BB) ∈
        Ideal.span (S.io '' (specLamMap S j₀ '' (q : Set (MvPowerSeries σ k)))) ⊔
          Ideal.span {S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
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
  let S : Setting.{u} p (Fintype.card σ) :=
    { k := k₁
      K' := K₁
      xi := xi
      xi_isIntegral := fun i => hTint _
      xi_nonunit := hxi_nonunit
      centre := Centre.standard (fun _ => 0) (fun _ => le_rfl) }
  have hTX : ∀ s, T (X s) = S.xi (Fintype.equivFin σ s) := fun s => by
    simp [S, xi]
  have hcc := specSetting_constantCoeff_eq q z hz hfin S j₀ T hT0 hTA hTX hTint
  refine ⟨S, j₀, hj₀, fun g hg => ?_, fun g hg => ?_, ?_,
    fun i => specSetting_X_mem q z hz hG S j₀ T hT0 hTA hTX i⟩
  · rw [mem_seriesMaximalIdeal, hcc, (hT0 g).mpr hg]
  · rw [hcc]; exact fun h => hg ((hT0 g).mp h)
  · rw [mem_seriesMaximalIdeal, map_sub, map_sub, hcc, S.io_isExpansion.apply_C, constantCoeff_C,
      hz1, sub_self]

theorem specSetting_exists [Fact p.Prime] [CharP k p] (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (z : MvPowerSeries σ k)
    (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    ∃ (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k), IsPSeparable p j₀ ∧
      (∀ g ∈ q, S.io (specLamMap S j₀ g) ∈ seriesMaximalIdeal (Fin (Fintype.card σ)) S.K') ∧
      (∀ g ∉ q, constantCoeff (S.io (specLamMap S j₀ g)) ≠ 0) ∧
      S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z) ∈
        seriesMaximalIdeal (Fin (Fintype.card σ)) S.K' ∧
      ∀ i : Fin (Fintype.card σ), (X i : S.BB) ∈
        Ideal.span (S.io '' (specLamMap S j₀ '' (q : Set (MvPowerSeries σ k)))) ⊔
          Ideal.span {S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z)} := by
  have : CharP (SeparableClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (SeparableClosure k)).injective p
  exact specSetting_exists_of_field (algebraMap k (SeparableClosure k))
    (isPSeparable_algebraMap_separableClosure k) q z hz hinj hfin hG

end LargeCharacteristic

