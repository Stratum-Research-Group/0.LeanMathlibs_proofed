import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Mixed.LogGerm.Discrete
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logRegularForward_surjective_of_rank_one {n : ℕ} {κ R : Type*} [Field κ] [CommRing R]
    (φ : MvPowerSeries (Fin n) κ →+* R) (hinj : Function.Injective φ) (hfin : φ.Finite)
    (htf : ∀ v d, φ v * d = 0 → v = 0 ∨ d = 0)
    (hrank : (letI := φ.toModule; genericRank (MvPowerSeries (Fin n) κ) R) = 1) :
    Function.Surjective φ := by
  have : IsDomain (MvPowerSeries (Fin n) κ) := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (MvPowerSeries (Fin n) κ) := mvPowerSeries_isIntegrallyClosed (Fin n)
  let := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) κ) R := hfin
  have hsmul : ∀ (v : MvPowerSeries (Fin n) κ) (x : R), v • x = φ v * x := fun v x => rfl
  intro r
  let f : (Fin 2 → MvPowerSeries (Fin n) κ) →ₗ[MvPowerSeries (Fin n) κ] R :=
    { toFun := fun c => φ (c 0) + φ (c 1) * r
      map_add' := fun c d => by
        simp only [Pi.add_apply, map_add]
        ring
      map_smul' := fun v c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, hsmul]
        ring }
  have hnotinj : ¬ Function.Injective f := by
    intro hf
    have h := genericRank_eq_add_of_exact f (LinearMap.range f).mkQ hf
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
    rw [genericRank_fin_fun] at h
    have h1 : genericRank (MvPowerSeries (Fin n) κ) R = 1 := hrank
    omega
  obtain ⟨c, hc, hc0⟩ : ∃ c, f c = 0 ∧ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hnotinj ((injective_iff_map_eq_zero f).mpr fun c hfc => by
      by_contra hne
      exact hne (hcon c hfc) |>.elim)
  have hfc : φ (c 0) + φ (c 1) * r = 0 := hc
  have hb : c 1 ≠ 0 := by
    intro hb0
    rw [hb0, map_zero, zero_mul, add_zero] at hfc
    have ha0 : c 0 = 0 := hinj (by rw [hfc, map_zero])
    apply hc0
    funext i
    fin_cases i
    · exact ha0
    · exact hb0
  have hint : IsIntegral (MvPowerSeries (Fin n) κ) r := Algebra.IsIntegral.isIntegral r
  obtain ⟨P, hPm, hPr⟩ := hint

  have hroot : Polynomial.eval (-c 0) (Polynomial.scaleRoots P (c 1)) = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, map_neg, show -φ (c 0) = φ (c 1) * r by
      linear_combination -hfc, Polynomial.scaleRoots_eval₂_mul]
    rw [RingHom.algebraMap_toAlgebra] at hPr
    rw [hPr, mul_zero]
  let K := FractionRing (MvPowerSeries (Fin n) κ)
  have hbK : algebraMap (MvPowerSeries (Fin n) κ) K (c 1) ≠ 0 :=
    (IsFractionRing.injective (MvPowerSeries (Fin n) κ) K).ne_iff.mpr hb |>.trans_eq (map_zero _) |> fun h => by
      simpa using h
  set k : K := algebraMap _ K (-c 0) / algebraMap _ K (c 1) with hk
  have hk' : algebraMap _ K (c 1) * k = algebraMap _ K (-c 0) := by
    rw [hk, mul_comm]
    exact div_mul_cancel₀ _ hbK
  have hkint : IsIntegral (MvPowerSeries (Fin n) κ) k := by
    refine ⟨P, hPm, ?_⟩
    have h := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap (MvPowerSeries (Fin n) κ) K) k (c 1)
    rw [hk', Polynomial.eval₂_at_apply, hroot, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hbK)
  obtain ⟨c', hc'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hkint
  have hbc : c 1 * c' = -c 0 := by
    apply IsFractionRing.injective (MvPowerSeries (Fin n) κ) K
    rw [map_mul, hc']
    exact hk'
  refine ⟨c', ?_⟩
  have h0 : φ (c 1) * (r - φ c') = 0 := by
    rw [mul_sub, ← map_mul, hbc, map_neg]
    linear_combination hfc
  rcases htf _ _ h0 with h | h
  · exact absurd h hb
  · exact (sub_eq_zero.mp h).symm

theorem logRegularForward_one_le_mu {R : Type u} [CommRing R] [IsLocalRing R] (hR : IsClassDD R) :
    1 ≤ ClassDD.mu R := by
  obtain ⟨n, φ, hφ, -⟩ := hR.exists_projection
  obtain ⟨n', φ', hφ', hr⟩ := Nat.sInf_mem (s := {r : ℕ | ∃ (n : ℕ)
    (φ : MvPowerSeries (Fin n) (ResidueField R) →+* R), IsProjection R φ ∧ projectionRank R φ = r})
    ⟨_, n, φ, hφ, rfl⟩
  unfold ClassDD.mu
  rw [← hr]
  have : IsDomain (MvPowerSeries (Fin n') (ResidueField R)) := NoZeroDivisors.to_isDomain _
  let := φ'.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n') (ResidueField R)) R := hφ'.finite
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  unfold projectionRank at h0
  obtain ⟨r, hr0, hrk⟩ :=
    (genericRank_eq_zero_iff (R := MvPowerSeries (Fin n') (ResidueField R)) (E := R)).mp h0
  apply hr0
  apply hφ'.injective
  have h1 := hrk 1
  rw [Algebra.smul_def, mul_one] at h1
  rw [map_zero]
  exact h1

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_stratum_regular (hD : IsLogGerm D e p₀ N₀) (h1 : logMu D e = 1) :
    ∃ _ : Nontrivial (logStratum D e), IsRegularLocalRing (logStratum D e) := by
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hD
  refine ⟨hnt, ?_⟩
  have hle := logStratum_mu_le hD
  have : IsNoetherianRing (logStratum D e) := hDD.isNoetherianRing
  obtain ⟨n₀, φ₀, hφ₀, htf₀⟩ := hDD.exists_projection
  obtain ⟨n, φ, hφ, hr⟩ := Nat.sInf_mem (s := {r : ℕ | ∃ (n : ℕ)
    (φ : MvPowerSeries (Fin n) (ResidueField (logStratum D e)) →+* logStratum D e),
      IsProjection (logStratum D e) φ ∧ projectionRank (logStratum D e) φ = r})
    ⟨_, n₀, φ₀, hφ₀, rfl⟩
  have hmu1 : ClassDD.mu (logStratum D e) = 1 :=
    le_antisymm (h1 ▸ hle) (logRegularForward_one_le_mu hDD)
  have hrank : projectionRank (logStratum D e) φ = 1 := by
    rw [hr]
    exact hmu1
  have htf := unmixed_isTorsionFreeVia hφ₀ htf₀ hφ
  have hsurj := logRegularForward_surjective_of_rank_one φ hφ.injective hφ.finite htf
    (by unfold projectionRank at hrank; exact hrank)
  have := isRegularLocalRing_mvPowerSeries (Fin n) (ResidueField (logStratum D e))
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective φ ⟨hφ.injective, hsurj⟩)

theorem logRegularForward_notMem_minimal (hD : IsLogGerm D e p₀ N₀) (j : Fin s) {W : Ideal D}
    (hW : W ∈ minimalPrimes D) : e j ∉ W := by
  intro hj
  have hWmin : W ∈ (Ideal.span (e '' (({j} : Finset (Fin s)) : Set (Fin s)))).minimalPrimes := by
    refine ⟨⟨hW.1.1, ?_⟩, fun Q hQ hQW => hW.2 ⟨hQ.1, bot_le⟩ hQW⟩
    rw [Ideal.span_le]
    simp [hj]
  have h := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD {j} hWmin
  obtain ⟨n, -, hn, hmin⟩ := hD.equidimensional
  rw [hmin W hW, hn] at h
  simp only [Finset.card_singleton, Nat.cast_one] at h
  have : ((n + 1 : ℕ) : WithBot ℕ∞) = n := by exact_mod_cast h
  exact absurd (by exact_mod_cast this : n + 1 = n) (by omega)

section Analysis

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

def logRegularForward_nY : Fin 0 → ℕ := fun j => j.elim0

def logRegularForward_lv (e : Fin s → D) (r : ℝ) : Ideal D :=
  valuativeLevel (Fin.append (Fin.elim0 : Fin 0 → D) e)
    (Fin.append (fun j => (logRegularForward_nY j : ℝ)) fun _ => (1 : ℝ)) r

theorem logRegularForward_lv_weights (e : Fin s → D) (N : ℝ) (q : ℕ) (hq : 0 < q) :
    valuativeLevel (Fin.append (Fin.elim0 : Fin 0 → D) e)
      (Fin.append (fun j => (logRegularForward_nY j : ℝ)) fun j => (((fun _ => q) : Fin s → ℕ) j : ℝ)) N =
      logRegularForward_lv e (N / q) := by
  have hw : (Fin.append (fun j => (logRegularForward_nY j : ℝ)) fun j => (((fun _ => q) : Fin s → ℕ) j : ℝ)) =
      (q : ℝ) • Fin.append (fun j => (logRegularForward_nY j : ℝ)) fun _ => (1 : ℝ) := by
    funext k
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) k
    simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right, mul_one]
  rw [hw, valuativeLevel_smul_weights _ _ _ (by exact_mod_cast hq)]
  rfl

theorem logRegularForward_lv_anti (e : Fin s → D) {c c' : ℝ} (h : c ≤ c') :
    logRegularForward_lv e c' ≤ logRegularForward_lv e c := by
  intro g hg v hv h0 r hr hz
  exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right h hr)) (hg v hv h0 r hr hz)

theorem logRegularForward_lv_mul (e : Fin s → D) {c c' : ℝ} {g g' : D} (hg : g ∈ logRegularForward_lv e c)
    (hg' : g' ∈ logRegularForward_lv e c') : g * g' ∈ logRegularForward_lv e (c + c') := by
  intro v hv h0 r hr hz
  rw [v.map_mul, add_mul, WithTop.coe_add]
  exact add_le_add (hg v hv h0 r hr hz) (hg' v hv h0 r hr hz)

theorem logRegularForward_lv_zero (e : Fin s → D) (g : D) : g ∈ logRegularForward_lv e 0 := by
  intro v _ h0 r _ _
  simpa using h0 g

theorem logRegularForward_lv_gen (e : Fin s → D) (j : Fin s) : e j ∈ logRegularForward_lv e 1 := by
  intro v _ _ r _ hz
  have := hz (Fin.natAdd 0 j)
  rw [Fin.append_right, Fin.append_right] at this
  exact this

theorem logRegularForward_pow_le_lv (e : Fin s → D) (k : ℕ) :
    Ideal.span (Set.range e) ^ k ≤ logRegularForward_lv e k := by
  induction k with
  | zero =>
    intro g _
    simpa using logRegularForward_lv_zero e g
  | succ k ih =>
    rw [pow_succ, Ideal.mul_le]
    intro g hg g' hg'
    have h1 : Ideal.span (Set.range e) ≤ logRegularForward_lv e 1 := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact logRegularForward_lv_gen e j
    have := logRegularForward_lv_mul e (ih hg) (h1 hg')
    push_cast
    exact this

theorem logRegularForward_lv_of_pow (e : Fin s → D) {g : D} {K : ℕ} (hK : 0 < K)
    (hg : g ^ K ∈ logRegularForward_lv e 1) : g ∈ logRegularForward_lv e (1 / K) := by
  intro v hv h0 r hr hz
  have h := hg v hv h0 r hr hz
  rw [AddValuation.map_pow] at h
  by_cases htop : v g = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← ht] at h ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at h
    rw [WithTop.coe_le_coe]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK']
    linarith

end Analysis

section Analysis2

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_analysis (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) (h1 : logMu D e = 1)
    {f m : ℕ} (u : Fin f → D) (x : Fin m → D)
    (hpre : IsLogPreLift (e := e) x (Fin.elim0 : Fin 0 → D) u)
    {a : ℚ} (ha : 0 < a) (hmem : ∀ i, x i ∈ logRegularForward_lv e a) {i₀ : Fin m}
    (hi₀ : ∀ r : ℝ, (a : ℝ) < r → x i₀ ∉ logRegularForward_lv e r) :
    ∃ k : ℕ, a = k ∧ ∃ c : Fin m → D, (∀ i, c i ∈ Ideal.span (Set.range e) ^ k) ∧
      ∀ i, ∃ r : ℝ, (k : ℝ) < r ∧ x i + c i ∈ logRegularForward_lv e r := by
  set N := a.num.toNat with hNdef
  set q := a.den with hqdef
  have hq : 0 < q := a.den_pos
  have hnum : 0 < a.num := Rat.num_pos.mpr ha
  have hNa : (a : ℝ) = (N : ℝ) / q := by
    have h := Rat.num_div_den a
    have hN : (N : ℤ) = a.num := Int.toNat_of_nonneg hnum.le
    rw [← h]
    push_cast
    rw [← hN]
    push_cast
    rfl
  have hN : 0 < N := by omega
  have hS : IsLogConeData (e := e) p₀ N₀ x (Fin.elim0 : Fin 0 → D) u N logRegularForward_nY
      (fun _ => q) :=
    { germ := hD
      preLift := hpre
      N_pos := hN
      nY_pos := fun j => j.elim0
      mem := fun i => by
        rw [logRegularForward_lv_weights e N q hq, ← hNa]
        exact hmem i
      allowed := Or.inl ⟨⟨0, hs⟩, hq⟩ }
  obtain ⟨-, κ, hκ, ⟨Φ⟩⟩ := logConeBase_equiv hS
  let _ := hκ
  have : IsDomain (MvPowerSeries (Fin (f + (Finset.univ.filter fun j : Fin s => q = 0).card)) κ) :=
    NoZeroDivisors.to_isDomain _
  have : IsDomain (logConeBase x (Fin.elim0 : Fin 0 → D) e N logRegularForward_nY (fun _ => q)) :=
    Function.Injective.isDomain Φ.toRingHom Φ.injective
  obtain ⟨F, hF, hnil, hhom, hX⟩ := logCone_exists_system hS
  have hdeg : F.deg = 1 := hF.deg_eq.trans ((logCone_rank hS).trans h1)
  have hlin : ∀ i, F.f i = Polynomial.X + Polynomial.C ((F.f i).coeff 0) := fun i =>
    (F.monic i).eq_X_add_C (by rw [F.natDegree_eq i, hdeg])

  let dg : (LogConeVar 0 (fun _ : Fin s => q) →₀ ℕ) → ℕ :=
    fun b => ∑ j : {j : Fin s // 0 < q}, b (Sum.inr j)
  have hdg : ∀ i b, b ∈ ((F.f i).coeff 0).support → dg b * q = N := by
    intro i b hb
    have h := hhom i 1 b (by omega) (by rw [hdeg]; exact hb)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, one_mul] at h
    rw [← h, Finset.sum_mul]
  have hne : (F.f i₀).coeff 0 ≠ 0 := by
    intro h0
    have hXX : F.f i₀ = Polynomial.X ^ F.deg := by
      rw [hdeg, pow_one, hlin i₀, h0, map_zero, add_zero]
    obtain ⟨N', hN', hmemN'⟩ := (hX i₀).mp hXX
    apply hi₀ (N' / q)
    · rw [hNa]
      exact div_lt_div_of_pos_right hN' (by exact_mod_cast hq)
    · rw [← logRegularForward_lv_weights e N' q hq]
      exact hmemN'
  obtain ⟨b₀, hb₀⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hb₀' : b₀ ∈ ((F.f i₀).coeff 0).support := MvPolynomial.mem_support_iff.mpr hb₀
  set k := dg b₀ with hk
  have hkq : k * q = N := hdg i₀ b₀ hb₀'
  have hak : a = k := by
    have h2 : (a : ℝ) = k := by
      rw [hNa, ← hkq]
      push_cast
      field_simp
    exact_mod_cast h2
  refine ⟨k, hak, ?_⟩

  let L : logConeBase x (Fin.elim0 : Fin 0 → D) e N logRegularForward_nY (fun _ => q) → D :=
    fun α => (Ideal.Quotient.mk_surjective α).choose
  have hL : ∀ α, Ideal.Quotient.mk _ (L α) = α := fun α =>
    (Ideal.Quotient.mk_surjective α).choose_spec
  let E : (LogConeVar 0 (fun _ : Fin s => q) →₀ ℕ) → D :=
    fun b => ∏ j : {j : Fin s // 0 < q}, e j ^ b (Sum.inr j)
  let c : Fin m → D := fun i =>
    ∑ b ∈ ((F.f i).coeff 0).support, L (((F.f i).coeff 0).coeff b) * E b
  have hbk : ∀ i b, b ∈ ((F.f i).coeff 0).support → dg b = k := by
    intro i b hb
    have h3 : dg b * q = k * q := (hdg i b hb).trans hkq.symm
    exact Nat.eq_of_mul_eq_mul_right hq h3
  refine ⟨c, ?_, ?_⟩
  · intro i
    refine Ideal.sum_mem _ fun b hb => Ideal.mul_mem_left _ _ ?_
    rw [← hbk i b hb]
    show ∏ j : {j : Fin s // 0 < q}, e j ^ b (Sum.inr j) ∈
      Ideal.span (Set.range e) ^ (∑ j : {j : Fin s // 0 < q}, b (Sum.inr j))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun j _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (j : Fin s))) _
  · intro i
    let β : logVertexAlgebra x (Fin.elim0 : Fin 0 → D) e N logRegularForward_nY (fun _ => q) :=
      logVertexX x Fin.elim0 e N logRegularForward_nY (fun _ => q) i +
        ∑ b ∈ ((F.f i).coeff 0).support,
          algebraMap D _ (L (((F.f i).coeff 0).coeff b)) *
            ∏ j : {j : Fin s // 0 < q},
              logVertexE x Fin.elim0 e N logRegularForward_nY (fun _ => q) j ^ b (Sum.inr j)
    have hβ : (β : Laurent D 1) = Laurent.monomial (fun _ => -(N : ℤ)) (x i + c i) := by
      change (logVertexAlgebra x (Fin.elim0 : Fin 0 → D) e N logRegularForward_nY (fun _ => q)).val β = _
      simp only [β, map_add, map_sum, map_mul, map_prod, map_pow, AlgHom.commutes]
      simp only [Subalgebra.coe_val, logVertexX, logVertexE, Laurent.monomial,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.single_mul_single, c]
      have hidx : ∀ b ∈ ((F.f i).coeff 0).support,
          (0 + ∑ j : {j : Fin s // 0 < q}, b (Sum.inr j) • fun _ : Fin 1 => -(q : ℤ)) =
            fun _ => -(N : ℤ) := by
        intro b hb
        funext t
        have h5 : ((∑ j : {j : Fin s // 0 < q}, b (Sum.inr j) : ℕ) : ℤ) * q = N := by
          have h6 := hbk i b hb
          have h7 : dg b * q = N := by rw [h6]; exact hkq
          exact_mod_cast h7
        simp only [zero_add, Finset.sum_apply]
        simp only [Pi.smul_apply, nsmul_eq_mul]
        rw [← Finset.sum_mul]
        push_cast at h5
        linear_combination -h5
      rw [Finset.sum_congr rfl fun b hb => by rw [hidx b hb], AddMonoidAlgebra.single_add]
      congr 1
      have hsum := map_sum (AddMonoidAlgebra.singleAddHom (fun _ : Fin 1 => -(N : ℤ)))
        (fun b => L (((F.f i).coeff 0).coeff b) * E b) ((F.f i).coeff 0).support
      simp only [AddMonoidAlgebra.singleAddHom_apply] at hsum
      rw [hsum]
    have hβG : Ideal.Quotient.mk (Ideal.span {logVertexT x Fin.elim0 e N logRegularForward_nY (fun _ => q)}) β =
        (F.f i).eval₂ (logConeMap x Fin.elim0 e N logRegularForward_nY (fun _ => q))
          (logConeX x Fin.elim0 e N logRegularForward_nY (fun _ => q) i) := by
      rw [hlin i, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [β, map_add, map_sum, map_mul, map_prod, map_pow]
      congr 1
      rw [logConeMap, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.prod_sum_type, Fin.prod_univ_zero, one_mul]
      congr 1
      rw [Ideal.Quotient.mk_algebraMap]
      have h8 := RingHom.kerLift_mk (algebraMap D (logGr x Fin.elim0 e N logRegularForward_nY (fun _ => q)))
        (L (((F.f i).coeff 0).coeff b))
      rw [hL] at h8
      rw [h8]
    have hnilβ : IsNilpotent (Ideal.Quotient.mk
        (Ideal.span {logVertexT x Fin.elim0 e N logRegularForward_nY (fun _ => q)}) β) := by
      rw [hβG]
      exact hnil i
    obtain ⟨r, hr, hrmem⟩ := (logCone_isNilpotent_iff hS N (x i + c i) β hβ).mp hnilβ
    refine ⟨r / q, ?_, ?_⟩
    · rw [lt_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)]
      have h9 : ((k * q : ℕ) : ℝ) = N := by exact_mod_cast hkq
      push_cast at h9
      linarith
    · rw [← logRegularForward_lv_weights e r q hq]
      exact hrmem

end Analysis2

section Common

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

def logRegularForward_n1 : Fin (0 + s) → ℕ := Fin.append logRegularForward_nY (fun _ => 1)

theorem logRegularForward_lv_eq (e : Fin s → D) (r : ℝ) :
    logRegularForward_lv e r = valuativeLevel (Fin.append (Fin.elim0 : Fin 0 → D) e)
      (fun i => ((logRegularForward_n1 (s := s) i : ℕ) : ℝ)) r := by
  unfold logRegularForward_lv
  congr 1
  funext k
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) k
  simp only [logRegularForward_n1, Fin.append_right, Nat.cast_one]

theorem logRegularForward_discrete (hD : IsLogGerm D e p₀ N₀) {g : D} (hg : g ≠ 0) :
    ∃ a : ℚ, 0 ≤ a ∧ ∀ r : ℝ, g ∈ logRegularForward_lv e r ↔ r ≤ a := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have := hD.isReduced
  have hz : ∀ i, Fin.append (Fin.elim0 : Fin 0 → D) e i ∈ maximalIdeal D := by
    intro i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    rw [Fin.append_right]
    exact hD.mem_maximalIdeal j
  have hzmin : ∀ i, ∀ P ∈ minimalPrimes D, Fin.append (Fin.elim0 : Fin 0 → D) e i ∉ P := by
    intro i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    intro P hP
    rw [Fin.append_right]
    exact logRegularForward_notMem_minimal hD j hP
  obtain ⟨a, ha0, ha⟩ := logLevel_discrete _ hz hzmin logRegularForward_n1 hg
  exact ⟨a, ha0, fun r => by rw [logRegularForward_lv_eq]; exact ha r⟩

theorem logRegularForward_common (hD : IsLogGerm D e p₀ N₀) {m : ℕ} (x : Fin m → D)
    (hx : ∃ i, x i ≠ 0) :
    ∃ a : ℚ, 0 ≤ a ∧ (∀ i, x i ∈ logRegularForward_lv e a) ∧
      ∃ i₀, ∀ r : ℝ, (a : ℝ) < r → x i₀ ∉ logRegularForward_lv e r := by
  have hA : ∀ i, ∃ a : ℚ, x i ≠ 0 → (0 ≤ a ∧ ∀ r : ℝ, x i ∈ logRegularForward_lv e r ↔ r ≤ a) := by
    intro i
    by_cases h : x i = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ := logRegularForward_discrete hD h
      exact ⟨a, fun _ => ha⟩
  choose A hA using hA
  set S := Finset.univ.filter fun i => x i ≠ 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, by simp [hS, hi]⟩
  obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S A hSne
  have hi₀ : x i₀ ≠ 0 := by simpa [hS] using hi₀S
  refine ⟨A i₀, (hA i₀ hi₀).1, fun i => ?_, i₀, fun r hr hmem => ?_⟩
  · by_cases h : x i = 0
    · rw [h]
      exact zero_mem _
    · have hiS : i ∈ S := by simp [hS, h]
      exact ((hA i h).2 _).mpr (by exact_mod_cast hmin i hiS)
  · have := ((hA i₀ hi₀).2 r).mp hmem
    linarith

end Common

section Step

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_preLift_of_sub {f m : ℕ} {u : Fin f → D} {x : Fin m → D}
    (hpre : IsLogPreLift (e := e) x (Fin.elim0 : Fin 0 → D) u) {x' : Fin m → D}
    (hx : ∀ i, x' i - x i ∈ Ideal.span (Set.range e)) :
    IsLogPreLift (e := e) x' (Fin.elim0 : Fin 0 → D) u := by
  obtain ⟨hspan, hdim, hred⟩ := hpre
  refine ⟨?_, hdim, hred⟩
  rw [← hspan]
  have he : ∀ {y : Fin m → D}, Ideal.span (Set.range e) ≤
      Ideal.span (Set.range y ∪ Set.range (Fin.elim0 : Fin 0 → D) ∪ Set.range u ∪ Set.range e) :=
    fun {_} => Ideal.span_mono Set.subset_union_right
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · have h2 : x' i = x i + (x' i - x i) := by ring
      rw [h2]
      exact add_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) (he (hx i))
    · exact j.elim0
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · have h2 : x i = x' i - (x' i - x i) := by ring
      rw [h2]
      exact sub_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) (he (hx i))
    · exact j.elim0
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

theorem logRegularForward_step (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) (h1 : logMu D e = 1)
    {f m : ℕ} (u : Fin f → D) (x : Fin m → D)
    (hpre : IsLogPreLift (e := e) x (Fin.elim0 : Fin 0 → D) u) {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ i, x i ∈ logRegularForward_lv e k) :
    ∃ c : Fin m → D, (∀ i, c i ∈ Ideal.span (Set.range e) ^ k) ∧
      ∀ i, x i + c i ∈ logRegularForward_lv e (k + 1) := by
  by_cases hall : ∀ i, x i ∈ logRegularForward_lv e (k + 1)
  · exact ⟨0, fun i => zero_mem _, fun i => by simpa using hall i⟩
  push Not at hall
  obtain ⟨i₁, hi₁⟩ := hall
  have hne : ∃ i, x i ≠ 0 := ⟨i₁, fun h => hi₁ (h ▸ zero_mem _)⟩
  obtain ⟨a, -, hamem, i₀, hi₀⟩ := logRegularForward_common hD x hne
  have hka : (k : ℝ) ≤ a := by
    by_contra h
    push Not at h
    exact hi₀ k h (hx i₀)
  have hak1 : (a : ℝ) < k + 1 := by
    by_contra h
    push Not at h
    exact hi₁ (logRegularForward_lv_anti e h (hamem i₁))
  have hapos : 0 < a := by
    have : (0 : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast hk) hka
    exact_mod_cast this
  obtain ⟨k', hk', c, hc, hcl⟩ := logRegularForward_analysis hD hs h1 u x hpre hapos hamem hi₀
  have hkk : k' = k := by
    rw [hk'] at hka hak1
    push_cast at hka hak1
    have h3 : k ≤ k' := by exact_mod_cast hka
    have h4 : k' < k + 1 := by exact_mod_cast hak1
    omega
  subst hkk
  refine ⟨c, hc, ?_⟩
  by_cases hall2 : ∀ i, x i + c i ∈ logRegularForward_lv e (k' + 1)
  · exact hall2
  push Not at hall2
  obtain ⟨i₂, hi₂⟩ := hall2
  have hne2 : ∃ i, x i + c i ≠ 0 := ⟨i₂, fun h => hi₂ (h ▸ zero_mem _)⟩
  have hpre2 : IsLogPreLift (e := e) (fun i => x i + c i) (Fin.elim0 : Fin 0 → D) u :=
    logRegularForward_preLift_of_sub hpre fun i => by
      simp only [add_sub_cancel_left]
      exact Ideal.pow_le_self (by omega) (hc i)
  obtain ⟨a2, -, hamem2, i₃, hi₃⟩ := logRegularForward_common hD (fun i => x i + c i) hne2
  obtain ⟨r₃, hr₃, hr₃mem⟩ := hcl i₃
  have ha2 : (k' : ℝ) < a2 := by
    by_contra h
    push Not at h
    exact hi₃ r₃ (by linarith) hr₃mem
  have ha2pos : 0 < a2 := by
    have : (0 : ℝ) < a2 := lt_of_le_of_lt (by positivity) ha2
    exact_mod_cast this
  obtain ⟨k2, hk2, -, -, -⟩ := logRegularForward_analysis hD hs h1 u _ hpre2 ha2pos hamem2 hi₃
  rw [hk2] at ha2
  push_cast at ha2
  have h5 : k' < k2 := by exact_mod_cast ha2
  intro i
  refine logRegularForward_lv_anti e ?_ (hamem2 i)
  rw [hk2]
  push_cast
  exact_mod_cast h5

end Step

section Forward

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_mem_of_forall [IsNoetherianRing D] (J : Ideal D) {y : D}
    (hy : ∀ n : ℕ, y ∈ J ⊔ maximalIdeal D ^ n) : y ∈ J := by
  by_cases hJ : J = ⊤
  · rw [hJ]
    exact Submodule.mem_top
  have : Nontrivial (D ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (D ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal D).map (Ideal.Quotient.mk J) = maximalIdeal (D ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have h0 : Ideal.Quotient.mk J y ∈ ⨅ n : ℕ, maximalIdeal (D ⧸ J) ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    rw [← hmap, ← Ideal.map_pow]
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) (hy n)
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at h1
    exact h1
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h0
  exact h0

end Forward

section Forward2

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_forward_pos (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) (h1 : logMu D e = 1) :
    IsRegularLocalRing D ∧ IsRegularLocalRing (D ⧸ Ideal.span (Set.range e)) := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  obtain ⟨hnt, hSreg⟩ := logRegularForward_stratum_regular hD h1
  have := hSreg
  set I := Ideal.span (Set.range e) with hI
  have hIm : I ≤ maximalIdeal D :=
    Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hD.mem_maximalIdeal k)
  have hradm : I.radical ≤ maximalIdeal D :=
    ((maximalIdeal.isMaximal D).isPrime.radical_le_iff).mpr hIm

  obtain ⟨n₁, ub, hn₁, hub⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (logStratum D e)
  let u : Fin n₁ → D := fun i => (Ideal.Quotient.mk_surjective (ub i)).choose
  have hu : ∀ i, logStratumMk D e (u i) = ub i := fun i =>
    (Ideal.Quotient.mk_surjective (ub i)).choose_spec
  have hmapS : (maximalIdeal D).map (logStratumMk D e) = maximalIdeal (logStratum D e) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hum : ∀ i, u i ∈ maximalIdeal D := by
    intro i
    by_contra hui
    have hu' : IsUnit (logStratumMk D e (u i)) := ((IsLocalRing.notMem_maximalIdeal.mp hui)).map _
    rw [hu i] at hu'
    exact (hub ▸ Ideal.subset_span ⟨i, rfl⟩ : ub i ∈ maximalIdeal (logStratum D e)) hu'

  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian I.radical)
  have hxrad : ∀ i, x i ∈ I.radical := fun i => hx ▸ Ideal.subset_span ⟨i, rfl⟩

  have hdimS : ringKrullDim (logStratum D e) = ringKrullDim (D ⧸ I) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  have hdim : ringKrullDim D = ((0 + n₁ + s : ℕ) : WithBot ℕ∞) := by
    rw [← hD.dim_quotient, ← hdimS, hn₁]
    push_cast
    ring_nf

  have hm : Ideal.span (Set.range x ∪ Set.range (Fin.elim0 : Fin 0 → D) ∪ Set.range u ∪
      Set.range e) = maximalIdeal D := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · exact hradm (hxrad i)
      · exact j.elim0
      · exact hum k
      · exact hD.mem_maximalIdeal j
    · intro z hz
      have hz' : logStratumMk D e z ∈ Ideal.span (Set.range ub) := by
        rw [hub, ← hmapS]
        exact Ideal.mem_map_of_mem _ hz
      have hmapu : (Ideal.span (Set.range u)).map (logStratumMk D e) = Ideal.span (Set.range ub) := by
        rw [Ideal.map_span, ← Set.range_comp]
        congr 1
        ext y
        simp [hu]
      rw [← hmapu, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz'
      obtain ⟨y, hy, hyz⟩ := hz'
      have hd : z - y ∈ I.radical := by
        rw [← Ideal.Quotient.eq]
        exact hyz.symm
      rw [← hx] at hd
      have h2 : z = y + (z - y) := by ring
      rw [h2]
      refine add_mem (Ideal.span_mono (fun w hw => Or.inl (Or.inr hw)) hy)
        (Ideal.span_mono (fun w hw => Or.inl (Or.inl (Or.inl hw))) hd)
  have hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e ((Fin.elim0 : Fin 0 → D) j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M := by
    refine ⟨0, ?_⟩
    rw [zero_add, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top, hmapS, ← hub]
    congr 1
    ext y
    simp [hu]
  have hpre : IsLogPreLift (e := e) x (Fin.elim0 : Fin 0 → D) u := ⟨hm, hdim, hred⟩

  have hx1 : ∀ i, x i ∈ logRegularForward_lv e 1 := by
    by_cases hz : ∀ i, x i = 0
    · intro i
      rw [hz i]
      exact zero_mem _
    push Not at hz
    obtain ⟨a, -, hamem, i₀, hi₀⟩ := logRegularForward_common hD x hz
    obtain ⟨K, hK⟩ := hxrad i₀
    have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, pow_zero] at hK
        exact absurd ((Ideal.eq_top_iff_one _).mpr (hIm hK)) (maximalIdeal.isMaximal D).ne_top
      · exact h
    have hlvK : x i₀ ∈ logRegularForward_lv e (1 / K) := by
      refine logRegularForward_lv_of_pow e hKpos ?_
      have := logRegularForward_pow_le_lv e 1 (by rw [pow_one]; exact hK)
      simpa using this
    have ha : (1 / K : ℝ) ≤ a := by
      by_contra h
      push Not at h
      exact hi₀ _ h hlvK
    have hapos : 0 < a := by
      have : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) ha
      exact_mod_cast this
    obtain ⟨k, hk, -, -, -⟩ := logRegularForward_analysis hD hs h1 u x hpre hapos hamem hi₀
    have hk1 : 1 ≤ k := by
      rw [hk] at hapos
      exact_mod_cast hapos
    intro i
    refine logRegularForward_lv_anti e ?_ (hamem i)
    rw [hk]
    exact_mod_cast hk1

  let Q : ℕ → (Fin m → D) → Prop := fun k y =>
    (∀ i, y i - x i ∈ I) ∧ ∀ i, y i ∈ logRegularForward_lv e ((k : ℝ) + 1)
  have hstep : ∀ (k : ℕ) (y : {y : Fin m → D // Q k y}), ∃ c : Fin m → D,
      (∀ i, c i ∈ I ^ (k + 1)) ∧ Q (k + 1) (y.1 + c) := by
    rintro k ⟨y, hy1, hy2⟩
    have hprey := logRegularForward_preLift_of_sub hpre hy1
    obtain ⟨c, hc, hcl⟩ := logRegularForward_step hD hs h1 u y hprey (k := k + 1) (by omega)
      (fun i => by exact_mod_cast hy2 i)
    refine ⟨c, hc, fun i => ?_, fun i => ?_⟩
    · have h6 : (y + c) i - x i = (y i - x i) + c i := by
        simp only [Pi.add_apply]
        ring
      rw [h6]
      exact add_mem (hy1 i) (Ideal.pow_le_self (by omega) (hc i))
    · have := hcl i
      push_cast at this ⊢
      exact this
  choose C hC using hstep
  let seq : (k : ℕ) → {y : Fin m → D // Q k y} := fun k =>
    Nat.rec (motive := fun k => {y : Fin m → D // Q k y})
      ⟨x, fun i => by simp, fun i => by simpa using hx1 i⟩
      (fun k ih => ⟨ih.1 + C k ih, (hC k ih).2⟩) k
  have hseq0 : (seq 0).1 = x := rfl
  have hseqs : ∀ k, (seq (k + 1)).1 = (seq k).1 + C k (seq k) := fun k => rfl
  have hcauchy : ∀ k l, k ≤ l → ∀ i, (seq l).1 i - (seq k).1 i ∈ I ^ (k + 1) := by
    intro k l hkl i
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      rw [hseqs l]
      have h7 : ((seq l).1 + C l (seq l)) i - (seq k).1 i =
          ((seq l).1 i - (seq k).1 i) + C l (seq l) i := by
        simp only [Pi.add_apply]
        ring
      rw [h7]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega) ((hC l (seq l)).1 i))
  have hIpow : ∀ n, I ^ n ≤ maximalIdeal D ^ n := fun n => Ideal.pow_right_mono hIm n
  have hx0 : ∀ i, x i ∈ I := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal D) inferInstance
      (f := fun n => (seq n).1 i) (fun {a b} hab => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have h8 := hcauchy a b hab i
        have h9 : (seq a).1 i - (seq b).1 i ∈ I ^ (a + 1) := by
          rw [← neg_sub]
          exact neg_mem h8
        exact Ideal.pow_le_pow_right (by omega) (hIpow _ h9))
    have hLk : ∀ k, L - (seq k).1 i ∈ I ^ (k + 1) := by
      intro k
      apply logRegularForward_mem_of_forall
      intro n
      have h3 := hL (max n k)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h3
      have h4 : L - (seq k).1 i =
          ((seq (max n k)).1 i - (seq k).1 i) - ((seq (max n k)).1 i - L) := by ring
      rw [h4]
      exact sub_mem (Ideal.mem_sup_left (hcauchy k _ (le_max_right _ _) i))
        (Ideal.mem_sup_right (Ideal.pow_le_pow_right (le_max_left _ _) h3))
    have hLlv : ∀ k : ℕ, L ∈ logRegularForward_lv e ((k : ℝ) + 1) := by
      intro k
      have h5 : L = (seq k).1 i + (L - (seq k).1 i) := by ring
      rw [h5]
      refine add_mem ((seq k).2.2 i) ?_
      have := logRegularForward_pow_le_lv e (k + 1) (hLk k)
      push_cast at this
      exact this
    have hL0 : L = 0 := by
      by_contra hL0
      obtain ⟨a, -, ha⟩ := logRegularForward_discrete hD hL0
      obtain ⟨k, hk⟩ := exists_nat_gt (a : ℝ)
      have := (ha ((k : ℝ) + 1)).mp (hLlv k)
      linarith
    have := hLk 0
    rw [hL0, hseq0, zero_sub, zero_add, pow_one] at this
    simpa using neg_mem this

  have hrad : I.radical = I := by
    refine le_antisymm ?_ Ideal.le_radical
    rw [← hx, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx0 i
  refine ⟨?_, ?_⟩
  · have hm' : maximalIdeal D = Ideal.span (Set.range u ∪ Set.range e) := by
      rw [← hm]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
        · exact Ideal.span_mono (fun w hw => Or.inr hw) (hx0 i)
        · exact j.elim0
        · exact Ideal.subset_span (Or.inl ⟨k, rfl⟩)
        · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      · rw [Ideal.span_le]
        rintro z (⟨k, rfl⟩ | ⟨j, rfl⟩)
        · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
        · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    have hcardle : ∀ {α : Type u} {n : ℕ} (v : Fin n → α), (Set.range v).ncard ≤ n := by
      intro α n v
      classical
      have h10 : Set.range v = ((Finset.univ.image v : Finset α) : Set α) := by simp
      rw [h10, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hm', hdim]
    have h11 : (Ideal.span (Set.range u ∪ Set.range e)).spanFinrank ≤
        (Set.range u ∪ Set.range e).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (R := D)
        ((Set.finite_range u).union (Set.finite_range e))
    have h12 : (Set.range u ∪ Set.range e).ncard ≤ n₁ + s :=
      (Set.ncard_union_le _ _).trans (add_le_add (hcardle u) (hcardle e))
    have h13 : (Ideal.span (Set.range u ∪ Set.range e)).spanFinrank ≤ 0 + n₁ + s := by omega
    exact_mod_cast h13
  · exact IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hrad)

end Forward2

section Forward3

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logRegularForward_forward (hD : IsLogGerm D e p₀ N₀) (h1 : logMu D e = 1) :
    IsRegularLocalRing D ∧ IsRegularLocalRing (D ⧸ Ideal.span (Set.range e)) := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    obtain ⟨hnt, hSreg⟩ := logRegularForward_stratum_regular hD h1
    have := hD.isReduced
    have hspan : Ideal.span (Set.range e) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    have hrad : (Ideal.span (Set.range e)).radical = ⊥ := by
      rw [hspan, ← Ideal.zero_eq_bot]
      exact nilradical_eq_zero D
    have := hSreg
    have hDreg : IsRegularLocalRing D :=
      IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq hrad).trans (RingEquiv.quotientBot D))
    refine ⟨hDreg, ?_⟩
    exact IsRegularLocalRing.of_ringEquiv
      ((RingEquiv.quotientBot D).symm.trans (Ideal.quotEquivOfEq hspan.symm))
  · exact logRegularForward_forward_pos hD hs h1

end Forward3

end LargeCharacteristic.Mixed

end
