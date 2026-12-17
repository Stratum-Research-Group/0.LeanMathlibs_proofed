import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ κ : Type*} [Field κ]

def lengthBoundsOrderIdeal (σ κ : Type*) [Field κ] (k : ℕ) : Ideal (MvPowerSeries σ κ) where
  carrier := {f | ∀ μ : σ →₀ ℕ, μ.degree < k → coeff μ f = 0}
  add_mem' := by
    intro f g hf hg μ hμ
    simp [hf μ hμ, hg μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro c f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hle : p.2.degree < k := by
      have : μ.degree = p.1.degree + p.2.degree := by rw [← hp', map_add]
      omega
    rw [hf p.2 hle, mul_zero]

theorem lengthBounds_mem_orderIdeal_iff {k : ℕ} {f : MvPowerSeries σ κ} :
    f ∈ lengthBoundsOrderIdeal σ κ k ↔ ∀ μ : σ →₀ ℕ, μ.degree < k → coeff μ f = 0 :=
  Iff.rfl

private theorem lengthBounds_monomial_mem_pow (μ : σ →₀ ℕ) :
    (monomial μ (1 : κ)) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) ^ μ.degree := by
  classical
  induction μ using Finsupp.induction with
  | zero => simp
  | single_add i a ν hi ha ih =>
    rw [map_add, Finsupp.degree_single, pow_add, ← mul_one (1 : κ), ← monomial_mul_monomial,
      ← X_pow_eq]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) a) ih

theorem lengthBounds_pow_span_X_le_orderIdeal (k : ℕ) :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) ^ k ≤ lengthBoundsOrderIdeal σ κ k := by
  classical
  induction k with
  | zero => intro f _ μ hμ; omega
  | succ k ih =>
    rw [pow_succ, Ideal.mul_le]
    intro f hf g hg μ hμ
    have hg' : ∀ ν : σ →₀ ℕ, ν.degree < 1 → coeff ν g = 0 := by
      intro ν hν
      have hν0 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).mp (by omega)
      subst hν0
      have : g ∈ RingHom.ker (constantCoeff (σ := σ) (R := κ)) := by
        refine (Ideal.span_le.mpr ?_) hg
        rintro _ ⟨i, rfl⟩
        simp
      simpa using this
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsum : μ.degree = p.1.degree + p.2.degree := by rw [← hp', map_add]
    by_cases h1 : p.1.degree < k
    · rw [ih hf p.1 h1, zero_mul]
    · rw [hg' p.2 (by omega), mul_zero]

theorem lengthBounds_orderIdeal_le_pow_span_X [Finite σ] (k : ℕ) :
    lengthBoundsOrderIdeal σ κ k ≤ Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) ^ k := by
  classical
  intro f hf
  have hfin := Finsupp.finite_of_degree_eq (σ := σ) k
  let S : Finset (σ →₀ ℕ) := hfin.toFinset
  have hS : ∀ μ, μ ∈ S ↔ μ.degree = k := fun μ => by simp [S]
  have hch : ∀ ν : σ →₀ ℕ, ∃ μ : σ →₀ ℕ, k ≤ ν.degree → μ ≤ ν ∧ μ.degree = k := by
    intro ν
    by_cases h : k ≤ ν.degree
    · obtain ⟨μ, h1, h2⟩ := Finsupp.exists_le_degree_eq ν k h
      exact ⟨μ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hch
  let g : (σ →₀ ℕ) → MvPowerSeries σ κ := fun μ =>
    fun l => if c (l + μ) = μ then coeff (l + μ) f else 0
  have hg : ∀ μ l, coeff l (g μ) = if c (l + μ) = μ then coeff (l + μ) f else 0 :=
    fun _ _ => rfl
  have hfg : f = ∑ μ ∈ S, monomial μ 1 * g μ := by
    ext ν
    rw [map_sum]
    simp only [coeff_monomial_mul, one_mul]
    by_cases hν : k ≤ ν.degree
    · obtain ⟨hcν, hcd⟩ := hc ν hν
      rw [Finset.sum_eq_single (c ν)]
      · rw [if_pos hcν, hg, tsub_add_cancel_of_le hcν, if_pos rfl]
      · intro μ _ hμ
        split_ifs with h
        · rw [hg, tsub_add_cancel_of_le h, if_neg (fun h' => hμ h'.symm)]
        · rfl
      · intro h
        exact absurd ((hS _).mpr hcd) h
    · rw [hf ν (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro μ hμ
      rw [if_neg]
      intro hle
      have := Finsupp.degree_mono hle
      rw [(hS μ).mp hμ] at this
      omega
  rw [hfg]
  refine Ideal.sum_mem _ fun μ hμ => Ideal.mul_mem_right _ _ ?_
  have := lengthBounds_monomial_mem_pow (κ := κ) μ
  rwa [(hS μ).mp hμ] at this

theorem lengthBounds_pow_span_X_eq_orderIdeal [Finite σ] (k : ℕ) :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) ^ k = lengthBoundsOrderIdeal σ κ k :=
  le_antisymm (lengthBounds_pow_span_X_le_orderIdeal k) (lengthBounds_orderIdeal_le_pow_span_X k)

end LargeCharacteristic

namespace LargeCharacteristic

open MvPowerSeries

variable {σ κ : Type*} [Field κ]

def lengthBoundsCount (σ : Type*) (k : ℕ) : ℕ := Nat.card {μ : σ →₀ ℕ // μ.degree < k}

def lengthBoundsLowCoeffs (σ κ : Type*) [Field κ] (k : ℕ) :
    MvPowerSeries σ κ →ₗ[κ] ({μ : σ →₀ ℕ // μ.degree < k} → κ) :=
  LinearMap.pi fun μ => coeff μ.1

theorem lengthBounds_lowCoeffs_surjective [Finite σ] (k : ℕ) :
    Function.Surjective (lengthBoundsLowCoeffs σ κ k) := by
  classical
  have : Finite {μ : σ →₀ ℕ // μ.degree < k} := (Finsupp.finite_of_degree_lt k).to_subtype
  have : Fintype {μ : σ →₀ ℕ // μ.degree < k} := Fintype.ofFinite _
  intro v
  refine ⟨∑ μ, monomial μ.1 (v μ), ?_⟩
  funext ν
  simp only [lengthBoundsLowCoeffs, LinearMap.pi_apply, map_sum, coeff_monomial]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro μ _ hμ
    rw [if_neg]
    intro h
    exact hμ (Subtype.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ ν) h

theorem lengthBounds_ker_lowCoeffs (k : ℕ) :
    LinearMap.ker (lengthBoundsLowCoeffs σ κ k) =
      (lengthBoundsOrderIdeal σ κ k).restrictScalars κ := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, lengthBounds_mem_orderIdeal_iff]
  constructor
  · intro h μ hμ
    exact congrFun h ⟨μ, hμ⟩
  · intro h
    funext μ
    exact h μ.1 μ.2

theorem lengthBounds_length_quotient_orderIdeal [Finite σ] (k : ℕ) :
    Module.length κ (MvPowerSeries σ κ ⧸ lengthBoundsOrderIdeal σ κ k) = lengthBoundsCount σ k := by
  classical
  have : Finite {μ : σ →₀ ℕ // μ.degree < k} := (Finsupp.finite_of_degree_lt k).to_subtype
  have : Fintype {μ : σ →₀ ℕ // μ.degree < k} := Fintype.ofFinite _
  let e : (MvPowerSeries σ κ ⧸ lengthBoundsOrderIdeal σ κ k) ≃ₗ[κ]
      ({μ : σ →₀ ℕ // μ.degree < k} → κ) :=
    (Submodule.Quotient.restrictScalarsEquiv κ (lengthBoundsOrderIdeal σ κ k)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (lengthBounds_ker_lowCoeffs k).symm).trans
        ((lengthBoundsLowCoeffs σ κ k).quotKerEquivOfSurjective
          (lengthBounds_lowCoeffs_surjective k)))
  rw [e.length_eq, Module.length_eq_finrank, Module.finrank_fintype_fun_eq_card, lengthBoundsCount,
    Nat.card_eq_fintype_card]

instance lengthBounds_isLocalHom_C : IsLocalHom (algebraMap κ (MvPowerSeries σ κ)) := by
  refine isLocalHom_of_leftInverse (constantCoeff (σ := σ) (R := κ)) ?_
  intro c
  simp [MvPowerSeries.algebraMap_apply]

theorem lengthBounds_length_residueField :
    Module.length (IsLocalRing.ResidueField κ) (IsLocalRing.ResidueField (MvPowerSeries σ κ)) = 1 := by
  have hs : Function.Surjective (algebraMap (IsLocalRing.ResidueField κ)
      (IsLocalRing.ResidueField (MvPowerSeries σ κ))) := by
    intro y
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨IsLocalRing.residue κ (constantCoeff f), ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_constantCoeff]
    simp [MvPowerSeries.algebraMap_apply]
  rw [Module.length_eq_of_surjective hs]
  exact Module.length_eq_one _ _

theorem lengthBounds_length_eq_length_field (M : Type*) [AddCommGroup M]
    [Module (MvPowerSeries σ κ) M] [Module κ M] [IsScalarTower κ (MvPowerSeries σ κ) M] :
    Module.length (MvPowerSeries σ κ) M = Module.length κ M := by
  rw [IsLocalRing.length_restrictScalars κ (MvPowerSeries σ κ) M, lengthBounds_length_residueField,
    mul_one]

end LargeCharacteristic

namespace LargeCharacteristic

open MvPowerSeries

variable {σ κ : Type*} [Field κ]

theorem lengthBounds_mem_orderIdeal_iff_le_order {k : ℕ} {f : MvPowerSeries σ κ} :
    f ∈ lengthBoundsOrderIdeal σ κ k ↔ (k : ℕ∞) ≤ f.order := by
  rw [lengthBounds_mem_orderIdeal_iff]
  constructor
  · exact nat_le_order
  · intro h μ hμ
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hμ) h)

theorem lengthBounds_mul_mem_orderIdeal_iff {a : MvPowerSeries σ κ} (ha : a ≠ 0) (k : ℕ)
    (g : MvPowerSeries σ κ) :
    a * g ∈ lengthBoundsOrderIdeal σ κ k ↔ g ∈ lengthBoundsOrderIdeal σ κ (k - a.order.toNat) := by
  rw [lengthBounds_mem_orderIdeal_iff_le_order, lengthBounds_mem_orderIdeal_iff_le_order, order_mul]
  generalize he : a.order.toNat = e
  have he' : (e : ℕ∞) = a.order := he ▸ (ne_zero_iff_order_finite.mp ha)
  rw [← he']
  induction g.order using ENat.recTopCoe with
  | top => simp
  | coe m =>
    norm_cast
    omega

variable [Finite σ]

theorem lengthBounds_length_quotient_span_sup {a : MvPowerSeries σ κ} (ha : a ≠ 0) (k : ℕ) :
    Module.length κ (MvPowerSeries σ κ ⧸ (Ideal.span {a} ⊔ lengthBoundsOrderIdeal σ κ k)) =
      ((lengthBoundsCount σ k - lengthBoundsCount σ (k - a.order.toNat) : ℕ) : ℕ∞) := by
  let V := MvPowerSeries σ κ
  let e := a.order.toNat
  have hle : lengthBoundsOrderIdeal σ κ (k - e) ≤
      Submodule.comap (LinearMap.mulLeft V a) (lengthBoundsOrderIdeal σ κ k) := by
    intro g hg
    exact (lengthBounds_mul_mem_orderIdeal_iff ha k g).mpr hg
  let f : (V ⧸ lengthBoundsOrderIdeal σ κ (k - e)) →ₗ[κ] V ⧸ lengthBoundsOrderIdeal σ κ k :=
    (Submodule.mapQ _ _ (LinearMap.mulLeft V a) hle).restrictScalars κ
  let g : (V ⧸ lengthBoundsOrderIdeal σ κ k) →ₗ[κ]
      V ⧸ (Ideal.span {a} ⊔ lengthBoundsOrderIdeal σ κ k) :=
    (Submodule.mapQ _ _ LinearMap.id (by
      intro x hx
      exact Ideal.mem_sup_right hx)).restrictScalars κ
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker] at hx
    change Submodule.Quotient.mk (a * y) = (0 : V ⧸ lengthBoundsOrderIdeal σ κ k) at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (lengthBounds_mul_mem_orderIdeal_iff ha k y).mp hx
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hex : Function.Exact f g := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk y = (0 : V ⧸ (Ideal.span {a} ⊔ lengthBoundsOrderIdeal σ κ k)) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      change Submodule.Quotient.mk (a * c) = Submodule.Quotient.mk (c * a + v)
      rw [Submodule.Quotient.eq]
      have : a * c - (c * a + v) = -v := by ring
      rw [this]
      exact Submodule.neg_mem _ hv
    · rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ z
      change Submodule.Quotient.mk (a * c) = Submodule.Quotient.mk y at hz
      rw [Submodule.Quotient.eq] at hz
      have : y = a * c - (a * c - y) := by ring
      rw [this]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self a))) (Ideal.mem_sup_right hz)
  have h := Module.length_eq_add_of_exact f g hf hg hex
  rw [lengthBounds_length_quotient_orderIdeal, lengthBounds_length_quotient_orderIdeal] at h
  have hT : Module.length κ (V ⧸ (Ideal.span {a} ⊔ lengthBoundsOrderIdeal σ κ k)) ≠ ⊤ := by
    intro hT
    rw [hT] at h
    simp at h
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hT
  rw [← ht] at h ⊢
  have h' : lengthBoundsCount σ k = lengthBoundsCount σ (k - a.order.toNat) + t := by
    exact_mod_cast h
  congr 1
  omega

end LargeCharacteristic

namespace LargeCharacteristic

open scoped TensorProduct

section Modules

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R]

theorem lengthBounds_smul_top_le_comap {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] (g : M →ₗ[R] P) (I : Ideal R) :
    (I • ⊤ : Submodule R M) ≤ (I • ⊤ : Submodule R P).comap g :=
  Submodule.smul_le.mpr fun r hr m _ => by
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

theorem lengthBounds_length_le_add {N M P : Type*} [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower S R N] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower S R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (I : Ideal R) :
    Module.length S (M ⧸ (I • ⊤ : Submodule R M)) ≤
      Module.length S (N ⧸ (I • ⊤ : Submodule R N)) +
        Module.length S (P ⧸ (I • ⊤ : Submodule R P)) := by
  let fq := Submodule.mapQ _ _ f (lengthBounds_smul_top_le_comap f I)
  let gq := Submodule.mapQ _ _ g (lengthBounds_smul_top_le_comap g I)
  have hgq : Function.Surjective gq := by
    intro x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨m, rfl⟩ := hg p
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  have hker : LinearMap.ker gq ≤ LinearMap.range fq := by
    intro x hx
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker] at hx
    change Submodule.Quotient.mk (g m) = (0 : P ⧸ (I • ⊤ : Submodule R P)) at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    have htop : (I • ⊤ : Submodule R P) = (I • ⊤ : Submodule R M).map g := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
    rw [htop] at hx
    obtain ⟨y, hy, hgy⟩ := hx
    obtain ⟨n, hn⟩ := (hfg (m - y)).mp (by rw [map_sub, hgy, sub_self])
    refine ⟨Submodule.Quotient.mk n, ?_⟩
    change Submodule.Quotient.mk (f n) = Submodule.Quotient.mk m
    rw [Submodule.Quotient.eq, hn, sub_sub_cancel_left]
    exact Submodule.neg_mem _ hy
  have h1 := Module.length_eq_add_of_exact ((LinearMap.ker gq).subtype.restrictScalars S)
    (gq.restrictScalars S) Subtype.val_injective hgq (LinearMap.exact_subtype_ker_map gq)
  rw [h1]
  gcongr
  calc Module.length S (LinearMap.ker gq)
      ≤ Module.length S (LinearMap.range fq) :=
        Module.length_le_of_injective ((Submodule.inclusion hker).restrictScalars S)
          (Submodule.inclusion_injective hker)
    _ ≤ Module.length S (N ⧸ (I • ⊤ : Submodule R N)) :=
        Module.length_le_of_surjective (fq.rangeRestrict.restrictScalars S)
          fq.surjective_rangeRestrict

theorem lengthBounds_length_le_of_generators {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower S R M] (J : Ideal R) (hJ : ∀ r ∈ J, ∀ m : M, r • m = 0) {s : ℕ}
    (v : Fin s → M) (hv : ∀ m : M, ∃ c : Fin s → R, ∑ i, c i • v i = m) :
    Module.length S M ≤ s * Module.length S (R ⧸ J) := by
  let ψ : Fin s → (R ⧸ J) →ₗ[R] M := fun i =>
    Submodule.liftQ J (LinearMap.toSpanSingleton R M (v i)) (fun r hr => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hJ r hr (v i))
  let Φ : (Fin s → R ⧸ J) →ₗ[R] M := ∑ i, (ψ i).comp (LinearMap.proj i)
  have hΦ : Function.Surjective Φ := by
    intro m
    obtain ⟨c, hc⟩ := hv m
    refine ⟨fun i => Ideal.Quotient.mk J (c i), ?_⟩
    rw [← hc]
    simp only [Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  calc Module.length S M ≤ Module.length S (Fin s → R ⧸ J) :=
        Module.length_le_of_surjective (Φ.restrictScalars S) hΦ
    _ = s * Module.length S (R ⧸ J) := by
        rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem lengthBounds_length_pi_quotient (I : Ideal R) (r : ℕ) :
    Module.length S ((Fin r → R) ⧸ (I • ⊤ : Submodule R (Fin r → R))) =
      r * Module.length S (R ⧸ I) := by
  apply le_antisymm
  · refine lengthBounds_length_le_of_generators I ?_ (fun i => Submodule.Quotient.mk (Pi.single i 1))
      ?_
    · intro a ha m
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro x
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      refine ⟨m, ?_⟩
      have hm : m = ∑ i, m i • (Pi.single i 1 : Fin r → R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hm]
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
  · let π : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) := LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i)
    let πq := Submodule.liftQ (I • ⊤ : Submodule R (Fin r → R)) π (by
      refine Submodule.smul_le.mpr fun a ha m _ => ?_
      rw [LinearMap.mem_ker]
      funext i
      simp only [π, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, Pi.smul_apply, smul_eq_mul, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right _ ha)
    have hπq : Function.Surjective πq := by
      intro w
      refine ⟨Submodule.Quotient.mk fun i => (Submodule.mkQ_surjective I (w i)).choose, ?_⟩
      funext i
      exact (Submodule.mkQ_surjective I (w i)).choose_spec
    calc (r : ℕ∞) * Module.length S (R ⧸ I) = Module.length S (Fin r → R ⧸ I) := by
          rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ _ := Module.length_le_of_surjective (πq.restrictScalars S) hπq

end Modules

section FreeSubmodule

variable {R : Type*} [CommRing R] [IsDomain R]

theorem lengthBounds_exists_free {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ g : (Fin (genericRank R M) → R) →ₗ[R] M, Function.Injective g ∧
      ∃ a : R, a ≠ 0 ∧ ∀ m : M, a • m ∈ LinearMap.range g := by
  classical
  let K := FractionRing R
  let ι : M → K ⊗[R] M := fun m => (1 : K) ⊗ₜ[R] m
  have key : ∀ z : K ⊗[R] M, z ∈ Submodule.span K (Set.range ι) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul k m =>
      have : k ⊗ₜ[R] m = k • ι m := by
        simp only [ι, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hspan : Submodule.span K (Set.range ι) = ⊤ := eq_top_iff.mpr fun z _ => key z
  obtain ⟨T, a, ha, hsp, hli⟩ := exists_linearIndependent' K ι
  have : Finite T := hli.finite
  have : Fintype T := Fintype.ofFinite T
  let b : Module.Basis T K (K ⊗[R] M) := Module.Basis.mk hli (by rw [hsp, hspan])
  have hcard : Fintype.card T = genericRank R M := by
    rw [genericRank, Module.finrank_eq_card_basis b]
  let e : Fin (genericRank R M) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let m : Fin (genericRank R M) → M := fun j => a (e j)
  let g : (Fin (genericRank R M) → R) →ₗ[R] M :=
    ∑ j, (LinearMap.proj j : (Fin (genericRank R M) → R) →ₗ[R] R).smulRight (m j)
  have hg : ∀ c, g c = ∑ j, c j • m j := by
    intro c
    simp [g]
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, hg] at hc
    have hli' : LinearIndependent K (fun j => ι (m j)) := hli.comp e e.injective
    have h0 : ∑ j, algebraMap R K (c j) • ι (m j) = 0 := by
      have : ι (∑ j, c j • m j) = 0 := by rw [hc]; simp [ι]
      rw [← this]
      simp only [ι, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_smul]
    have := Fintype.linearIndependent_iff.mp hli' _ h0
    rw [Submodule.mem_bot]
    funext j
    exact IsFractionRing.injective R K ((this j).trans (map_zero _).symm)
  refine ⟨g, hinj, ?_⟩
  have hrank := genericRank_eq_add_of_exact g (LinearMap.range g).mkQ hinj
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
  rw [genericRank_fin_fun] at hrank
  have h0 : genericRank R (M ⧸ LinearMap.range g) = 0 := by omega
  obtain ⟨a, ha0, ha⟩ := genericRank_eq_zero_iff.mp h0
  refine ⟨a, ha0, fun x => ?_⟩
  have := ha (Submodule.Quotient.mk x)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

end FreeSubmodule

end LargeCharacteristic

namespace LargeCharacteristic

open MvPowerSeries

section Quot

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R]

theorem lengthBounds_length_quotient_le_of_annihilator {P : Type*} [AddCommGroup P] [Module R P]
    [Module S P] [IsScalarTower S R P] (a : R) (ha : ∀ p : P, a • p = 0) {s : ℕ} (v : Fin s → P)
    (hv : Submodule.span R (Set.range v) = ⊤) (I : Ideal R) :
    Module.length S (P ⧸ (I • ⊤ : Submodule R P)) ≤
      s * Module.length S (R ⧸ (Ideal.span {a} ⊔ I)) := by
  refine lengthBounds_length_le_of_generators _ ?_ (fun i => Submodule.Quotient.mk (v i)) ?_
  · intro r hr x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    rw [add_smul, mul_smul, ha, smul_zero, zero_add]
    exact Submodule.smul_mem_smul hw Submodule.mem_top
  · intro x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    have hp : p ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hp
    refine ⟨c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]

end Quot

variable {σ κ : Type*} [Field κ] [Finite σ]

theorem lengthBounds_isDomain : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _

attribute [local instance] lengthBounds_isDomain

theorem lengthBounds_length_estimate (M : Type*) [AddCommGroup M] [Module (MvPowerSeries σ κ) M]
    [Module κ M] [IsScalarTower κ (MvPowerSeries σ κ) M] [Module.Finite (MvPowerSeries σ κ) M] :
    ∃ c e : ℕ, ∀ k : ℕ,
      Module.length κ (M ⧸ (lengthBoundsOrderIdeal σ κ k • ⊤ : Submodule (MvPowerSeries σ κ) M)) ≤
        ((genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ k +
          c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e)) : ℕ) : ℕ∞) ∧
      ((genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ k : ℕ) : ℕ∞) ≤
        Module.length κ (M ⧸ (lengthBoundsOrderIdeal σ κ k • ⊤ : Submodule (MvPowerSeries σ κ) M)) +
          ((c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e)) : ℕ) : ℕ∞) := by
  obtain ⟨g, hg, a, ha0, ha⟩ := lengthBounds_exists_free (R := MvPowerSeries σ κ) (M := M)
  let f : M →ₗ[MvPowerSeries σ κ] (Fin (genericRank (MvPowerSeries σ κ) M) → MvPowerSeries σ κ) :=
    (LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range g) (a • LinearMap.id) (fun m => ha m)
  have hfg : ∀ x, f (g x) = a • x := by
    intro x
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq]
    ext1
    simp
  obtain ⟨s, v, hv⟩ := Module.Finite.exists_fin (R := MvPowerSeries σ κ)
    (M := M ⧸ LinearMap.range g)
  obtain ⟨s', v', hv'⟩ := Module.Finite.exists_fin (R := MvPowerSeries σ κ)
    (M := (Fin (genericRank (MvPowerSeries σ κ) M) → MvPowerSeries σ κ) ⧸ LinearMap.range f)
  have hP : ∀ p : M ⧸ LinearMap.range g, a • p = 0 := by
    intro p
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ p
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ha m
  have hQ : ∀ q : (Fin (genericRank (MvPowerSeries σ κ) M) → MvPowerSeries σ κ) ⧸ LinearMap.range f, a • q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g x, hfg x⟩
  refine ⟨s + s', a.order.toNat, fun k => ?_⟩
  have hT := lengthBounds_length_quotient_span_sup ha0 k
  have hF := lengthBounds_length_quotient_orderIdeal (σ := σ) (κ := κ) k
  have hfree := lengthBounds_length_pi_quotient (S := κ) (lengthBoundsOrderIdeal σ κ k) (genericRank (MvPowerSeries σ κ) M)
  rw [hF] at hfree
  have hPl := lengthBounds_length_quotient_le_of_annihilator (S := κ) a hP v hv
    (lengthBoundsOrderIdeal σ κ k)
  have hQl := lengthBounds_length_quotient_le_of_annihilator (S := κ) a hQ v' hv'
    (lengthBoundsOrderIdeal σ κ k)
  rw [hT] at hPl hQl
  have hup := lengthBounds_length_le_add (S := κ) g (LinearMap.range g).mkQ
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range g) (lengthBoundsOrderIdeal σ κ k)
  have hlow := lengthBounds_length_le_add (S := κ) f (LinearMap.range f).mkQ
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f) (lengthBoundsOrderIdeal σ κ k)
  rw [hfree] at hup hlow
  constructor
  · refine hup.trans ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    refine add_le_add le_rfl (hPl.trans ?_)
    gcongr
    exact_mod_cast Nat.le_add_right s s'
  · rw [Nat.cast_mul, Nat.cast_mul]
    refine hlow.trans ?_
    refine add_le_add le_rfl (hQl.trans ?_)
    gcongr
    exact_mod_cast Nat.le_add_left s' s

end LargeCharacteristic

namespace LargeCharacteristic

variable {σ : Type*} [Finite σ]

theorem lengthBounds_finite_lt (k : ℕ) : Finite {μ : σ →₀ ℕ // μ.degree < k} :=
  (Finsupp.finite_of_degree_lt k).to_subtype

attribute [local instance] lengthBounds_finite_lt

theorem lengthBounds_count_mono : Monotone (lengthBoundsCount σ) := by
  intro a b hab
  exact Nat.card_le_card_of_injective (fun μ => ⟨μ.1, lt_of_lt_of_le μ.2 hab⟩)
    (fun μ ν h => Subtype.ext (congrArg Subtype.val h :))

theorem lengthBounds_count_le_add (i0 : σ) (a b : ℕ) :
    lengthBoundsCount σ b ≤ lengthBoundsCount σ a + (b - a) * b ^ (Nat.card σ - 1) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hcard : Nat.card σ = Nat.card {i // i ≠ i0} + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe i0)).symm
  let φ : {μ : σ →₀ ℕ // μ.degree < b} →
      {μ : σ →₀ ℕ // μ.degree < a} ⊕ (Fin (b - a) × ({i // i ≠ i0} → Fin b)) := fun μ =>
    if h : μ.1.degree < a then Sum.inl ⟨μ.1, h⟩ else
      Sum.inr (⟨μ.1.degree - a, by have := μ.2; omega⟩,
        fun i => ⟨μ.1 i.1, lt_of_le_of_lt (Finsupp.le_degree i.1 μ.1) μ.2⟩)
  have hsum : ∀ μ : σ →₀ ℕ, μ.degree = μ i0 + ∑ i ∈ Finset.univ.erase i0, μ i := by
    intro μ
    rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hinj : Function.Injective φ := by
    intro μ ν h
    by_cases h1 : μ.1.degree < a
    · by_cases h2 : ν.1.degree < a
      · simp only [φ, dif_pos h1, dif_pos h2] at h
        exact Subtype.ext (congrArg Subtype.val (Sum.inl_injective h) :)
      · simp only [φ, dif_pos h1, dif_neg h2, reduceCtorEq] at h
    · by_cases h2 : ν.1.degree < a
      · simp only [φ, dif_neg h1, dif_pos h2, reduceCtorEq] at h
      simp only [φ, dif_neg h1, dif_neg h2] at h
      have h' := Sum.inr_injective h
      have hdeg : μ.1.degree = ν.1.degree := by
        have := congrArg (fun x => (x.1 : ℕ)) h'
        simp only at this
        omega
      have hoff : ∀ i, i ≠ i0 → μ.1 i = ν.1 i := by
        intro i hi
        have := congrFun (congrArg Prod.snd h') ⟨i, hi⟩
        exact congrArg Fin.val this
      have h0 : μ.1 i0 = ν.1 i0 := by
        have e1 := hsum μ.1
        have e2 := hsum ν.1
        have : ∑ i ∈ Finset.univ.erase i0, μ.1 i = ∑ i ∈ Finset.univ.erase i0, ν.1 i :=
          Finset.sum_congr rfl fun i hi => hoff i (Finset.ne_of_mem_erase hi)
        omega
      apply Subtype.ext
      ext i
      by_cases hi : i = i0
      · subst hi; exact h0
      · exact hoff i hi
  have := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (b - a)),
    Fintype.card_fin, Nat.card_eq_fintype_card (α := Fin b), Fintype.card_fin] at this
  rw [hcard, Nat.add_sub_cancel]
  exact this

theorem lengthBounds_pow_le_count (t : ℕ) :
    t ^ Nat.card σ ≤ lengthBoundsCount σ (Nat.card σ * t + 1) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let φ : (σ → Fin t) → {μ : σ →₀ ℕ // μ.degree < Nat.card σ * t + 1} := fun f =>
    ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), by
      rw [Finsupp.degree_eq_sum]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      have : ∑ i, ((f i : ℕ)) ≤ ∑ _i : σ, t := Finset.sum_le_sum fun i _ => (f i).2.le
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at this
      omega⟩
  have hinj : Function.Injective φ := by
    intro f g h
    funext i
    have := congrArg (fun μ : {μ : σ →₀ ℕ // μ.degree < Nat.card σ * t + 1} => μ.1 i) h
    simp only [φ, Finsupp.coe_equivFunOnFinite_symm] at this
    exact Fin.ext this
  have := Nat.card_le_card_of_injective φ hinj
  rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin] at this

theorem lengthBounds_not_count_le (A C : ℕ) :
    ¬ ∀ k, lengthBoundsCount σ k ≤ A * (lengthBoundsCount σ (k + C) - lengthBoundsCount σ (k - C)) := by
  intro h
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i0⟩⟩
  · have hone : ∀ k, 1 ≤ k → lengthBoundsCount σ k = 1 := by
      intro k hk
      rw [lengthBoundsCount, Nat.card_eq_one_iff_exists]
      refine ⟨⟨0, by simp; omega⟩, fun μ => Subtype.ext (Subsingleton.elim _ _)⟩
    have := h (C + 1)
    rw [hone (C + 1) (by omega), hone (C + 1 + C) (by omega), hone (C + 1 - C) (by omega)] at this
    simp at this
  · have : Nonempty σ := ⟨i0⟩
    set n := Nat.card σ with hn
    have hn1 : 1 ≤ n := Nat.card_pos (α := σ)
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set B := A * (2 * C * (n + 1 + C) ^ m) with hB
    set t := B + 1 with ht
    have h1 := lengthBounds_pow_le_count (σ := σ) t
    have h2 := h (n * t + 1)
    have h3 := lengthBounds_count_le_add i0 (n * t + 1 - C) (n * t + 1 + C)
    have hmono := lengthBounds_count_mono (σ := σ) (show n * t + 1 - C ≤ n * t + 1 + C by omega)
    have hexp : Nat.card σ - 1 = m := by omega
    rw [hexp] at h3
    have hw : n * t + 1 + C - (n * t + 1 - C) ≤ 2 * C := by omega
    have hp : (n * t + 1 + C) ^ m ≤ (n + 1 + C) ^ m * t ^ m := by
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      have : 1 ≤ t := by omega
      nlinarith
    have hd : lengthBoundsCount σ (n * t + 1 + C) - lengthBoundsCount σ (n * t + 1 - C) ≤
        2 * C * ((n + 1 + C) ^ m * t ^ m) := by
      have := Nat.mul_le_mul hw hp
      have h4 : (n * t + 1 + C - (n * t + 1 - C)) * (n * t + 1 + C) ^ m ≤
          2 * C * ((n + 1 + C) ^ m * t ^ m) := this
      omega
    have h1' : t ^ (m + 1) ≤ lengthBoundsCount σ (n * t + 1) := by rw [← hm, hn]; exact h1
    have key : t ^ (m + 1) ≤ B * t ^ m := by
      calc t ^ (m + 1) ≤ _ := h1'
        _ ≤ A * (lengthBoundsCount σ (n * t + 1 + C) - lengthBoundsCount σ (n * t + 1 - C)) := h2
        _ ≤ A * (2 * C * ((n + 1 + C) ^ m * t ^ m)) := Nat.mul_le_mul_left A hd
        _ = B * t ^ m := by rw [hB]; ring
    have hpos : 0 < t ^ m := pow_pos (by omega) m
    rw [pow_succ] at key
    have hexp2 : t ^ m * t = B * t ^ m + t ^ m := by rw [ht]; ring
    omega

theorem lengthBounds_le_of_count (r r' c c' N e e' : ℕ)
    (h : ∀ k, r * lengthBoundsCount σ k ≤ r' * lengthBoundsCount σ (k + N) +
      c' * (lengthBoundsCount σ (k + N) - lengthBoundsCount σ (k + N - e')) +
      c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e))) :
    r ≤ r' := by
  by_contra hlt0
  have hlt : r' < r := Nat.lt_of_not_le hlt0
  set C := N + e + e'
  apply lengthBounds_not_count_le (σ := σ) (r' + c + c') C
  intro k
  have hk := h k
  have m1 := lengthBounds_count_mono (σ := σ) (show k + N ≤ k + C by omega)
  have m2 := lengthBounds_count_mono (σ := σ) (show k - C ≤ k + N - e' by omega)
  have m3 := lengthBounds_count_mono (σ := σ) (show k ≤ k + N by omega)
  have m4 := lengthBounds_count_mono (σ := σ) (show k - C ≤ k - e by omega)
  have m5 := lengthBounds_count_mono (σ := σ) (show k - e ≤ k by omega)
  have m6 := lengthBounds_count_mono (σ := σ) (show k + N - e' ≤ k + N by omega)
  set D := lengthBoundsCount σ (k + C) - lengthBoundsCount σ (k - C) with hD
  have d1 : lengthBoundsCount σ (k + N) ≤ lengthBoundsCount σ k + D := by omega
  have d2 : lengthBoundsCount σ (k + N) - lengthBoundsCount σ (k + N - e') ≤ D := by omega
  have d3 : lengthBoundsCount σ k - lengthBoundsCount σ (k - e) ≤ D := by omega
  have e1 := Nat.mul_le_mul_left r' d1
  have e2 := Nat.mul_le_mul_left c' d2
  have e3 := Nat.mul_le_mul_left c d3
  have e4 : (r' + 1) * lengthBoundsCount σ k ≤ r * lengthBoundsCount σ k :=
    Nat.mul_le_mul_right _ hlt
  nlinarith

end LargeCharacteristic

namespace LargeCharacteristic

open Filter Topology Polynomial

section Asymptotics

variable {σ : Type*} [Fintype σ]

def lengthBoundsSlackEquiv (σ : Type*) [Fintype σ] (j : ℕ) :
    {P : Option σ → ℕ // ∑ i, P i = j} ≃ {f : σ → ℕ // ∑ i, f i ≤ j} where
  toFun P := ⟨fun i => P.1 (some i), by
    have := P.2
    rw [Fintype.sum_option] at this
    show ∑ i, P.1 (some i) ≤ j
    omega⟩
  invFun f := ⟨fun o => Option.elim o (j - ∑ i, f.1 i) f.1, by
    rw [Fintype.sum_option]
    have := f.2
    simp only [Option.elim]
    omega⟩
  left_inv P := by
    apply Subtype.ext
    funext o
    cases o with
    | none =>
      have := P.2
      rw [Fintype.sum_option] at this
      simp only [Option.elim]
      omega
    | some i => rfl
  right_inv f := rfl

theorem lengthBounds_count_succ (j : ℕ) :
    lengthBoundsCount σ (j + 1) = (Fintype.card σ + j).choose j := by
  classical
  have e1 : {μ : σ →₀ ℕ // μ.degree < j + 1} ≃ {f : σ → ℕ // ∑ i, f i ≤ j} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (fun μ => by
      rw [Finsupp.degree_eq_sum]
      simp only [Finsupp.equivFunOnFinite_apply]
      omega)
  rw [lengthBoundsCount, Nat.card_congr ((e1.trans (lengthBoundsSlackEquiv σ j).symm).trans
    (Sym.equivNatSumOfFintype (Option σ) j).symm), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1
  omega

theorem lengthBounds_count_eq_eval {j : ℕ} (hj : 1 ≤ j) :
    (lengthBoundsCount σ j : ℝ) =
      (ascPochhammer ℝ (Fintype.card σ)).eval (j : ℝ) / (Fintype.card σ).factorial := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [lengthBounds_count_succ, ← Nat.choose_symm_add, Nat.cast_choose_eq_ascPochhammer_div]
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
  · simp [h, ascPochhammer_zero]
  · congr 3
    omega

theorem lengthBounds_count_tendsto :
    Tendsto (fun j : ℕ => (lengthBoundsCount σ j : ℝ) / (j : ℝ) ^ Fintype.card σ) atTop
      (𝓝 (1 / (Fintype.card σ).factorial)) := by
  set n := Fintype.card σ
  have hdeg : (ascPochhammer ℝ n).degree = ((X : ℝ[X]) ^ n).degree := by
    rw [degree_X_pow, Polynomial.degree_eq_natDegree (monic_ascPochhammer ℝ n).ne_zero,
      ascPochhammer_natDegree]
  have h1 := (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg).comp
    tendsto_natCast_atTop_atTop
  rw [(monic_ascPochhammer ℝ n).leadingCoeff, leadingCoeff_X_pow, div_one] at h1
  have h2 := h1.div_const (n.factorial : ℝ)
  refine (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with j hj
  simp only [Function.comp_apply, eval_pow, eval_X]
  rw [lengthBounds_count_eq_eval hj]
  ring

theorem lengthBounds_count_sub_tendsto (e : ℕ) :
    Tendsto (fun j : ℕ => ((lengthBoundsCount σ j - lengthBoundsCount σ (j - e) : ℕ) : ℝ) /
      (j : ℝ) ^ Fintype.card σ) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i0⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (e + 1)] with j hj
    have hone : ∀ i, 1 ≤ i → lengthBoundsCount σ i = 1 := by
      intro i hi
      obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      rw [lengthBounds_count_succ, Fintype.card_eq_zero, zero_add, Nat.choose_self]
    rw [hone j (by omega), hone (j - e) (by omega)]
    simp
  · have : Nonempty σ := ⟨i0⟩
    have hn : Fintype.card σ = (Fintype.card σ - 1) + 1 := by
      have := Fintype.card_pos (α := σ)
      omega
    have hb : ∀ j : ℕ, 1 ≤ j → ((lengthBoundsCount σ j - lengthBoundsCount σ (j - e) : ℕ) : ℝ) /
        (j : ℝ) ^ Fintype.card σ ≤ (e : ℝ) / j := by
      intro j hj
      have h := lengthBounds_count_le_add i0 (j - e) j
      rw [← Nat.card_eq_fintype_card] at hn
      have hw : j - (j - e) ≤ e := by omega
      have h' : lengthBoundsCount σ j - lengthBoundsCount σ (j - e) ≤ e * j ^ (Nat.card σ - 1) := by
        have := Nat.mul_le_mul_right (j ^ (Nat.card σ - 1)) hw
        omega
      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
      rw [div_le_div_iff₀ (pow_pos hjpos _) hjpos]
      rw [Nat.card_eq_fintype_card] at h' hn
      calc ((lengthBoundsCount σ j - lengthBoundsCount σ (j - e) : ℕ) : ℝ) * j
          ≤ ((e * j ^ (Fintype.card σ - 1) : ℕ) : ℝ) * j := by gcongr
        _ = e * (j : ℝ) ^ Fintype.card σ := by
          rw [hn]
          push_cast
          ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)) ?_ ?_
    · exact Eventually.of_forall fun j => by positivity
    · filter_upwards [eventually_ge_atTop 1] with j hj
      exact hb j hj

end Asymptotics

end LargeCharacteristic

namespace LargeCharacteristic

open Filter Topology MvPowerSeries

section Growth

variable {σ κ : Type*} [Fintype σ] [Field κ]

attribute [local instance] lengthBounds_isDomain

theorem lengthBounds_maximalIdeal_eq_span :
    IsLocalRing.maximalIdeal (MvPowerSeries σ κ) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) := by
  rw [← pow_one (Ideal.span (Set.range (X : σ → MvPowerSeries σ κ))),
    lengthBounds_pow_span_X_eq_orderIdeal]
  ext f
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not, lengthBounds_mem_orderIdeal_iff]
  constructor
  · intro h μ hμ
    have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
    subst this
    rwa [coeff_zero_eq_constantCoeff_apply]
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)

theorem lengthBounds_tendsto (M : Type*) [AddCommGroup M] [Module (MvPowerSeries σ κ) M]
    [Module κ M] [IsScalarTower κ (MvPowerSeries σ κ) M] [Module.Finite (MvPowerSeries σ κ) M] :
    Tendsto (fun j : ℕ => ((Module.length κ (M ⧸ (lengthBoundsOrderIdeal σ κ j • ⊤ :
        Submodule (MvPowerSeries σ κ) M))).toNat : ℝ) / (j : ℝ) ^ Fintype.card σ) atTop
      (𝓝 ((genericRank (MvPowerSeries σ κ) M : ℝ) / (Fintype.card σ).factorial)) := by
  obtain ⟨c, e, h⟩ := lengthBounds_length_estimate (σ := σ) (κ := κ) M
  have hu := lengthBounds_count_tendsto (σ := σ)
  have hw := lengthBounds_count_sub_tendsto (σ := σ) e
  have hup := (hu.const_mul (genericRank (MvPowerSeries σ κ) M : ℝ)).add (hw.const_mul (c : ℝ))
  have hlo := (hu.const_mul (genericRank (MvPowerSeries σ κ) M : ℝ)).sub (hw.const_mul (c : ℝ))
  rw [mul_zero, add_zero, mul_one_div] at hup
  rw [mul_zero, sub_zero, mul_one_div] at hlo
  have hnat : ∀ j : ℕ, ∃ L : ℕ,
      (Module.length κ (M ⧸ (lengthBoundsOrderIdeal σ κ j • ⊤ :
        Submodule (MvPowerSeries σ κ) M))) = L ∧
      L ≤ genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ j +
        c * (lengthBoundsCount σ j - lengthBoundsCount σ (j - e)) ∧
      genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ j ≤
        L + c * (lengthBoundsCount σ j - lengthBoundsCount σ (j - e)) := by
    intro j
    obtain ⟨h1, h2⟩ := h j
    have hne : Module.length κ (M ⧸ (lengthBoundsOrderIdeal σ κ j • ⊤ :
        Submodule (MvPowerSeries σ κ) M)) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
    obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hL] at h1 h2
    refine ⟨L, hL.symm, by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun j => ?_) (fun j => ?_)
  · obtain ⟨L, hL, -, h2⟩ := hnat j
    simp only [hL, ENat.toNat_natCast]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : ((genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ j : ℕ) : ℝ) ≤
        ((L + c * (lengthBoundsCount σ j - lengthBoundsCount σ (j - e)) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at this
    linarith
  · obtain ⟨L, hL, h1, -⟩ := hnat j
    simp only [hL, ENat.toNat_natCast]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (L : ℝ) ≤ ((genericRank (MvPowerSeries σ κ) M * lengthBoundsCount σ j +
        c * (lengthBoundsCount σ j - lengthBoundsCount σ (j - e)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this
    linarith

end Growth

end LargeCharacteristic
