import LargeCharacteristic.TaylorExistence

namespace LargeCharacteristic

variable {p : ℕ} {R : Type*} [CommRing R] {ι : Type*}

private theorem sub_mem_pow_of_isPGenerating [Fact p.Prime] {T : Type*} [CommRing T]
    (hT : ∀ x y : T, (x - y) ^ p = x ^ p - y ^ p)
    {b : ι → R} (hb : IsPGenerating p b) (J : Ideal T) (α β : R →+* T)
    (h1 : ∀ x, α x - β x ∈ J) (hbi : ∀ i, α (b i) = β (b i)) :
    ∀ (m : ℕ) (x : R), α x - β x ∈ J ^ m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h1 x
    · obtain ⟨a, -, rfl⟩ := hb x
      have e : α (PBasis.combination p b a) - β (PBasis.combination p b a) =
          a.sum fun μ c => (α c - β c) ^ p * α (PBasis.monomial b μ) := by
        unfold PBasis.combination
        simp only [Finsupp.sum, map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have : β (PBasis.monomial b μ) = α (PBasis.monomial b μ) := by
          simp only [PBasis.monomial, Finsupp.prod, map_prod, map_pow, hbi]
        rw [this, hT, sub_mul]
      rw [e]
      refine Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_right _ _ ?_
      have h := Ideal.pow_mem_pow (ih (a μ)) p
      rw [← pow_mul] at h
      exact Ideal.pow_le_pow_right (by nlinarith) h

private noncomputable def relIdeal (p : ℕ) (b : ι → R) : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i))

private theorem exists_restricted_sub_mem [Fact p.Prime] (b : ι → R) (f : MvPolynomial ι R) :
    ∃ g : MvPolynomial ι R, (∀ μ ∈ g.support, PBasis.IsRestricted p μ) ∧
      f - g ∈ relIdeal p b := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine MvPolynomial.induction_on' f (fun u c => ?_) (fun f g hf hg => ?_)
  · let κ : ι →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) u
    let ρ : ι →₀ ℕ := Finsupp.mapRange (· % p) (Nat.zero_mod p) u
    have hu : u = p • κ + ρ := by
      ext i
      simp [κ, ρ, Nat.div_add_mod]
    refine ⟨MvPolynomial.monomial ρ (PBasis.monomial b κ * c), fun μ hμ => ?_, ?_⟩
    · have := MvPolynomial.support_monomial_subset hμ
      rw [Finset.mem_singleton] at this
      subst this
      intro i
      simp [ρ, Nat.mod_lt _ hp]
    · rw [← Ideal.Quotient.eq]
      have hX : ∀ i, Ideal.Quotient.mk (relIdeal p b) (MvPolynomial.X i) ^ p =
          Ideal.Quotient.mk (relIdeal p b) (MvPolynomial.C (b i)) := by
        intro i
        rw [← map_pow, Ideal.Quotient.eq]
        exact Ideal.subset_span ⟨i, rfl⟩
      have key : Ideal.Quotient.mk (relIdeal p b) (MvPolynomial.monomial κ (1 : R)) ^ p =
          Ideal.Quotient.mk (relIdeal p b) (MvPolynomial.C (PBasis.monomial b κ)) := by
        simp only [MvPolynomial.monomial_eq, map_one, one_mul, PBasis.monomial, Finsupp.prod,
          map_prod, map_pow, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm (κ i) p, pow_mul, hX]
      have e1 : MvPolynomial.monomial u c =
          MvPolynomial.monomial κ (1 : R) ^ p * MvPolynomial.monomial ρ c := by
        rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, one_mul, ← hu]
      rw [e1, map_mul, map_pow, key, ← map_mul, MvPolynomial.C_mul_monomial]
  · obtain ⟨f', hf', hff⟩ := hf
    obtain ⟨g', hg', hgg⟩ := hg
    refine ⟨f' + g', fun μ hμ => ?_, ?_⟩
    · rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with h | h
      exacts [hf' μ h, hg' μ h]
    · have : f + g - (f' + g') = (f - f') + (g - g') := by ring
      rw [this]
      exact Ideal.add_mem _ hff hgg

private noncomputable def presentation (p : ℕ) [Fact p.Prime] [CharP R p] (b : ι → R) :
    MvPolynomial ι R →+* R :=
  MvPolynomial.eval₂Hom (frobenius R p) b

private theorem presentation_apply [Fact p.Prime] [CharP R p] (b : ι → R)
    (g : MvPolynomial ι R) :
    presentation p b g = PBasis.combination p b (AddMonoidAlgebra.coeff g) := by
  rfl

private theorem relIdeal_le_ker [Fact p.Prime] [CharP R p] (b : ι → R) :
    relIdeal p b ≤ RingHom.ker (presentation p b) := by
  rw [relIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp [presentation, frobenius_def]

private theorem ker_presentation_le [Fact p.Prime] [CharP R p] {b : ι → R}
    (hb : IsPIndependent p b) : RingHom.ker (presentation p b) ≤ relIdeal p b := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := exists_restricted_sub_mem (p := p) b f
  have h1 : presentation p b (f - g) = 0 := relIdeal_le_ker b hfg
  rw [map_sub, RingHom.mem_ker.1 hf, zero_sub, neg_eq_zero, presentation_apply] at h1
  have h2 : AddMonoidAlgebra.coeff g = 0 := hb _ (fun μ hμ => hg μ hμ) h1
  have : g = 0 := by
    rw [← AddMonoidAlgebra.ofCoeff_coeff g, h2, AddMonoidAlgebra.ofCoeff_zero]
  rw [this, sub_zero] at hfg
  exact hfg

private theorem exists_lift_step [Fact p.Prime] [CharP R p] {S : Type*} [CommRing S] [CharP S p]
    {b : ι → R} (hb : IsPBasis p b) (s : ι → S) {J J' : Ideal S} (h1 : J' ≤ J)
    (h2 : ∀ x ∈ J, x ^ p ∈ J') (ψ : R →+* S ⧸ J)
    (hψ : ∀ i, ψ (b i) = Ideal.Quotient.mk J (s i)) :
    ∃ ψ' : R →+* S ⧸ J', (Ideal.Quotient.factor h1).comp ψ' = ψ ∧
      ∀ i, ψ' (b i) = Ideal.Quotient.mk J' (s i) := by
  let Fr : S ⧸ J →+* S ⧸ J' := Ideal.Quotient.lift J ((Ideal.Quotient.mk J').comp (frobenius S p))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [frobenius_def] using h2 x hx))
  have hFr : ∀ x, Fr (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J' (x ^ p) := fun x => by
    simp [Fr, frobenius_def]
  let Ψ : MvPolynomial ι R →+* S ⧸ J' :=
    MvPolynomial.eval₂Hom (Fr.comp ψ) fun i => Ideal.Quotient.mk J' (s i)
  have hker : RingHom.ker (presentation p b) ≤ RingHom.ker Ψ := by
    refine le_trans (ker_presentation_le hb.isPIndependent) ?_
    rw [relIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, Ψ, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hψ, hFr, sub_self]
  have hsurj : Function.Surjective (presentation p b) := fun x => by
    obtain ⟨a, -, rfl⟩ := hb.isPGenerating x
    exact ⟨AddMonoidAlgebra.ofCoeff a, presentation_apply b _⟩
  let ψ' := (presentation p b).liftOfSurjective hsurj ⟨Ψ, hker⟩
  have hψ' : ∀ f, ψ' (presentation p b f) = Ψ f := fun f =>
    (presentation p b).liftOfSurjective_comp_apply hsurj ⟨Ψ, hker⟩ f
  have hcomp : (Ideal.Quotient.factor h1).comp Ψ = ψ.comp (presentation p b) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ψ c)
      have e : presentation p b (MvPolynomial.C c) = c ^ p := by
        simp [presentation, frobenius_def]
      rw [RingHom.comp_apply, RingHom.comp_apply, e, map_pow, ← hy]
      simp only [Ψ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← hy, hFr,
        Ideal.Quotient.factor_mk, map_pow]
    · simp [Ψ, presentation, hψ]
  refine ⟨ψ', RingHom.ext fun x => ?_, fun i => ?_⟩
  · obtain ⟨f, rfl⟩ := hsurj x
    rw [RingHom.comp_apply, hψ', ← RingHom.comp_apply, hcomp, RingHom.comp_apply]
  · have : b i = presentation p b (MvPolynomial.X i) := by simp [presentation]
    rw [this, hψ']
    simp [Ψ]

private theorem eq_of_forall_sub_mem_pow {S : Type*} [CommRing S] (I : Ideal S) [IsHausdorff I S]
    {x y : S} (h : ∀ n, x - y ∈ I ^ n) : x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact h n

theorem IsPBasis.existsUnique_lift [Fact p.Prime] [CharP R p] {S : Type*} [CommRing S]
    [CharP S p] {b : ι → R} (hb : IsPBasis p b) (I : Ideal S) [IsAdicComplete I S]
    (φ₀ : R →+* S ⧸ I) (s : ι → S) (hs : ∀ i, Ideal.Quotient.mk I (s i) = φ₀ (b i)) :
    ∃! φ : R →+* S, (Ideal.Quotient.mk I).comp φ = φ₀ ∧ ∀ i, φ (b i) = s i := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : ∀ n, I ^ (n + 1 + 1) ≤ I ^ (n + 1) := fun n => Ideal.pow_le_pow_right (by omega)
  have hstep : ∀ n, ∀ x ∈ I ^ (n + 1), x ^ p ∈ I ^ (n + 1 + 1) := by
    intro n x hx
    have h := Ideal.pow_mem_pow hx p
    rw [← pow_mul] at h
    exact Ideal.pow_le_pow_right (by nlinarith) h
  have h0 : I ^ (0 + 1) ≤ I := by rw [zero_add, pow_one]
  let P : ℕ → Type _ := fun n =>
    {ψ : R →+* S ⧸ I ^ (n + 1) // ∀ i, ψ (b i) = Ideal.Quotient.mk _ (s i)}
  let e0 : S ⧸ I ≃+* S ⧸ I ^ (0 + 1) := Ideal.quotEquivOfEq (by rw [zero_add, pow_one])
  let base : P 0 := ⟨(e0 : S ⧸ I →+* S ⧸ I ^ (0 + 1)).comp φ₀, fun i => by
    simp [e0, ← hs i]⟩
  have hbase : (Ideal.Quotient.factor h0).comp base.1 = φ₀ := by
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ₀ x)
    simp [base, e0, ← hy]
  let step : ∀ n, P n → P (n + 1) := fun n ψ =>
    ⟨(exists_lift_step hb s (hle n) (hstep n) ψ.1 ψ.2).choose,
      (exists_lift_step hb s (hle n) (hstep n) ψ.1 ψ.2).choose_spec.2⟩
  let seq : ∀ n, P n := fun n => Nat.rec (motive := P) base step n
  have hseq : ∀ n, (Ideal.Quotient.factor (hle n)).comp (seq (n + 1)).1 = (seq n).1 := fun n =>
    (exists_lift_step hb s (hle n) (hstep n) (seq n).1 (seq n).2).choose_spec.1
  have ha : StrictMono fun n : ℕ => n + 1 := fun m n h => Nat.add_lt_add_right h 1
  let φ : R →+* S := IsAdicComplete.StrictMono.liftRingHom I (a := fun n => n + 1) ha
    (fun n => (seq n).1) (fun {m} => hseq m)
  have hφ : ∀ n x, Ideal.Quotient.mk (I ^ (n + 1)) (φ x) = (seq n).1 x := fun n x =>
    IsAdicComplete.StrictMono.mk_liftRingHom I ha (fun n => (seq n).1) (fun {m} => hseq m) x
  have hφ1 : (Ideal.Quotient.mk I).comp φ = φ₀ := by
    ext x
    rw [RingHom.comp_apply, ← Ideal.Quotient.factor_mk h0, hφ 0 x]
    exact RingHom.congr_fun hbase x
  have hφ2 : ∀ i, φ (b i) = s i := by
    intro i
    refine eq_of_forall_sub_mem_pow I fun n => Ideal.pow_le_pow_right (Nat.le_succ n) ?_
    rw [← Ideal.Quotient.eq, hφ n, (seq n).2 i]
  refine ⟨φ, ⟨hφ1, hφ2⟩, fun φ' ⟨h1', h2'⟩ => ?_⟩
  have hT : ∀ x y : S, (x - y) ^ p = x ^ p - y ^ p := fun x y => by rw [sub_pow_char]
  ext x
  refine eq_of_forall_sub_mem_pow I fun n => ?_
  refine sub_mem_pow_of_isPGenerating hT hb.isPGenerating I φ' φ (fun x => ?_)
    (fun i => by rw [h2', hφ2]) n x
  rw [← Ideal.Quotient.eq, ← RingHom.comp_apply, h1', ← RingHom.comp_apply, hφ1]

private theorem le_order_of_mem_pow_ker {τ A : Type*} [CommRing A] :
    ∀ (m : ℕ) {f : MvPowerSeries τ A},
      f ∈ (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries τ A →+* A)) ^ m →
        (m : ℕ∞) ≤ f.order := by
  intro m
  induction m with
  | zero => intro f _; simp
  | succ m ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have h1 := ih hx
      have h2 : (1 : ℕ∞) ≤ y.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (RingHom.mem_ker.1 hy)
      push_cast
      exact (add_le_add h1 h2).trans MvPowerSeries.le_order_mul
    · exact (le_min hx hy).trans MvPowerSeries.min_order_le_add

theorem IsTaylorMap.map_comp_eq [Fact p.Prime] [CharP R p] {R' : Type*} [CommRing R']
    [CharP R' p] {ι' τ : Type*} {b : ι → R} (hb : IsPGenerating p b) {b' : ι' → R'}
    {ψ : R →+* R'} {e : ι → ι'} (he : Function.Injective e) (hψ : ∀ i, ψ (b i) = b' (e i))
    {s : Set ι} {u : s → τ} {T : R →+* MvPowerSeries τ R} (hT : IsTaylorMap b s u T)
    {u' : (e '' s : Set ι') → τ} (hu' : ∀ i (hi : i ∈ s), u' ⟨e i, i, hi, rfl⟩ = u ⟨i, hi⟩)
    {T' : R' →+* MvPowerSeries τ R'} (hT' : IsTaylorMap b' (e '' s) u' T') :
    (MvPowerSeries.map ψ).comp T = T'.comp ψ := by
  have hC : Function.Injective (MvPowerSeries.C : R' →+* MvPowerSeries τ R') := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP (MvPowerSeries τ R') p := charP_of_injective_ringHom hC p
  have hTp : ∀ x y : MvPowerSeries τ R', (x - y) ^ p = x ^ p - y ^ p := fun x y => by
    rw [sub_pow_char]
  have h1 : ∀ x, (MvPowerSeries.map ψ).comp T x - T'.comp ψ x ∈
      RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries τ R' →+* R') := by
    intro x
    rw [RingHom.mem_ker, map_sub, RingHom.comp_apply, RingHom.comp_apply,
      MvPowerSeries.constantCoeff_map, hT.constantCoeff_apply, hT'.constantCoeff_apply, sub_self]
  have hbi : ∀ i, (MvPowerSeries.map ψ).comp T (b i) = T'.comp ψ (b i) := by
    intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, hψ]
    by_cases hi : i ∈ s
    · rw [hT.apply_of_mem i hi, hT'.apply_of_mem (e i) ⟨i, hi, rfl⟩, map_add,
        MvPowerSeries.map_C, MvPowerSeries.map_X, hψ, hu' i hi]
    · have hei : e i ∉ e '' s := fun ⟨j, hj, hji⟩ => hi (he hji ▸ hj)
      rw [hT.apply_of_not_mem i hi, hT'.apply_of_not_mem (e i) hei, MvPowerSeries.map_C, hψ]
  ext1 x
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  intro m
  exact le_order_of_mem_pow_ker m
    (sub_mem_pow_of_isPGenerating hTp hb _ _ _ h1 hbi m x)

theorem IsTaylorMap.exists_derivation [Fact p.Prime] [CharP R p] [DecidableEq ι] {τ : Type*}
    {b : ι → R} {s : Set ι} {u : s → τ} {T : R →+* MvPowerSeries τ R} (hT : IsTaylorMap b s u T)
    (hu : Function.Injective u) (i : ι) (hi : i ∈ s) :
    ∃ D : Derivation ℤ R R,
      (∀ x, D x = MvPowerSeries.coeff (Finsupp.single (u ⟨i, hi⟩) 1) (T x)) ∧
      (∀ j, D (b j) = if j = i then 1 else 0) ∧ ∀ x, D (x ^ p) = 0 := by
  classical
  set e : τ →₀ ℕ := Finsupp.single (u ⟨i, hi⟩) 1 with he_def
  have he0 : e ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hcoeffC : ∀ c : R, MvPowerSeries.coeff e (MvPowerSeries.C c : MvPowerSeries τ R) = 0 :=
    fun c => by rw [MvPowerSeries.coeff_C, if_neg he0]
  have h0 : ∀ z, MvPowerSeries.constantCoeff (T z - MvPowerSeries.C z) = 0 := fun z => by
    rw [map_sub, hT.constantCoeff_apply, MvPowerSeries.constantCoeff_C, sub_self]
  have hmul : ∀ x y, MvPowerSeries.coeff e (T (x * y)) =
      x * MvPowerSeries.coeff e (T y) + y * MvPowerSeries.coeff e (T x) := by
    intro x y
    obtain ⟨A, hA0, hA⟩ : ∃ A, MvPowerSeries.constantCoeff A = 0 ∧ T x = MvPowerSeries.C x + A :=
      ⟨_, h0 x, by ring⟩
    obtain ⟨B, hB0, hB⟩ : ∃ B, MvPowerSeries.constantCoeff B = 0 ∧ T y = MvPowerSeries.C y + B :=
      ⟨_, h0 y, by ring⟩
    have h2 : MvPowerSeries.coeff e (A * B) = 0 := by
      apply MvPowerSeries.coeff_of_lt_order
      refine lt_of_lt_of_le ?_ MvPowerSeries.le_order_mul
      have hA1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hA0
      have hB1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hB0
      have hd : ((Finsupp.degree e : ℕ) : ℕ∞) = 1 := by simp [e]
      rw [hd]
      calc (1 : ℕ∞) < 1 + 1 := by norm_num
        _ ≤ A.order + B.order := add_le_add hA1 hB1
    rw [map_mul, hA, hB]
    simp only [add_mul, mul_add, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul_C,
      hcoeffC, h2, zero_add, add_zero]
    ring
  let Dl : R →ₗ[ℤ] R :=
    ((MvPowerSeries.coeff e).toAddMonoidHom.comp T.toAddMonoidHom).toIntLinearMap
  let D : Derivation ℤ R R := Derivation.mk' Dl (fun x y => by
    show MvPowerSeries.coeff e (T (x * y)) =
      x • MvPowerSeries.coeff e (T y) + y • MvPowerSeries.coeff e (T x)
    rw [hmul, smul_eq_mul, smul_eq_mul])
  have hD : ∀ x, D x = MvPowerSeries.coeff e (T x) := fun x => rfl
  refine ⟨D, hD, fun j => ?_, fun x => ?_⟩
  · rw [hD]
    by_cases hj : j ∈ s
    · rw [hT.apply_of_mem j hj, map_add, hcoeffC, zero_add, MvPowerSeries.coeff_X]
      by_cases hji : j = i
      · subst hji
        simp [e]
      · rw [if_neg hji, if_neg]
        intro h
        apply hji
        have h' := Finsupp.single_left_injective (one_ne_zero (α := ℕ)) h
        exact (congrArg Subtype.val (hu h')).symm
    · rw [hT.apply_of_not_mem j hj, hcoeffC, if_neg]
      rintro rfl
      exact hj hi
  · rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private noncomputable def diagSumFun {σ A : Type*} [CommRing A] [DecidableEq σ]
    (F : MvPowerSeries σ (MvPowerSeries σ A)) : MvPowerSeries σ A :=
  fun α => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff x.1 (MvPowerSeries.coeff x.2 F)

private theorem coeff_diagSumFun {σ A : Type*} [CommRing A] [DecidableEq σ]
    (F : MvPowerSeries σ (MvPowerSeries σ A)) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (diagSumFun F) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff x.1 (MvPowerSeries.coeff x.2 F) :=
  rfl

private noncomputable def diagSum (σ A : Type*) [CommRing A] [DecidableEq σ] :
    MvPowerSeries σ (MvPowerSeries σ A) →+* MvPowerSeries σ A where
  toFun := diagSumFun
  map_one' := by
    ext α
    rw [coeff_diagSumFun, Finset.sum_eq_single (α, 0)]
    · simp
    · rintro ⟨a, c⟩ hx hne
      rw [MvPowerSeries.coeff_one]
      split_ifs with hc
      · subst hc
        simp only [Finset.HasAntidiagonal.mem_antidiagonal, add_zero] at hx
        subst hx
        exact absurd rfl hne
      · simp
    · intro h
      simp at h
  map_mul' F G := by
    ext α
    simp only [coeff_diagSumFun, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.2, x.2.1.2), (x.2.2.1, x.2.1.1)⟩)
      (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.2, x.2.1.2), (x.2.2.1, x.2.1.1)⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
    · rintro ⟨⟨a1, a2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      obtain ⟨h1, rfl, rfl⟩ := h
      subst h1
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
      try abel_nf
      try simp
  map_zero' := by
    ext α
    simp [coeff_diagSumFun]
  map_add' F G := by
    ext α
    simp [coeff_diagSumFun, Finset.sum_add_distrib]

private theorem sum_antidiagonal_split {σ : Type*} [DecidableEq σ] (T : R →+* MvPowerSeries σ R)
    (hT : ∀ c, MvPowerSeries.constantCoeff (T c) = c) (g : (σ →₀ ℕ) → R) (α : σ →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff x.1 (T (g x.2)) =
      g α + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
        if x.1 = 0 then 0 else MvPowerSeries.coeff x.1 (T (g x.2)) := by
  have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      (if x.1 = 0 then MvPowerSeries.coeff x.1 (T (g x.2)) else 0) = g α := by
    rw [Finset.sum_eq_single (0, α)]
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT]
    · rintro ⟨a, c⟩ hx hne
      rw [if_neg]
      intro ha
      simp only at ha
      subst ha
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, zero_add] at hx
      subst hx
      exact hne rfl
    · intro h
      exact absurd (by simp) h
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private theorem degree_lt_of_mem_antidiagonal {σ : Type*} [DecidableEq σ] {α : σ →₀ ℕ}
    {x : (σ →₀ ℕ) × (σ →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal α) (h0 : x.1 ≠ 0) :
    x.2.degree < α.degree := by
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have h1 : 0 < x.1.degree := Nat.pos_of_ne_zero fun h' => h0 ((Finsupp.degree_eq_zero_iff _).1 h')
  have h2 : x.1.degree + x.2.degree = α.degree := by rw [← map_add, hx']
  omega

private theorem eq_zero_of_sum_antidiagonal_eq_zero {σ : Type*} [DecidableEq σ]
    (T : R →+* MvPowerSeries σ R) (hT : ∀ c, MvPowerSeries.constantCoeff (T c) = c)
    (f : MvPowerSeries σ R)
    (h : ∀ α, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      MvPowerSeries.coeff x.1 (T (MvPowerSeries.coeff x.2 f)) = 0) : f = 0 := by
  have key : ∀ n, ∀ α : σ →₀ ℕ, α.degree < n → MvPowerSeries.coeff α f = 0 := by
    intro n
    induction n with
    | zero => intro α hα; exact absurd hα (Nat.not_lt_zero _)
    | succ n ih =>
      intro α hα
      have e := h α
      rw [sum_antidiagonal_split T hT (fun β => MvPowerSeries.coeff β f) α] at e
      have hrest : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
          (if x.1 = 0 then 0 else MvPowerSeries.coeff x.1 (T (MvPowerSeries.coeff x.2 f))) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        split_ifs with h0
        · rfl
        · have hdeg := degree_lt_of_mem_antidiagonal hx h0
          rw [ih x.2 (by omega), map_zero, map_zero]
      rwa [hrest, add_zero] at e
  ext α
  rw [map_zero]
  exact key _ α (Nat.lt_succ_self _)

private theorem exists_sum_antidiagonal_eq {σ : Type*} [DecidableEq σ]
    (T : R →+* MvPowerSeries σ R) (hT : ∀ c, MvPowerSeries.constantCoeff (T c) = c)
    (g : MvPowerSeries σ R) :
    ∃ f : MvPowerSeries σ R, ∀ α, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      MvPowerSeries.coeff x.1 (T (MvPowerSeries.coeff x.2 f)) = MvPowerSeries.coeff α g := by
  let F : (σ →₀ ℕ) → R := (measure fun β : σ →₀ ℕ => β.degree).wf.fix (C := fun _ => R)
    fun α rec => MvPowerSeries.coeff α g - ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal α).attach,
      if h : x.1.1 = 0 then 0
      else MvPowerSeries.coeff x.1.1 (T (rec x.1.2 (degree_lt_of_mem_antidiagonal x.2 h)))
  have hF : ∀ α, F α = MvPowerSeries.coeff α g - ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      if x.1 = 0 then 0 else MvPowerSeries.coeff x.1 (T (F x.2)) := by
    intro α
    rw [show F α = _ from (measure fun β : σ →₀ ℕ => β.degree).wf.fix_eq _ α]
    congr 1
    rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal α)]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  let F' : MvPowerSeries σ R := F
  refine ⟨F', fun α => ?_⟩
  show ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff x.1 (T (F x.2)) = _
  rw [sum_antidiagonal_split T hT F α, hF α, sub_add_cancel]

theorem IsPBasis.exists_taylorMap_extension [Fact p.Prime] [CharP R p] [DecidableEq ι] {b : ι → R}
    (hb : IsPBasis p b) (s : Set ι) :
    ∃ Φ : MvPowerSeries s R ≃+* MvPowerSeries s R, ∀ (f : MvPowerSeries s R) (α : s →₀ ℕ),
      MvPowerSeries.coeff α (Φ f) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
          MvPowerSeries.coeff x.1 (taylorMap b s (MvPowerSeries.coeff x.2 f)) := by
  have hTay := taylorMap_isTaylorMap (exists_isTaylorMap hb s id)
  have hT : ∀ c, MvPowerSeries.constantCoeff (taylorMap b s c) = c := hTay.constantCoeff_apply
  let Φ : MvPowerSeries s R →+* MvPowerSeries s R :=
    (diagSum s R).comp (MvPowerSeries.map (taylorMap b s))
  have hΦ : ∀ f α, MvPowerSeries.coeff α (Φ f) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      MvPowerSeries.coeff x.1 (taylorMap b s (MvPowerSeries.coeff x.2 f)) := fun f α => by
    show MvPowerSeries.coeff α (diagSumFun (MvPowerSeries.map (taylorMap b s) f)) = _
    rw [coeff_diagSumFun]
    simp only [MvPowerSeries.coeff_map]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    exact eq_zero_of_sum_antidiagonal_eq_zero _ hT f fun α => by rw [← hΦ, hf, map_zero]
  have hsurj : Function.Surjective Φ := by
    intro g
    obtain ⟨f, hf⟩ := exists_sum_antidiagonal_eq _ hT g
    exact ⟨f, MvPowerSeries.ext fun α => by rw [hΦ, hf]⟩
  exact ⟨RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun f α => hΦ f α⟩

end LargeCharacteristic
