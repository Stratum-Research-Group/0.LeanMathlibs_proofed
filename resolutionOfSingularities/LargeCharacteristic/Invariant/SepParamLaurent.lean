import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

variable {k : Type*} [Field k]

def sepCoeffField (p : ℕ) (B S : Set k) : Subfield k :=
  Subfield.closure (Set.range (fun x : k => x ^ p) ∪ (B \ S))

private def sepLaurent_mk {R : Type*} [Zero R] (f : ℤ → R) (N : ℤ) (hf : ∀ n, n < N → f n = 0) :
    LaurentSeries R where
  coeff := f
  isPWO_support' := by
    have hwf : Set.IsWF (Set.Ici N) := BddBelow.wellFoundedOn_lt ⟨N, fun _ h => h⟩
    refine (hwf.mono ?_).isPWO
    intro n hn
    rw [Set.mem_Ici]
    by_contra hlt
    exact (Function.mem_support.mp hn) (hf n (not_le.mp hlt))

private theorem sepLaurent_mk_coeff {R : Type*} [Zero R] (f : ℤ → R) (N : ℤ)
    (hf : ∀ n, n < N → f n = 0) (n : ℤ) : (sepLaurent_mk f N hf).coeff n = f n :=
  rfl

private theorem sepLaurent_inj (p : ℕ) [Fact p.Prime] :
    Function.Injective (AddMonoidHom.mulLeft (p : ℤ)) := by
  intro a b h
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h' : (p : ℤ) * a = p * b := h
  exact mul_left_cancel₀ hp h'

private theorem sepLaurent_le_iff (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    AddMonoidHom.mulLeft (p : ℤ) a ≤ AddMonoidHom.mulLeft (p : ℤ) b ↔ a ≤ b := by
  show (p : ℤ) * a ≤ p * b ↔ a ≤ b
  exact Int.mul_le_mul_left (by exact_mod_cast (Fact.out : p.Prime).pos)

private def sepLaurent_emb (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    LaurentSeries R →+* LaurentSeries R :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (p : ℤ)) (sepLaurent_inj p) (sepLaurent_le_iff p)

private theorem sepLaurent_emb_coeff_mul (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x : LaurentSeries R) (q : ℤ) : (sepLaurent_emb p R x).coeff ((p : ℤ) * q) = x.coeff q :=
  HahnSeries.embDomain_mk_coeff (sepLaurent_inj p) (sepLaurent_le_iff p)

private theorem sepLaurent_emb_coeff_of_not_dvd (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x : LaurentSeries R) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : (sepLaurent_emb p R x).coeff n = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨q, hq⟩
  exact hn ⟨q, hq.symm⟩

private def sepLaurent_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := by
    show (1 : LaurentSeries R).map f = 1
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    show (x * y).map f = x.map f * y.map f
    have e : ∀ z : LaurentSeries R, z.map (f : R →ₙ+* S) = z.map f := fun z => by ext n; rfl
    rw [← e, ← e x, ← e y]
    exact HahnSeries.map_mul _
  map_zero' := by
    show (0 : LaurentSeries R).map f = 0
    ext n
    simp
  map_add' x y := by
    show (x + y).map f = x.map f + y.map f
    ext n
    simp

private def sepLaurent_incl (p : ℕ) [Fact p.Prime] (F : Subfield k) :
    LaurentSeries F →+* LaurentSeries k :=
  (sepLaurent_emb p k).comp (sepLaurent_map F.subtype)

private theorem sepLaurent_incl_coeff_mul (p : ℕ) [Fact p.Prime] (F : Subfield k)
    (x : LaurentSeries F) (q : ℤ) :
    (sepLaurent_incl p F x).coeff ((p : ℤ) * q) = (x.coeff q : k) := by
  rw [sepLaurent_incl, RingHom.comp_apply, sepLaurent_emb_coeff_mul]
  rfl

private theorem sepLaurent_incl_coeff_of_not_dvd (p : ℕ) [Fact p.Prime] (F : Subfield k)
    (x : LaurentSeries F) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : (sepLaurent_incl p F x).coeff n = 0 := by
  rw [sepLaurent_incl, RingHom.comp_apply]
  exact sepLaurent_emb_coeff_of_not_dvd p _ hn

private def sepLaurent_P (p : ℕ) (F : Subfield k) (g : LaurentSeries k) : Prop :=
  ∀ n : ℤ, g.coeff n ∈ F ∧ (¬ (p : ℤ) ∣ n → g.coeff n = 0)

private theorem sepLaurent_P_incl (p : ℕ) [Fact p.Prime] (F : Subfield k) (x : LaurentSeries F) :
    sepLaurent_P p F (sepLaurent_incl p F x) := by
  intro n
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨q, rfl⟩ := hn
    rw [sepLaurent_incl_coeff_mul]
    exact ⟨(x.coeff q).2, fun h => absurd (dvd_mul_right _ _) h⟩
  · have h0 := sepLaurent_incl_coeff_of_not_dvd p F x hn
    exact ⟨h0 ▸ F.zero_mem, fun _ => h0⟩

private theorem sepLaurent_exists_incl (p : ℕ) [Fact p.Prime] (F : Subfield k) {g : LaurentSeries k}
    (hg : sepLaurent_P p F g) : ∃ x, sepLaurent_incl p F x = g := by
  refine ⟨sepLaurent_mk (fun q => (⟨g.coeff ((p : ℤ) * q), (hg _).1⟩ : F)) (min g.order 0) ?_, ?_⟩
  · intro q hq
    apply Subtype.ext
    show g.coeff ((p : ℤ) * q) = 0
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h1 : q < g.order := lt_of_lt_of_le hq (min_le_left _ _)
    have h2 : q < 0 := lt_of_lt_of_le hq (min_le_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (le_of_lt (neg_pos.mpr h2))]
  · ext n
    by_cases hn : (p : ℤ) ∣ n
    · obtain ⟨q, rfl⟩ := hn
      rw [sepLaurent_incl_coeff_mul]
      rfl
    · rw [(hg n).2 hn]
      exact sepLaurent_incl_coeff_of_not_dvd p F _ hn

def sepLaurentField (p : ℕ) [Fact p.Prime] [CharP k p] (B S : Set k) :
    Subfield (LaurentSeries k) where
  carrier := {g | ∀ n : ℤ, g.coeff n ∈ sepCoeffField p B S ∧ (¬ (p : ℤ) ∣ n → g.coeff n = 0)}
  mul_mem' {a b} ha hb := by
    obtain ⟨x, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) ha
    obtain ⟨y, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) hb
    rw [← map_mul]
    exact sepLaurent_P_incl p _ _
  one_mem' := by
    rw [← map_one (sepLaurent_incl p (sepCoeffField p B S))]
    exact sepLaurent_P_incl p _ _
  add_mem' {a b} ha hb := by
    obtain ⟨x, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) ha
    obtain ⟨y, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) hb
    rw [← map_add]
    exact sepLaurent_P_incl p _ _
  zero_mem' := by
    rw [← map_zero (sepLaurent_incl p (sepCoeffField p B S))]
    exact sepLaurent_P_incl p _ _
  neg_mem' {a} ha := by
    obtain ⟨x, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) ha
    rw [← map_neg]
    exact sepLaurent_P_incl p _ _
  inv_mem' a ha := by
    obtain ⟨x, rfl⟩ := sepLaurent_exists_incl p (sepCoeffField p B S) ha
    rw [← map_inv₀]
    exact sepLaurent_P_incl p _ _

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem sepLaurentField_mem_iff {B S : Set k} {g : LaurentSeries k} :
    g ∈ sepLaurentField p B S ↔
      ∀ n : ℤ, g.coeff n ∈ sepCoeffField p B S ∧ (¬ (p : ℤ) ∣ n → g.coeff n = 0) :=
  Iff.rfl

theorem sepLaurentField_antitone {B S S' : Set k} (h : S ⊆ S') :
    sepLaurentField p B S' ≤ sepLaurentField p B S := by
  intro g hg
  rw [sepLaurentField_mem_iff] at hg ⊢
  intro n
  exact ⟨Subfield.closure_mono (Set.union_subset_union_right _ (Set.sdiff_subset_sdiff_right h))
    (hg n).1, (hg n).2⟩

theorem sepLaurentField_exists_powerSeries {B S : Set k} {g : LaurentSeries k}
    (hg : g ∈ sepLaurentField p B S) :
    ∃ (m : ℕ) (h : PowerSeries k), (∀ n, PowerSeries.coeff n h ∈ sepCoeffField p B S) ∧
      (∀ n, ¬ p ∣ n → PowerSeries.coeff n h = 0) ∧
      algebraMap (PowerSeries k) (LaurentSeries k) h =
        g * algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ (p * m)) := by
  rw [sepLaurentField_mem_iff] at hg
  have hp := (Fact.out : p.Prime)
  refine ⟨g.order.natAbs, PowerSeries.mk fun n => g.coeff ((n : ℤ) - ((p * g.order.natAbs : ℕ) : ℤ)),
    ?_, ?_, ?_⟩
  · intro n
    rw [PowerSeries.coeff_mk]
    exact (hg _).1
  · intro n hn
    rw [PowerSeries.coeff_mk]
    apply (hg _).2
    intro hdvd
    apply hn
    have h2 : (p : ℤ) ∣ ((p * g.order.natAbs : ℕ) : ℤ) := by
      push_cast
      exact dvd_mul_right _ _
    have h3 : (p : ℤ) ∣ (n : ℤ) := by
      have := dvd_add hdvd h2
      rwa [sub_add_cancel] at this
    exact_mod_cast h3
  · rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]
    ext n
    have hmul := HahnSeries.coeff_mul_single_add (x := g) (r := (1 : k))
      (a := n - ((p * g.order.natAbs : ℕ) : ℤ)) (b := ((p * g.order.natAbs : ℕ) : ℤ))
    rw [sub_add_cancel, mul_one] at hmul
    rw [hmul]
    rcases le_or_gt 0 n with h0 | h0
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    · have hL : (HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n =>
          g.coeff ((n : ℤ) - ((p * g.order.natAbs : ℕ) : ℤ)))).coeff n = 0 := by
        rw [HahnSeries.ofPowerSeries_apply]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨j, hj⟩
        have : (0 : ℤ) ≤ n := by
          rw [← hj]
          simp
        omega
      rw [hL, HahnSeries.coeff_eq_zero_of_lt_order]
      have habs : -g.order ≤ (g.order.natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs _
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hN : ((p * g.order.natAbs : ℕ) : ℤ) = (p : ℤ) * (g.order.natAbs : ℤ) := by push_cast; ring
      rw [hN]
      nlinarith [mul_le_mul_of_nonneg_right hp1 (Int.natCast_nonneg g.order.natAbs)]

private theorem sepLaurent_coeff_pow_char (H : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (H ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) H) ^ p else 0 := by
  have hp := (Fact.out : p.Prime)
  have : CharP (PowerSeries k) p :=
    charP_of_injective_algebraMap (algebraMap k (PowerSeries k)).injective p
  have hdvd : (PowerSeries.X : PowerSeries k) ^ (n + 1) ∣
      H - ((PowerSeries.trunc (n + 1) H : Polynomial k) : PowerSeries k) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hH : H = ((PowerSeries.trunc (n + 1) H : Polynomial k) : PowerSeries k) +
      PowerSeries.X ^ (n + 1) * R := by
    rw [← hR]
    ring
  have hlt : ¬ (n + 1) * p ≤ n := by nlinarith [hp.one_lt]
  conv_lhs => rw [hH]
  rw [add_pow_char, mul_pow, ← pow_mul, map_add, PowerSeries.coeff_X_pow_mul', if_neg hlt, add_zero,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand,
    Polynomial.coeff_map, Polynomial.coeff_expand hp.pos]
  split_ifs with h
  · rw [frobenius_def, PowerSeries.coeff_trunc,
      if_pos (Nat.lt_succ_of_le (Nat.div_le_self n p))]
  · exact map_zero _

private theorem sepLaurent_exists_root {B : Set k} (hB : IsPBasis p (Subtype.val : B → k)) (x : k)
    (hx : ∀ S : Finset k, (S : Set k) ⊆ B → x ∈ sepCoeffField p B S) : ∃ y : k, y ^ p = x := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha, hax⟩ := hB.isPGenerating x
  set S : Finset k := (a.support.biUnion fun μ => μ.support).image Subtype.val with hS
  have hSB : (S : Set k) ⊆ B := by
    intro y hy
    rw [hS, Finset.coe_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact i.2
  have hxS := hx S hSB
  have hle : sepCoeffField p B S ≤
      PBasis.combSubfield (p := p) (Subtype.val : (B \ (S : Set k) : Set k) → k) := by
    rw [sepCoeffField, Subfield.closure_le]
    rintro y (⟨z, rfl⟩ | hy)
    · exact PBasis.pow_mem (b := (Subtype.val : (B \ (S : Set k) : Set k) → k)) z
    · exact PBasis.mem_combinations (b := (Subtype.val : (B \ (S : Set k) : Set k) → k)) ⟨y, hy⟩
  obtain ⟨a', ha', hax'⟩ := hle hxS
  let f : (B \ (S : Set k) : Set k) → B := fun i => ⟨i.1, i.2.1⟩
  have hf : Function.Injective f := fun i j h => by
    have h2 := congrArg Subtype.val h
    exact Subtype.ext h2
  have hcomp : (Subtype.val : B → k) ∘ f = Subtype.val := rfl
  have ha'' : ∀ μ ∈ (a'.mapDomain (Finsupp.mapDomain f)).support, PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact ha' ν hν j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
      exact hp.pos
  have heq : a = a'.mapDomain (Finsupp.mapDomain f) := by
    apply hB.isPIndependent.eq_of_combination_eq ha ha''
    rw [PBasis.combination_mapDomain hf, hcomp, hax, hax']
  have hzero : ∀ μ ∈ a.support, μ = 0 := by
    intro μ hμ
    ext i
    by_contra hi
    have hiμ : i ∈ μ.support := Finsupp.mem_support_iff.mpr hi
    have hiS : (i : k) ∈ S := by
      rw [hS]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_biUnion.mpr ⟨μ, hμ, hiμ⟩, rfl⟩
    have hμ' := hμ
    rw [heq] at hμ'
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ')
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hiμ)
    exact j.2.2 hiS
  have hsingle : a = Finsupp.single 0 (a 0) := by
    ext μ
    by_cases hμ : μ = 0
    · rw [hμ, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hμ]
      by_contra h
      exact hμ (hzero μ (Finsupp.mem_support_iff.mpr h))
  refine ⟨a 0, ?_⟩
  rw [← hax, hsingle, PBasis.combination_single hp.ne_zero, PBasis.monomial_zero, mul_one,
    Finsupp.single_eq_same]

theorem sepLaurentField_iInf {B : Set k} (hB : IsPBasis p (Subtype.val : B → k))
    (g : LaurentSeries k) (hg : ∀ S : Finset k, (S : Set k) ⊆ B → g ∈ sepLaurentField p B S) :
    ∃ h : LaurentSeries k, h ^ p = g := by
  classical
  have hp := (Fact.out : p.Prime)
  have hroot : ∀ n : ℤ, ∃ y : k, y ^ p = g.coeff n := fun n =>
    sepLaurent_exists_root hB (g.coeff n) (fun S hS => (sepLaurentField_mem_iff.mp (hg S hS) n).1)
  obtain ⟨m, H, -, hH0, hH⟩ := sepLaurentField_exists_powerSeries (hg ∅ (by simp))
  have hHc : ∀ j : ℕ, PowerSeries.coeff j H = g.coeff ((j : ℤ) - ((p * m : ℕ) : ℤ)) := by
    intro j
    have h1 : (algebraMap (PowerSeries k) (LaurentSeries k) H).coeff (j : ℤ) =
        (g * algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ (p * m))).coeff (j : ℤ) := by
      rw [hH]
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_X_pow] at h1
    rw [h1]
    have := HahnSeries.coeff_mul_single_add (x := g) (r := (1 : k))
      (a := (j : ℤ) - ((p * m : ℕ) : ℤ)) (b := ((p * m : ℕ) : ℤ))
    rw [sub_add_cancel, mul_one] at this
    exact this
  set R : PowerSeries k := PowerSeries.mk fun i =>
    Classical.choose (hroot (((p * i : ℕ) : ℤ) - ((p * m : ℕ) : ℤ))) with hRdef
  have hRp : R ^ p = H := by
    ext n
    rw [sepLaurent_coeff_pow_char]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left c hp.pos, hRdef, PowerSeries.coeff_mk,
        Classical.choose_spec (hroot _), hHc]
    · exact (hH0 n hd).symm
  refine ⟨algebraMap (PowerSeries k) (LaurentSeries k) R * HahnSeries.single (-(m : ℤ)) 1, ?_⟩
  rw [mul_pow, ← map_pow, hRp, hH, HahnSeries.single_pow, one_pow, LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_X_pow, mul_assoc, HahnSeries.single_mul_single, mul_one]
  have h0 : ((p * m : ℕ) : ℤ) + p • (-(m : ℤ)) = 0 := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h0]
  exact mul_one g

private theorem sepLaurent_coeffField_empty {B : Set k} (hB : IsPBasis p (Subtype.val : B → k)) :
    sepCoeffField p B ∅ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, -, rfl⟩ := hB.isPGenerating x
  unfold PBasis.combination Finsupp.sum
  refine sum_mem fun μ _ => mul_mem (Subfield.subset_closure (Or.inl ⟨a μ, rfl⟩)) ?_
  unfold PBasis.monomial Finsupp.prod
  refine prod_mem fun i _ => pow_mem ?_ _
  exact Subfield.subset_closure (Or.inr ⟨i.2, by simp⟩)

private theorem sepLaurent_relfinrank_insert {K : Type*} [Field K] {E : Subfield K} {x : K}
    (hxp : x ^ p ∈ E) :
    0 < Subfield.relfinrank E (Subfield.closure (insert x (E : Set K))) ∧
      Subfield.relfinrank E (Subfield.closure (insert x (E : Set K))) ≤ p := by
  have hp := (Fact.out : p.Prime)
  have hle : E ≤ Subfield.closure (insert x (E : Set K)) := fun y hy =>
    Subfield.subset_closure (Set.mem_insert_of_mem _ hy)
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  have hrange : Set.range (algebraMap E K) = (E : Set K) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin E {x} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield, hrange,
      Set.union_singleton]
  rw [heq]
  have hroot : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)) = 0 := by
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    exact sub_self _
  have hmon : (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have hint : IsIntegral E x := ⟨_, hmon, by rw [← Polynomial.aeval_def]; exact hroot⟩
  rw [IntermediateField.adjoin.finrank hint]
  refine ⟨minpoly.natDegree_pos hint, ?_⟩
  have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd E x hroot)
    (Polynomial.X_pow_sub_C_ne_zero hp.pos _)
  rwa [Polynomial.natDegree_X_pow_sub_C] at h

private theorem sepLaurent_relfinrank_coeffField {B : Set k}
    (hB : IsPBasis p (Subtype.val : B → k)) (S : Finset k) (hS : (S : Set k) ⊆ B) :
    0 < Subfield.relfinrank (sepCoeffField p B S) ⊤ ∧
      Subfield.relfinrank (sepCoeffField p B S) ⊤ ≤ p ^ S.card := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.coe_empty, sepLaurent_coeffField_empty hB, Subfield.relfinrank_self]
    simp
  · intro s S hs ih hS'
    have hsB : s ∈ B := hS' (by simp)
    have hSB : (S : Set k) ⊆ B := fun y hy => hS' (by simp [hy])
    obtain ⟨ih1, ih2⟩ := ih hSB
    rw [Finset.card_insert_of_notMem hs, Finset.coe_insert]
    have hEE' : sepCoeffField p B (insert s (S : Set k)) ≤ sepCoeffField p B S :=
      Subfield.closure_mono (Set.union_subset_union_right _
        (Set.sdiff_subset_sdiff_right (Set.subset_insert _ _)))
    have hEq : sepCoeffField p B S =
        Subfield.closure (insert s (sepCoeffField p B (insert s (S : Set k)) : Set k)) := by
      apply le_antisymm
      · rw [sepCoeffField, Subfield.closure_le]
        rintro y (⟨z, rfl⟩ | ⟨hyB, hyS⟩)
        · exact Subfield.subset_closure
            (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inl ⟨z, rfl⟩)))
        · by_cases hys : y = s
          · rw [hys]
            exact Subfield.subset_closure (Set.mem_insert _ _)
          · refine Subfield.subset_closure (Set.mem_insert_of_mem _ (Subfield.subset_closure
              (Or.inr ⟨hyB, ?_⟩)))
            rintro (h | h)
            exacts [hys h, hyS h]
      · rw [Subfield.closure_le]
        intro y hy
        rcases hy with rfl | hy
        · exact Subfield.subset_closure (Or.inr ⟨hsB, hs⟩)
        · exact hEE' hy
    have hsp : s ^ p ∈ sepCoeffField p B (insert s (S : Set k)) :=
      Subfield.subset_closure (Or.inl ⟨s, rfl⟩)
    obtain ⟨h1, h2⟩ := sepLaurent_relfinrank_insert hsp
    rw [← hEq] at h1 h2
    rw [← Subfield.relfinrank_mul_relfinrank hEE' le_top, pow_succ]
    exact ⟨Nat.mul_pos h1 ih1, (Nat.mul_le_mul h2 ih2).trans (le_of_eq (mul_comm _ _))⟩

theorem sepLaurentField_finrank {B : Set k} (hB : IsPBasis p (Subtype.val : B → k))
    (S : Finset k) (hS : (S : Set k) ⊆ B) :
    FiniteDimensional (sepLaurentField p B S) (LaurentSeries k) ∧
      Module.finrank (sepLaurentField p B S) (LaurentSeries k) ≤ p ^ (S.card + 1) := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨hpos, hdeg⟩ := sepLaurent_relfinrank_coeffField hB S hS
  rw [Subfield.relfinrank_top_right] at hpos hdeg
  have : FiniteDimensional (sepCoeffField p B S) k := Module.finite_of_finrank_pos hpos
  let bs := Module.finBasis (sepCoeffField p B S) k
  let v : Fin p × Fin (Module.finrank (sepCoeffField p B S) k) → LaurentSeries k :=
    fun ij => HahnSeries.single ((ij.1 : ℕ) : ℤ) (bs ij.2 : k)
  have hspan : Submodule.span (sepLaurentField p B S) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let ℓ : Fin p × Fin (Module.finrank (sepCoeffField p B S) k) → LaurentSeries k := fun ij =>
      sepLaurent_mk (fun n => if (p : ℤ) ∣ n then ((bs.repr (g.coeff (n + ((ij.1 : ℕ) : ℤ)))) ij.2 : k)
        else 0) (g.order - ((ij.1 : ℕ) : ℤ)) (by
          intro n hn
          split_ifs
          · rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith)]
            simp
          · rfl)
    have hℓ : ∀ ij, ℓ ij ∈ sepLaurentField p B S := by
      intro ij
      rw [sepLaurentField_mem_iff]
      intro n
      rw [sepLaurent_mk_coeff]
      split_ifs with h
      · exact ⟨SetLike.coe_mem _, fun h' => absurd h h'⟩
      · exact ⟨(sepCoeffField p B S).zero_mem, fun _ => rfl⟩
    have hsum : g = ∑ ij, (⟨ℓ ij, hℓ ij⟩ : sepLaurentField p B S) • v ij := by
      ext n
      rw [HahnSeries.coeff_sum, Fintype.sum_prod_type]
      obtain ⟨r, hr⟩ : ∃ r : ℤ, r = n % (p : ℤ) := ⟨_, rfl⟩
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have h1 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hpz.ne'
      have h2 : r < p := by rw [hr]; exact Int.emod_lt_of_pos _ hpz
      let i0 : Fin p := ⟨r.toNat, by omega⟩
      have hiff : ∀ i : Fin p, (p : ℤ) ∣ n - ((i : ℕ) : ℤ) ↔ i = i0 := by
        intro i
        constructor
        · intro hd
          have h3 : n % (p : ℤ) = ((i : ℕ) : ℤ) % p :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
          rw [Int.emod_eq_of_lt (a := ((i : ℕ) : ℤ)) (b := (p : ℤ)) (by positivity)
            (by exact_mod_cast i.2), ← hr] at h3
          apply Fin.ext
          show (i : ℕ) = r.toNat
          omega
        · rintro rfl
          have h4 : (p : ℤ) ∣ n - r := by
            rw [hr, Int.emod_def, sub_sub_cancel]
            exact dvd_mul_right _ _
          have h5 : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg h1
          show (p : ℤ) ∣ n - ((r.toNat : ℕ) : ℤ)
          rw [h5]
          exact h4
      have hterm : ∀ (i : Fin p) (j : Fin (Module.finrank (sepCoeffField p B S) k)),
          (((⟨ℓ (i, j), hℓ (i, j)⟩ : sepLaurentField p B S) • v (i, j)).coeff n) =
            (if (p : ℤ) ∣ n - ((i : ℕ) : ℤ) then ((bs.repr (g.coeff n)) j : k) else 0) * bs j := by
        intro i j
        have hmul := HahnSeries.coeff_mul_single_add (x := ℓ (i, j)) (r := (bs j : k))
          (a := n - ((i : ℕ) : ℤ)) (b := ((i : ℕ) : ℤ))
        rw [sub_add_cancel] at hmul
        rw [Subfield.smul_def, smul_eq_mul]
        show (ℓ (i, j) * HahnSeries.single ((i : ℕ) : ℤ) (bs j : k)).coeff n = _
        rw [hmul, sepLaurent_mk_coeff, sub_add_cancel]
      simp_rw [hterm]
      have hinner : ∀ i : Fin p, ∑ j, (if (p : ℤ) ∣ n - ((i : ℕ) : ℤ) then
          ((bs.repr (g.coeff n)) j : k) else 0) * bs j =
            if (p : ℤ) ∣ n - ((i : ℕ) : ℤ) then g.coeff n else 0 := by
        intro i
        split_ifs
        · conv_rhs => rw [← bs.sum_repr (g.coeff n)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rfl
        · simp
      simp_rw [hinner, hiff]
      rw [Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _)]
    rw [hsum]
    exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  refine ⟨⟨⟨Finset.univ.image v, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspan]⟩⟩, ?_⟩
  refine (finrank_le_of_span_eq_top hspan).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_succ, mul_comm]
  exact Nat.mul_le_mul_right p hdeg

end LargeCharacteristic
