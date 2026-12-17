import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff (R : Subalgebra k K) (a x : K) :
    x ∈ Desingularization.LogRegularModels.spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold Desingularization.LogRegularModels.spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_pow_mem_spanIn (R : Subalgebra k K) {a b : K} (N : ℕ) (h : a ^ N ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_spanIn_singleton_iff] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_spanIn_singleton_iff R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hra, mul_pow, hsb]; ring

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem laurentMonomial_one {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e (fun _ => 1) = ∏ i, (e i : K) := by
  simp [laurentMonomial]

theorem laurentMonomial_const {r : ℕ} (e : Fin r → Kˣ) (N : ℕ) : laurentMonomial e (fun _ => (N : ℤ)) = (∏ i, (e i : K)) ^ N := by
  simp [laurentMonomial, Finset.prod_pow]

theorem laurentMonomial_mem_of_nonneg (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R)
    (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) : laurentMonomial e a ∈ R := by
  unfold laurentMonomial; rw [Units.coe_prod]; refine R.prod_mem fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha i)
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]; exact R.pow_mem (he i) n

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_refl 0

theorem single_one_nonneg {r : ℕ} (i : Fin r) : ∀ j, 0 ≤ (Pi.single i (1 : ℤ) : Fin r → ℤ) j := by
  intro j; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem single_one_ne_zero {r : ℕ} (i : Fin r) : (Pi.single i (1 : ℤ) : Fin r → ℤ) ≠ 0 := by
  intro h; have := congrFun h i; simp at this

theorem nonnegOrthant_eq_closure_single (r : ℕ) :
    nonnegOrthant r = AddSubmonoid.closure (Set.range fun i : Fin r => (Pi.single i 1 : Fin r → ℤ)) := by
  apply le_antisymm
  · intro a ha
    have h : a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin r → ℤ) := by
      ext j
      have := ha j
      simp [Finset.sum_apply, Pi.single_apply]
      omega
    rw [h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact single_one_nonneg i

theorem nonnegOrthant_fg (r : ℕ) : (nonnegOrthant r).FG := by
  exact (AddSubmonoid.fg_iff _).2 ⟨_, (nonnegOrthant_eq_closure_single r).symm, Set.finite_range _⟩

theorem mem_nonnegOrthant_of_nsmul_mem {r : ℕ} : ∀ a : Fin r → ℤ, ∀ n : ℕ, 0 < n → n • a ∈ nonnegOrthant r → a ∈ nonnegOrthant r := by
  intro a n hn ha i
  have h := ha i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h
  by_contra hc
  push Not at hc
  have : (n : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  linarith

theorem closure_nonnegOrthant_eq_top (r : ℕ) : AddSubgroup.closure ((nonnegOrthant r : AddSubmonoid (Fin r → ℤ)) : Set (Fin r → ℤ)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have h : a = (fun i => max (a i) 0) - (fun i => max (-a i) 0) := by
    ext i; simp only [Pi.sub_apply]; omega
  rw [h]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure (fun i => le_max_right _ _))
    (AddSubgroup.subset_closure (fun i => le_max_right _ _))

theorem exists_nsmul_one_sub_mem_nonnegOrthant {r : ℕ} (a : Fin r → ℤ) : ∃ n : ℕ, n • (fun _ => (1 : ℤ)) - a ∈ nonnegOrthant r := by
  refine ⟨∑ i, (a i).toNat, fun i => ?_⟩
  have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
    Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a i ≤ ((a i).toNat : ℤ) := Int.self_le_toNat (a i)
  have h3 : ((a i).toNat : ℤ) ≤ ((∑ j, (a j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
  omega

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_monomials_eq_spanIn_coords (R : Subalgebra k K) {r c : ℕ} (e : Fin r → Kˣ) (x : Fin r → K) (hex : ∀ i, (e i : K) = x i)
    (hx : ∀ i, x i ∈ R) (y : Fin c → K) :
    Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ nonnegOrthant r, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y) =
      Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range y) := by
  have he : ∀ i, (e i : K) ∈ R := fun i => (hex i).symm ▸ hx i
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
      have hai : 1 ≤ a i := by have := ha i; have : a i ≠ 0 := hi; omega
      set b := a - Pi.single i 1 with hbdef
      have hb : ∀ l, 0 ≤ b l := by
        intro l; by_cases hl : l = i
        · subst hl; simp [b]; exact hai
        · simp [b, hl]; exact ha l
      have hab : a = Pi.single i 1 + b := by simp [b]
      have hM : ((∏ l, e l ^ a l : Kˣ) : K) = (⟨laurentMonomial e b, laurentMonomial_mem_of_nonneg R e he b hb⟩ : R) • x i := by
        show laurentMonomial e a = laurentMonomial e b * x i
        rw [hab, laurentMonomial_add, laurentMonomial_single, mul_comm, hex]
      rw [hM]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro f (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, single_one_nonneg i, single_one_ne_zero i, ?_⟩)
      show x i = laurentMonomial e (Pi.single i 1)
      rw [laurentMonomial_single, hex]
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem monomialCoord_mem_nonUnits {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : Fin C.r) : C.x i ∈ Desingularization.LogRegularModels.nonUnits C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)

noncomputable def coordUnits {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) : Fin C.r → Kˣ := fun i => Units.mk0 (C.x i) (C.x_ne i)

theorem laurentMonomial_coordUnits {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (a : Fin C.r → ℤ) : laurentMonomial (coordUnits C) a = ∏ i, C.x i ^ a i := by
  simp [laurentMonomial, coordUnits, Units.coe_prod, Units.val_zpow_eq_zpow_val]

noncomputable def logCoord {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (πR : Set K) (hrad : Desingularization.LogRegularModels.radical C.R πR = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i}) :
    Desingularization.LogRegularModels.LogCoordinates C.R πR where
  r := C.r
  c := C.c
  d := C.d
  e := coordUnits C
  Q := nonnegOrthant C.r
  y := C.y
  W := C.W
  fg := nonnegOrthant_fg C.r
  sat := mem_nonnegOrthant_of_nsmul_mem
  gen := closure_nonnegOrthant_eq_top C.r
  maxl := C.maxl.trans (spanIn_monomials_eq_spanIn_coords C.R (coordUnits C) C.x (fun i => Units.val_mk0 _) (fun i => (monomialCoord_mem_nonUnits C i).1) C.y).symm
  res := C.res
  sep := C.sep
  dim := C.dim
  bdry := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun a _ => exists_nsmul_one_sub_mem_nonnegOrthant a, ?_⟩
    rw [hrad]
    congr 2
    show ∏ i, C.x i = laurentMonomial (coordUnits C) (fun _ => 1)
    rw [laurentMonomial_one]; simp [coordUnits]

end

variable (k : Type u) [Field k]

theorem exists_logCoordinates_of_radical_eq : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (πR : Set K),
    Desingularization.LogRegularModels.radical C.R πR = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} →
    ∃ (L : Desingularization.LogRegularModels.LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧
      ∀ i, L.W i = C.W (Fin.cast hd i) := by
  intro K _ _ η C πR hrad
  exact ⟨logCoord C πR hrad, rfl, rfl, rfl, fun a => Iff.rfl, fun i => Units.val_mk0 (C.x_ne i), fun i => rfl, fun i => rfl⟩

theorem exists_logCoordinateSystem_of_logCoordinates : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} {πR : Set K}
    (L : Desingularization.LogRegularModels.LogCoordinates R πR), IsPoint R → η.HasCenter R →
    (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) → ∃ (C : LogCoordinateSystem η) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), C.R = R ∧
      Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, C.x i} ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧
      ∀ i, L.W i = C.W (Fin.cast hd i) := by
  intro K _ _ η R πR L hpt hcen hQ
  have hQo : L.Q = nonnegOrthant L.r := AddSubmonoid.ext hQ
  have heR : ∀ i, (L.e i : K) ∈ R := by
    intro i
    have : (L.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [L.maxl]
      refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, (hQ _).2 (single_one_nonneg i), single_one_ne_zero i, ?_⟩)
      show _ = laurentMonomial L.e (Pi.single i 1)
      rw [laurentMonomial_single]
    exact this.1
  have hmaxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (L.e i : K)) ∪ Set.range L.y) := by
    rw [L.maxl, ← spanIn_monomials_eq_spanIn_coords R L.e (fun i => (L.e i : K)) (fun _ => rfl) heR L.y, hQo]
  refine ⟨{
      r := L.r, c := L.c, d := L.d, R := R, x := fun i => L.e i, y := L.y, W := L.W, pt := hpt,
      cen := hcen, x_ne := fun i => (L.e i).ne_zero, maxl := hmaxl, res := L.res, sep := L.sep, dim := L.dim },
    rfl, rfl, rfl, rfl, ?_, fun i => rfl, fun i => rfl, fun i => rfl⟩
  obtain ⟨a₀, ha₀, hord, hrad⟩ := L.bdry
  show Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, (L.e i : K)}
  rw [hrad]
  have hpos : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨n, hn⟩ := hord (fun _ => 1) ((hQ _).2 fun _ => zero_le_one)
    have h1 := (hQ _).1 hn i
    have h0 := (hQ _).1 ha₀ i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h1
    nlinarith
  apply Set.Subset.antisymm
  · apply radical_singleton_subset_of_pow_mem_spanIn R 1
    rw [pow_one, mem_spanIn_singleton_iff]
    refine ⟨laurentMonomial L.e (a₀ - fun _ => 1), laurentMonomial_mem_of_nonneg R L.e heR _ (fun i => by simp; linarith [hpos i]), ?_⟩
    show laurentMonomial L.e a₀ = _
    rw [← laurentMonomial_one, ← laurentMonomial_add]; simp
  · obtain ⟨N, hN⟩ := exists_nsmul_one_sub_mem_nonnegOrthant a₀
    apply radical_singleton_subset_of_pow_mem_spanIn R N
    rw [mem_spanIn_singleton_iff]
    refine ⟨laurentMonomial L.e (N • (fun _ => (1 : ℤ)) - a₀), laurentMonomial_mem_of_nonneg R L.e heR _ hN, ?_⟩
    show _ = _ * laurentMonomial L.e a₀
    rw [← laurentMonomial_add, sub_add_cancel, ← laurentMonomial_const]
    congr 1; ext i; simp

end Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
