import Desingularization.FunctorialResolution.ChainConstruction.AdjoiningInverses
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
namespace Desingularization.FunctorialResolution.NormalizedChartPairs.AdmissibleElements
universe u

section

section

variable {k : Type u} [CommRing k] {L : Type u} [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_eq_mul_inv_pow_of_mem_adjoin (R : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1) {y : L}
    (hy : y ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) : ∃ a ∈ R, ∃ n : ℕ, y = a * s ^ n := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by rw [pow_zero, mul_one]⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, R.one_mem, 1, by rw [pow_one, one_mul]⟩
  | algebraMap x => exact ⟨algebraMap k L x, R.algebraMap_mem x, 0, by rw [pow_zero, mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, n, rfl⟩ := hx
    obtain ⟨b, hb, m, rfl⟩ := hy
    refine ⟨a * t ^ m + b * t ^ n,
      R.add_mem (R.mul_mem ha (R.pow_mem ht m)) (R.mul_mem hb (R.pow_mem ht n)), n + m, ?_⟩
    have h1 : t ^ m * s ^ m = 1 := by rw [← mul_pow, hts, one_pow]
    have h2 : t ^ n * s ^ n = 1 := by rw [← mul_pow, hts, one_pow]
    calc a * s ^ n + b * s ^ m = a * s ^ n * (t ^ m * s ^ m) + b * s ^ m * (t ^ n * s ^ n) := by
          rw [h1, h2, mul_one, mul_one]
      _ = _ := by ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, n, rfl⟩ := hx
    obtain ⟨b, hb, m, rfl⟩ := hy
    exact ⟨a * b, R.mul_mem ha hb, n + m, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_mul_pow_mem_of_mem_adjoin_inv (R : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1) {y : L}
    (hy : y ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) : ∃ m : ℕ, y * t ^ m ∈ R := by
  obtain ⟨a, ha, n, rfl⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_eq_mul_inv_pow_of_mem_adjoin R ht hts hy
  refine ⟨n, ?_⟩
  have e : a * s ^ n * t ^ n = a := by
    rw [mul_assoc, ← mul_pow, mul_comm s t, hts, one_pow, mul_one]
  rw [e]
  exact ha

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.localization_eq_adjoin_inv (R : Subalgebra k L) {t ti : L} (h : t * ti = 1) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse R t = Algebra.adjoin k ((R : Set L) ∪ {ti}) := by
  have hu : IsUnit t := (⟨⟨t, ti, h, by rw [mul_comm]; exact h⟩, rfl⟩ : IsUnit t)
  have e : Ring.inverse t = ti := by
    calc Ring.inverse t = Ring.inverse t * (t * ti) := by rw [h, mul_one]
      _ = (Ring.inverse t * t) * ti := by ring
      _ = ti := by rw [Ring.inverse_mul_cancel t hu, one_mul]
  rw [_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse, e]

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_adjoin_inv {R : Subalgebra k L} (hR : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra R) {t ti : L} (ht : t ∈ R) (h : t * ti = 1) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra (Algebra.adjoin k ((R : Set L) ∪ {ti})) := by
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.localization_eq_adjoin_inv R h]
  exact _root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_adjoinInverse hR ht ((⟨⟨t, ti, h, by rw [mul_comm]; exact h⟩, rfl⟩ : IsUnit t))

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integralClosure_le_of_integrallyClosedIn {T S : Subalgebra k L} (hS : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra S) (hTS : T ≤ S) :
    (integralClosure T L).restrictScalars k ≤ S := fun x hx => hS x (_root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegral_of_le hTS hx)

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_integralClosure_restrictScalars (T : Subalgebra k L) : T ≤ (integralClosure T L).restrictScalars k := fun x hx =>
  (integralClosure T L).algebraMap_mem (⟨x, hx⟩ : T)

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.isIntegral_of_isIntegral_of_subset {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ L] [Algebra R₂ L]
    (S : Subalgebra R₁ L) (T : Subalgebra R₂ L) (hST : ∀ x ∈ S, x ∈ T) {y : L} (hy : IsIntegral S y) :
    IsIntegral T y := by
  let ψ : S →+* T := (algebraMap S L).codRestrict T fun x => hST x x.2
  exact IsIntegral.map_of_comp_eq ψ (RingHom.id L) (RingHom.ext fun _ => rfl) hy

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_subset_span_of_le {B B' : Subalgebra k L} (h : B ≤ B') (s : Set L) :
    (Submodule.span B s : Set L) ⊆ Submodule.span B' s := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul b x _ hx => exact Submodule.smul_mem _ (⟨b, h b.2⟩ : B') hx

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_span_of_le {B Z : Subalgebra k L} (h : B ≤ Z) (s : Set L) :
    Submodule.span Z (Submodule.span B s : Set L) = Submodule.span Z s :=
  le_antisymm (Submodule.span_le.2 (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_subset_span_of_le h s)) (Submodule.span_mono Submodule.subset_span)

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_eq_span_of_le {B Z : Subalgebra k L} (h : B ≤ Z) {s t : Set L}
    (hst : Submodule.span B s = Submodule.span B t) : Submodule.span Z s = Submodule.span Z t := by
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_span_of_le h s, hst, _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_span_of_le h t]

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_image2_mul_eq {Z : Subalgebra k L} {S T : Set L} (h : Submodule.span Z S = Submodule.span Z T) :
    Submodule.span Z (Set.image2 (· * ·) S S) = Submodule.span Z (Set.image2 (· * ·) T T) := by
  rw [Set.image2_mul, Set.image2_mul, ← Submodule.span_mul_span, ← Submodule.span_mul_span, h]

end

section

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem {T : Subalgebra k K} {x y : K} (hy : y ∈ T) (hxy : (x * y)⁻¹ ∈ T) (h0 : x * y ≠ 0) :
    x⁻¹ ∈ T := by
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact T.mul_mem hy hxy

end

section

variable {k : Type u} [CommRing k] {L1 : Type u} [CommRing L1] [Algebra k L1] (A : Type u) [CommRing A]
  {L2 : Type u} [CommRing L2] [Algebra A L2] (ι : L1 →+* L2) {I : Type*} (X G : I → Set L2)

def _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements (R : Subalgebra k L1) : Set L1 :=
  {x | x ∈ R ∧ ∀ i, ι x ∈ Submodule.span (Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) (G i)}

variable {A ι X G}

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements_mono {R Z : Subalgebra k L1} (h : R ≤ Z) : _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R ⊆ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G Z := by
  rintro x ⟨hx, hi⟩
  exact ⟨h hx, fun i =>
    _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_subset_span_of_le (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h))) _ (hi i)⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements_localization_subset_span [Finite I] {R : Subalgebra k L1} {t ti : L1} (ht : t ∈ R) (hts : t * ti = 1) :
    _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G (Algebra.adjoin k ((R : Set L1) ∪ {ti})) ⊆
      Submodule.span (Algebra.adjoin k ((R : Set L1) ∪ {ti})) (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R) := by
  set Z := Algebra.adjoin k ((R : Set L1) ∪ {ti}) with hZ
  rintro x ⟨hxZ, hxi⟩
  have hZf : ∀ z ∈ Z, ∃ m : ℕ, z * t ^ m ∈ R := fun z hz => _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_mul_pow_mem_of_mem_adjoin_inv R ht hts hz
  have hB : ∀ i, ∀ b ∈ Algebra.adjoin A ((ι '' (Z : Set L1)) ∪ X i),
      ∃ m : ℕ, b * ι t ^ m ∈ Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i) := by
    intro i b hb
    have htB : ι t ∈ Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i) :=
      Algebra.subset_adjoin (Or.inl ⟨t, ht, rfl⟩)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · obtain ⟨m, hm⟩ := hZf z hz
        exact ⟨m, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin (Or.inl ⟨_, hm, rfl⟩)⟩
      · exact ⟨0, by rw [pow_zero, mul_one]; exact Algebra.subset_adjoin (Or.inr hx)⟩
    | algebraMap a => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ a⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨m + n, ?_⟩
      have e : (x + y) * ι t ^ (m + n) = x * ι t ^ m * ι t ^ n + y * ι t ^ n * ι t ^ m := by ring
      rw [e]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hm (Subalgebra.pow_mem _ htB _))
        (Subalgebra.mul_mem _ hn (Subalgebra.pow_mem _ htB _))
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨m + n, ?_⟩
      have e : x * y * ι t ^ (m + n) = (x * ι t ^ m) * (y * ι t ^ n) := by ring
      rw [e]
      exact Subalgebra.mul_mem _ hm hn
  have hS : ∀ i, ∃ m : ℕ, ι x * ι t ^ m ∈
      Submodule.span (Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) (G i) := by
    intro i
    have htB : ι t ∈ Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i) :=
      Algebra.subset_adjoin (Or.inl ⟨t, ht, rfl⟩)
    have key : ∀ y ∈ Submodule.span (Algebra.adjoin A ((ι '' (Z : Set L1)) ∪ X i)) (G i), ∃ m : ℕ,
        y * ι t ^ m ∈ Submodule.span (Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) (G i) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact ⟨0, by rw [pow_zero, mul_one]; exact Submodule.subset_span hy⟩
      | zero => exact ⟨0, by rw [zero_mul]; exact Submodule.zero_mem _⟩
      | add y z _ _ hy hz =>
        obtain ⟨m, hm⟩ := hy
        obtain ⟨n, hn⟩ := hz
        refine ⟨m + n, ?_⟩
        have e : (y + z) * ι t ^ (m + n) =
            (⟨ι t ^ n, Subalgebra.pow_mem _ htB _⟩ : Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) •
              (y * ι t ^ m) +
            (⟨ι t ^ m, Subalgebra.pow_mem _ htB _⟩ : Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) •
              (z * ι t ^ n) := by
          simp only [Subalgebra.smul_def, smul_eq_mul]; ring
        rw [e]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ hn)
      | smul b y _ hy =>
        obtain ⟨m, hm⟩ := hy
        obtain ⟨n, hn⟩ := hB i b b.2
        refine ⟨n + m, ?_⟩
        have e : (b • y) * ι t ^ (n + m) =
            (⟨(b : L2) * ι t ^ n, hn⟩ : Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) •
              (y * ι t ^ m) := by
          simp only [Subalgebra.smul_def, smul_eq_mul]; ring
        rw [e]
        exact Submodule.smul_mem _ _ hm
    exact key _ (hxi i)
  choose m hm using hS
  obtain ⟨m0, hm0⟩ := hZf x hxZ
  obtain ⟨M, hM⟩ := Finite.bddAbove_range m
  have hx' : x * t ^ (M + m0) ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R := by
    refine ⟨?_, fun i => ?_⟩
    · have e : x * t ^ (M + m0) = (x * t ^ m0) * t ^ M := by rw [pow_add]; ring
      rw [e]
      exact R.mul_mem hm0 (R.pow_mem ht _)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hM ⟨i, rfl⟩)
      have htB : ι t ∈ Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i) :=
        Algebra.subset_adjoin (Or.inl ⟨t, ht, rfl⟩)
      have e : ι (x * t ^ (M + m0)) =
          (⟨ι t ^ (j + m0), Subalgebra.pow_mem _ htB _⟩ :
              Algebra.adjoin A ((ι '' (R : Set L1)) ∪ X i)) •
            (ι x * ι t ^ m i) := by
        simp only [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, hj]; ring
      rw [e]
      exact Submodule.smul_mem _ _ (hm i)
  have hti : ti ∈ Z := Algebra.subset_adjoin (Or.inr rfl)
  have e : x = (⟨ti ^ (M + m0), Z.pow_mem hti _⟩ : Z) • (x * t ^ (M + m0)) := by
    have h1 : ti ^ (M + m0) * t ^ (M + m0) = 1 := by
      rw [← mul_pow, mul_comm ti t, hts, one_pow]
    simp only [Subalgebra.smul_def, smul_eq_mul]
    calc x = x * (ti ^ (M + m0) * t ^ (M + m0)) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [SetLike.mem_coe, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx')

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_localization [Finite I] {R Z : Subalgebra k L1} {t ti : L1} (ht : t ∈ R) (hts : t * ti = 1)
    (hZ : Z = Algebra.adjoin k ((R : Set L1) ∪ {ti})) :
    Submodule.span Z (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R) = Submodule.span Z (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G Z) := by
  subst hZ
  exact le_antisymm (Submodule.span_le.2 fun x hx => Submodule.subset_span
      (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements_mono (fun y hy => Algebra.subset_adjoin (Or.inl hy)) hx))
    (Submodule.span_le.2 (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements_localization_subset_span ht hts))

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_eq [Finite I] {R R' Z : Subalgebra k L1} {t ti t' ti' : L1} (ht : t ∈ R)
    (hts : t * ti = 1)
    (ht' : t' ∈ R') (hts' : t' * ti' = 1) (hZ : Z = Algebra.adjoin k ((R : Set L1) ∪ {ti}))
    (hZ' : Z = Algebra.adjoin k ((R' : Set L1) ∪ {ti'})) :
    Submodule.span Z (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R) = Submodule.span Z (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements A ι X G R') := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_localization ht hts hZ, _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_localization ht' hts' hZ']

end

section

variable {k : Type u} [CommRing k] {L : Type u} [CommRing L] [Algebra k L]

def _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart (Y : Subalgebra k L) (Gn : Set L) (hi : L) : Subalgebra k L :=
  (integralClosure (Algebra.adjoin k ((Y : Set L) ∪ (fun g => g * hi) '' Gn)) L).restrictScalars k

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart (Y : Subalgebra k L) (Gn : Set L) (hi : L) : Y ≤ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi := fun _ hx =>
  _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_integralClosure_restrictScalars _ (Algebra.subset_adjoin (Or.inl hx))

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_normalizedBlowupChart (Y : Subalgebra k L) {Gn : Set L} (hi : L) {g : L} (hg : g ∈ Gn) :
    g * hi ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi :=
  _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_integralClosure_restrictScalars _ (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_normalizedBlowupChart (Y : Subalgebra k L) (Gn : Set L) (hi : L) : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi) := _root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_integralClosure _

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_adjoin_normalizedBlowupChart {Y Y' : Subalgebra k L} {εi : L}
    (hZ : Algebra.adjoin k ((Y : Set L) ∪ Y') = Algebra.adjoin k ((Y : Set L) ∪ {εi}))
    {Gn : Set L} {hi s : L}
    (hs : s ∈ Submodule.span (Algebra.adjoin k ((Y : Set L) ∪ Y')) Gn) :
    s * hi ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {εi}) := by
  have hZN : ∀ z ∈ Algebra.adjoin k ((Y : Set L) ∪ Y'),
      z ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {εi}) := by
    intro z hz
    rw [hZ] at hz
    exact Algebra.adjoin_mono
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart Y Gn hi))) hz
  induction hs using Submodule.span_induction with
  | mem g hg => exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_normalizedBlowupChart Y hi hg))
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul z x _ hx =>
    have e : (z • x) * hi = (z : L) * (x * hi) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    rw [e]
    exact Subalgebra.mul_mem _ (hZN _ z.2) hx

theorem _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_normalizedBlowup_pair {Y Y' : Subalgebra k L} {ε εi εi' : L} (hε : ε ∈ Y) (hεi : εi ∈ Y') (hεε : ε * εi = 1)
    (hεi' : εi' ∈ Y)
    (hZ : Algebra.adjoin k ((Y : Set L) ∪ Y') = Algebra.adjoin k ((Y : Set L) ∪ {εi}))
    (hZ' : Algebra.adjoin k ((Y' : Set L) ∪ Y) = Algebra.adjoin k ((Y' : Set L) ∪ {εi'}))
    {Gn Gn' : Set L} {g0 hi g0' hi' : L} (hg0 : g0 ∈ Gn) (hgi : g0 * hi = 1) (hg0' : g0' ∈ Gn')
    (hgi' : g0' * hi' = 1)
    (hsp : Submodule.span (Algebra.adjoin k ((Y : Set L) ∪ Y')) Gn =
      Submodule.span (Algebra.adjoin k ((Y : Set L) ∪ Y')) Gn') :
    ∃ H Hi : L, H ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi ∧ H * Hi = 1 ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi') =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {Hi}) := by
  have hsp' : Submodule.span (Algebra.adjoin k ((Y' : Set L) ∪ Y)) Gn' =
      Submodule.span (Algebra.adjoin k ((Y' : Set L) ∪ Y)) Gn := by
    rw [Set.union_comm]; exact hsp.symm
  have hh : g0' * hi ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {εi}) :=
    _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_adjoin_normalizedBlowupChart hZ (by rw [hsp]; exact Submodule.subset_span hg0')
  have hh' : g0 * hi' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi' : Set L) ∪ {εi'}) :=
    _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_adjoin_normalizedBlowupChart hZ' (by rw [hsp']; exact Submodule.subset_span hg0)
  have hεN : ε ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart Y Gn hi hε
  obtain ⟨a, ha, m, hma⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_eq_mul_inv_pow_of_mem_adjoin (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi) hεN hεε hh
  have ea : a = (g0' * hi) * ε ^ m := by
    rw [hma, mul_assoc, ← mul_pow, mul_comm εi ε, hεε, one_pow, mul_one]
  have hhh : (g0' * hi) * (g0 * hi') = 1 := by
    calc (g0' * hi) * (g0 * hi') = (g0 * hi) * (g0' * hi') := by ring
      _ = 1 := by rw [hgi, hgi', one_mul]
  set Hi := εi ^ (m + 1) * (g0 * hi') with hHi
  have hHH : ε * a * Hi = 1 := by
    rw [ea, hHi]
    calc ε * ((g0' * hi) * ε ^ m) * (εi ^ (m + 1) * (g0 * hi')) =
        (ε * εi) ^ (m + 1) * ((g0' * hi) * (g0 * hi')) := by ring
      _ = 1 := by rw [hεε, one_pow, hhh, one_mul]
  have hεiaH : εi = a * Hi := by
    calc εi = εi * (ε * a * Hi) := by rw [hHH, mul_one]
      _ = (ε * εi) * (a * Hi) := by ring
      _ = a * Hi := by rw [hεε, one_mul]
  have hh'H : g0 * hi' = ε ^ (m + 1) * Hi := by
    rw [hHi]
    calc g0 * hi' = (ε * εi) ^ (m + 1) * (g0 * hi') := by rw [hεε, one_pow, one_mul]
      _ = _ := by ring
  refine ⟨ε * a, Hi, Subalgebra.mul_mem _ hεN ha, hHH, le_antisymm ?_ ?_⟩
  · set M2 := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {Hi})
    have hNM2 : ∀ x ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi, x ∈ M2 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hHiM2 : Hi ∈ M2 := Algebra.subset_adjoin (Or.inr rfl)
    have hεiM2 : εi ∈ M2 := by rw [hεiaH]; exact M2.mul_mem (hNM2 _ ha) hHiM2
    have hN2 : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ {εi}) ≤ M2 :=
      Algebra.adjoin_le (Set.union_subset hNM2 (Set.singleton_subset_iff.2 hεiM2))
    have hY'M2 : ∀ y ∈ Y', y ∈ M2 := by
      intro y hy
      have hy' : y ∈ Algebra.adjoin k ((Y : Set L) ∪ Y') := Algebra.subset_adjoin (Or.inr hy)
      rw [hZ] at hy'
      exact Algebra.adjoin_le (Set.union_subset (fun x hx => hNM2 x (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart Y Gn hi hx))
        (Set.singleton_subset_iff.2 hεiM2)) hy'
    have hN'M2 : _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi' ≤ M2 := by
      refine _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integralClosure_le_of_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_adjoin_inv (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_normalizedBlowupChart Y Gn hi) (Subalgebra.mul_mem _ hεN ha) hHH)
        (Algebra.adjoin_le ?_)
      refine Set.union_subset hY'M2 ?_
      rintro _ ⟨s, hs, rfl⟩
      have e : s * hi' = (s * hi) * (g0 * hi') := by
        calc s * hi' = s * hi' * (g0 * hi) := by rw [hgi, mul_one]
          _ = _ := by ring
      show s * hi' ∈ M2
      rw [e]
      refine M2.mul_mem (hN2 (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.mul_mem_adjoin_normalizedBlowupChart hZ (by rw [hsp]; exact Submodule.subset_span hs))) ?_
      rw [hh'H]
      exact M2.mul_mem (M2.pow_mem (hNM2 _ hεN) _) hHiM2
    exact Algebra.adjoin_le (Set.union_subset hNM2 (fun x hx => hN'M2 hx))
  · have hNM : ∀ x ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi,
        x ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi') :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hN'M : ∀ x ∈ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi',
        x ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi') :=
      fun x hx => Algebra.subset_adjoin (Or.inr hx)
    have hh'M : g0 * hi' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi') :=
      Algebra.adjoin_le (Set.union_subset hN'M (Set.singleton_subset_iff.2
        (hNM _ (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart Y Gn hi hεi')))) hh'
    have hHiM : Hi ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y Gn hi : Set L) ∪ _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.normalizedBlowupChart Y' Gn' hi') :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hN'M _ (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_normalizedBlowupChart Y' Gn' hi' hεi)) _) hh'M
    exact Algebra.adjoin_le (Set.union_subset hNM (Set.singleton_subset_iff.2 hHiM))

end

end

end Desingularization.FunctorialResolution.NormalizedChartPairs.AdmissibleElements
