import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PolynomialQuotientRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence
open Polynomial

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

def adjoinSingleton (D : Subalgebra k K) (y : K) : Subalgebra k K := Algebra.adjoin k ((D : Set K) ∪ {y})

theorem le_adjoinSingleton (D : Subalgebra k K) (y : K) : D ≤ adjoinSingleton D y := fun _ h => Algebra.subset_adjoin (Or.inl h)

theorem mem_adjoinSingleton (D : Subalgebra k K) (y : K) : y ∈ adjoinSingleton D y := Algebra.subset_adjoin (Or.inr rfl)

theorem eval₂RingHom_adjoinSingleton_surjective (D : Subalgebra k K) (y : K) :
    Function.Surjective (eval₂RingHom (Subalgebra.inclusion (le_adjoinSingleton D y)).toRingHom (⟨y, mem_adjoinSingleton D y⟩ : adjoinSingleton D y)) := by
  rintro ⟨z, hz⟩
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with hw | hw
    · exact ⟨C ⟨w, hw⟩, by rw [coe_eval₂RingHom, eval₂_C]; rfl⟩
    · rw [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨X, by rw [coe_eval₂RingHom, eval₂_X]⟩
  | algebraMap r => exact ⟨C (algebraMap k D r), by rw [coe_eval₂RingHom, eval₂_C]; rfl⟩
  | add w w' hw hw' ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨f + g, by rw [map_add, hf, hg]; rfl⟩
  | mul w w' hw hw' ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨f * g, by rw [map_mul, hf, hg]; rfl⟩

def affineBlowupTower (A : Subalgebra k K) (x : K) (g : ℕ → K) : ℕ → Subalgebra k K
  | 0 => A
  | n + 1 => adjoinSingleton (affineBlowupTower A x g n) (g n / x)

theorem le_affineBlowupTower (A : Subalgebra k K) (x : K) (g : ℕ → K) : ∀ n, A ≤ affineBlowupTower A x g n
  | 0 => le_rfl
  | n + 1 => le_trans (le_affineBlowupTower A x g n) (le_adjoinSingleton _ _)

theorem affineBlowupTower_mono (A : Subalgebra k K) (x : K) (g : ℕ → K) {n m : ℕ} (h : n ≤ m) : affineBlowupTower A x g n ≤ affineBlowupTower A x g m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_adjoinSingleton _ _)

theorem div_mem_affineBlowupTower (A : Subalgebra k K) (x : K) (g : ℕ → K) {i n : ℕ} (h : i < n) : g i / x ∈ affineBlowupTower A x g n :=
  affineBlowupTower_mono A x g h (mem_adjoinSingleton _ _)

def prefixIdeal (A : Subalgebra k K) (x : A) (g : ℕ → A) (n : ℕ) : Ideal A := Ideal.span (insert x (g '' Set.Iio n))

def toAffineBlowupTower (A : Subalgebra k K) (x : A) (g : ℕ → A) (n : ℕ) : A →+* affineBlowupTower A x (fun i => (g i : K)) n :=
  (Subalgebra.inclusion (le_affineBlowupTower A x (fun i => (g i : K)) n)).toRingHom

def IsRegularSequence (A : Subalgebra k K) (x : A) (g : ℕ → A) (r : ℕ) : Prop :=
  (x : K) ≠ 0 ∧ ∀ n < r, ∀ c : A, g n * c ∈ prefixIdeal A x g n → c ∈ prefixIdeal A x g n

theorem prefixIdeal_map_toAffineBlowupTower (A : Subalgebra k K) (x : A) (g : ℕ → A) (hx : (x : K) ≠ 0) (n : ℕ) :
    (prefixIdeal A x g n).map (toAffineBlowupTower A x g n) = Ideal.span {toAffineBlowupTower A x g n x} := by
  apply le_antisymm
  · rw [prefixIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact Ideal.subset_span rfl
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      refine ⟨⟨(g i : K) / x, div_mem_affineBlowupTower A _ _ hi⟩, Subtype.ext ?_⟩
      show (g i : K) / x * x = g i
      exact div_mul_cancel₀ _ hx
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))

theorem inclusion_comp_toAffineBlowupTower (A : Subalgebra k K) (x : A) (g : ℕ → A) (n : ℕ) :
    ((Subalgebra.inclusion (le_adjoinSingleton (affineBlowupTower A x (fun i => (g i : K)) n) ((g n : K) / x))).toRingHom).comp (toAffineBlowupTower A x g n) =
      toAffineBlowupTower A x g (n + 1) := RingHom.ext fun _ => Subtype.ext rfl

theorem nonZeroDivisor_and_isRegularRing_quotient_affineBlowupTower (A : Subalgebra k K) (x : A) (g : ℕ → A) (r : ℕ) (hr : IsRegularSequence A x g r) :
    ∀ n ≤ r, ∀ J : Ideal A, prefixIdeal A x g n ≤ J →
      (∀ h : A, (∀ c, h * c ∈ J → c ∈ J) → ∀ z, toAffineBlowupTower A x g n h * z ∈ J.map (toAffineBlowupTower A x g n) → z ∈ J.map (toAffineBlowupTower A x g n)) ∧
      (IsRegularRing (A ⧸ J) → IsRegularRing (affineBlowupTower A x (fun i => (g i : K)) n ⧸ J.map (toAffineBlowupTower A x g n))) := by
  intro n
  induction n with
  | zero =>
    intro _ J _
    have hbij : Function.Bijective (toAffineBlowupTower A x g 0) :=
      ⟨fun a b h => Subtype.ext (congrArg Subtype.val h), fun z => ⟨⟨z.1, z.2⟩, rfl⟩⟩
    have hcm : (J.map (toAffineBlowupTower A x g 0)).comap (toAffineBlowupTower A x g 0) = J := Ideal.comap_map_of_bijective _ hbij
    constructor
    · intro h hh z hz
      obtain ⟨c, rfl⟩ := hbij.2 z
      rw [← map_mul, ← Ideal.mem_comap, hcm] at hz
      rw [← Ideal.mem_comap, hcm]
      exact hh c hz
    · intro hreg
      exact IsRegularRing.of_ringEquiv (Ideal.quotientEquiv J _ (RingEquiv.ofBijective _ hbij) rfl)
  | succ n ih =>
    intro hn J hJ
    have hx0 := hr.1
    have hι : Function.Injective
        (Subalgebra.inclusion (le_adjoinSingleton (affineBlowupTower A x (fun i => (g i : K)) n) ((g n : K) / x))).toRingHom :=
      Subalgebra.inclusion_injective _
    have hxy : (Subalgebra.inclusion (le_adjoinSingleton (affineBlowupTower A x (fun i => (g i : K)) n) ((g n : K) / x))).toRingHom
        (toAffineBlowupTower A x g n x) * ⟨(g n : K) / x, mem_adjoinSingleton _ _⟩ =
        (Subalgebra.inclusion (le_adjoinSingleton (affineBlowupTower A x (fun i => (g i : K)) n) ((g n : K) / x))).toRingHom
        (toAffineBlowupTower A x g n (g n)) := Subtype.ext (by show (x : K) * ((g n : K) / x) = g n; exact mul_div_cancel₀ _ hx0)
    have hInJ : prefixIdeal A x g n ≤ J :=
      le_trans (Ideal.span_mono (Set.insert_subset_insert (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ n))))) hJ
    have hI1 := ih (by omega) (prefixIdeal A x g n) le_rfl
    have hb : ∀ c, toAffineBlowupTower A x g n x ∣ toAffineBlowupTower A x g n (g n) * c → toAffineBlowupTower A x g n x ∣ c := by
      intro c hc
      have h1 : toAffineBlowupTower A x g n (g n) * c ∈ (prefixIdeal A x g n).map (toAffineBlowupTower A x g n) := by
        rw [prefixIdeal_map_toAffineBlowupTower A x g hx0]
        exact Ideal.mem_span_singleton.2 hc
      have h2 := hI1.1 (g n) (hr.2 n (by omega)) c h1
      rw [prefixIdeal_map_toAffineBlowupTower A x g hx0] at h2
      exact Ideal.mem_span_singleton.1 h2
    have hxJ : toAffineBlowupTower A x g n x ∈ J.map (toAffineBlowupTower A x g n) :=
      Ideal.mem_map_of_mem _ (hJ (Ideal.subset_span (Set.mem_insert _ _)))
    have hbJ : toAffineBlowupTower A x g n (g n) ∈ J.map (toAffineBlowupTower A x g n) :=
      Ideal.mem_map_of_mem _ (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨n, Nat.lt_succ_self n, rfl⟩)))
    have hmap : (J.map (toAffineBlowupTower A x g n)).map
        (Subalgebra.inclusion (le_adjoinSingleton (affineBlowupTower A x (fun i => (g i : K)) n) ((g n : K) / x))).toRingHom =
        J.map (toAffineBlowupTower A x g (n + 1)) := by
      rw [Ideal.map_map]
      exact congrArg (Ideal.map · J) (inclusion_comp_toAffineBlowupTower A x g n)
    have hJn := ih (by omega) J hInJ
    constructor
    · intro h hh z hz
      have := mem_map_of_mul_mem_map _ _ _ _ hι hxy hb (eval₂RingHom_adjoinSingleton_surjective _ _) (J.map (toAffineBlowupTower A x g n)) hxJ hbJ (toAffineBlowupTower A x g n h) (hJn.1 h hh)
      rw [hmap] at this
      exact this z hz
    · intro hreg
      have := hJn.2 hreg
      have := isRegularRing_quotient_map _ _ _ _ hι hxy hb (eval₂RingHom_adjoinSingleton_surjective _ _) (J.map (toAffineBlowupTower A x g n)) hxJ hbJ
      rw [hmap] at this
      exact this

theorem isRegularRing_affineBlowupTower_quotient_span (A : Subalgebra k K) (x : A) (g : ℕ → A) (r : ℕ) (hr : IsRegularSequence A x g r)
    (hreg : IsRegularRing (A ⧸ prefixIdeal A x g r)) :
    IsRegularRing (affineBlowupTower A x (fun i => (g i : K)) r ⧸ Ideal.span {toAffineBlowupTower A x g r x}) := by
  have := (nonZeroDivisor_and_isRegularRing_quotient_affineBlowupTower A x g r hr r le_rfl _ le_rfl).2 hreg
  rwa [prefixIdeal_map_toAffineBlowupTower A x g hr.1] at this

theorem affineBlowupTower_eq_adjoin (A : Subalgebra k K) (x : K) (g : ℕ → K) (n : ℕ) :
    affineBlowupTower A x g n = Algebra.adjoin k ((A : Set K) ∪ (fun i => g i / x) '' Set.Iio n) := by
  induction n with
  | zero =>
    show A = _
    rw [show (fun i => g i / x) '' Set.Iio 0 = ∅ by simp, Set.union_empty, Algebra.adjoin_eq]
  | succ n ih =>
    apply le_antisymm
    · show adjoinSingleton _ _ ≤ _
      refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · rw [ih] at hz
        exact Algebra.adjoin_mono
          (Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ n)))) hz
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Algebra.subset_adjoin (Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨i, hi, rfl⟩)
      · exact le_affineBlowupTower A x g (n + 1) hz
      · exact div_mem_affineBlowupTower A x g hi

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence
