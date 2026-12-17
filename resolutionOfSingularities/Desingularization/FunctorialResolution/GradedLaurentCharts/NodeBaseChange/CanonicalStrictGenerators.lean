import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictGenerators
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.zero_mem_strictTransformSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} :
    (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G := ⟨X.zero_mem, 0, 0, Submodule.zero_mem _, by rw [zero_mul]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.add_mem_strictTransformSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hf : single μ a ∈ X)
    {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) : x + y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G := by
  obtain ⟨hxX, N1, y1, h1, e1⟩ := hx
  obtain ⟨hyX, N2, y2, h2, e2⟩ := hy
  refine ⟨X.add_mem hxX hyX, N1 + N2, single μ a ^ N2 * y1 + single μ a ^ N1 * y2, ?_, ?_⟩
  · have m1 := Submodule.smul_mem _ (⟨_, X.pow_mem hf N2⟩ : X) h1
    have m2 := Submodule.smul_mem _ (⟨_, X.pow_mem hf N1⟩ : X) h2
    rw [Subalgebra.smul_def, smul_eq_mul] at m1 m2
    exact Submodule.add_mem _ m1 m2
  · rw [← e1, ← e2, pow_add]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_strictTransformSet_of_mem_idealOfSet {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hf : single μ a ∈ X) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ X) (h : (⟨x, hx⟩ : X) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G := by
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet hf G _ h
  exact ⟨hx, N, _, hN, rfl⟩

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coordinateMultiplesIdeal (D : Fin r) (O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Ideal O :=
  Ideal.span {w : O | ∃ h ∈ O, (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_eq_coordinate_mul_of_mem {D : Fin r} {O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {w : O} (hw : w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coordinateMultiplesIdeal D O) :
    ∃ h ∈ O, (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, O.zero_mem, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨h1, m1, e1⟩ := h1; obtain ⟨h2, m2, e2⟩ := h2
    exact ⟨h1 + h2, O.add_mem m1 m2, by rw [Subalgebra.coe_add, e1, e2, mul_add]⟩
  | smul c x _ h =>
    obtain ⟨h, m, e⟩ := h
    exact ⟨c * h, O.mul_mem c.2 m, by rw [smul_eq_mul, Subalgebra.coe_mul, e]; ring⟩

section

variable {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ a : K} {nπ μ : Fin r → ℤ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  (fun y : R => (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.piInverted_mul_contains (hR : R ≤ X) (hcπ : cπ ≠ 0) (ha : a ≠ 0) (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R) :
    R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) ∧ X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := by
  have hXO : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  have hi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cπ * a) (nπ + μ) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted
  have hia : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul hcπ a μ nπ, mul_comm a cπ, add_comm μ nπ]
    exact Subalgebra.mul_mem _ (hXO (hR hπR)) hi
  have hiπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul ha cπ nπ μ]
    exact Subalgebra.mul_mem _ (hXO (hR hfR)) hi
  refine ⟨fun _ hx => hXO (hR hx), hXO, hia, ?_⟩
  exact Algebra.adjoin_le (Set.union_subset (fun _ hx => hXO (hR hx)) (Set.singleton_subset_iff.2 hiπ))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_pow_eq_coordinate_mul_of_mem_strictTransform (hR : R ≤ X) (hcπ : cπ ≠ 0) (ha : a ≠ 0) (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R)
    (D : Fin r) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet D R cπ nπ)) :
    ∃ M : ℕ, 0 < M ∧ ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ), x ^ M = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h := by
  obtain ⟨hRO, hXO, hia, hoff⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.piInverted_mul_contains hR hcπ ha hπR hfR
  generalize _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) = O at hRO hXO hia hoff ⊢
  have hrad : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ, (⟨z, hRO z.2⟩ : O) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coordinateMultiplesIdeal D O).radical := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨N, h, hh, he, -⟩ := hg
      exact ⟨N, Ideal.subset_span ⟨h, hoff hh, by rw [SubmonoidClass.coe_pow]; exact he⟩⟩
    | zero =>
      have e : (⟨((0 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hRO (0 : R).2⟩ : O) = 0 := Subtype.ext (by simp)
      rw [e]; exact Ideal.zero_mem _
    | add x y _ _ h1 h2 =>
      have e : (⟨((x + y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hRO (x + y).2⟩ : O) = ⟨x, hRO x.2⟩ + ⟨y, hRO y.2⟩ := Subtype.ext (by simp)
      rw [e]; exact Ideal.add_mem _ h1 h2
    | smul c x _ h =>
      have e : (⟨((c • x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hRO (c • x).2⟩ : O) = ⟨c, hRO c.2⟩ * ⟨x, hRO x.2⟩ := Subtype.ext (by simp)
      rw [e]; exact Ideal.mul_mem_left _ _ h
  obtain ⟨hxX, N, y, hy, he⟩ := hx
  have hyrad : ∃ hyO : y ∈ O, (⟨y, hyO⟩ : O) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coordinateMultiplesIdeal D O).radical := by
    clear he
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨z, hz0⟩, hz, rfl⟩ := hw.1
      exact ⟨hRO hz0, hrad ⟨z, hz0⟩ hz⟩
    | zero =>
      refine ⟨O.zero_mem, ?_⟩
      have e : (⟨0, O.zero_mem⟩ : O) = 0 := rfl
      rw [e]; exact Ideal.zero_mem _
    | add x y _ _ h1 h2 =>
      obtain ⟨m1, r1⟩ := h1; obtain ⟨m2, r2⟩ := h2
      refine ⟨O.add_mem m1 m2, ?_⟩
      have e : (⟨x + y, O.add_mem m1 m2⟩ : O) = ⟨x, m1⟩ + ⟨y, m2⟩ := rfl
      rw [e]; exact Ideal.add_mem _ r1 r2
    | smul c x _ h =>
      obtain ⟨m, rr⟩ := h
      have hm : c • x ∈ O := by rw [Subalgebra.smul_def, smul_eq_mul]; exact O.mul_mem (hXO c.2) m
      refine ⟨hm, ?_⟩
      have e : (⟨c • x, hm⟩ : O) = ⟨c, hXO c.2⟩ * ⟨x, m⟩ := Subtype.ext (by simp [Subalgebra.smul_def])
      rw [e]; exact Ideal.mul_mem_left _ _ rr
  obtain ⟨hyO, hyr⟩ := hyrad
  have hxr : (⟨x, hXO hxX⟩ : O) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coordinateMultiplesIdeal D O).radical := by
    have e : (⟨x, hXO hxX⟩ : O) = ⟨y, hyO⟩ * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ, hia⟩ ^ N := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      rw [← he, mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a μ ha, one_pow, mul_one]
    rw [e]; exact Ideal.mul_mem_right _ _ hyr
  obtain ⟨n, hn⟩ := hxr
  by_cases h0 : n = 0
  · subst h0
    rw [pow_zero] at hn
    have h1 := Ideal.mul_mem_left _ (⟨x, hXO hxX⟩ : O) hn
    rw [mul_one] at h1
    obtain ⟨h, hh, e⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_eq_coordinate_mul_of_mem h1
    exact ⟨1, one_pos, h, hh, by rw [pow_one]; exact e⟩
  · obtain ⟨h, hh, e⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_eq_coordinate_mul_of_mem hn
    exact ⟨n, Nat.pos_of_ne_zero h0, h, hh, by rw [← e, SubmonoidClass.coe_pow]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_strictTransformSet_of_pow_eq (hR : R ≤ X) (hXl : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R a μ) (hcπ : cπ ≠ 0) (ha : a ≠ 0)
    (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R) (D : Fin r) {g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hgX : g ∈ X) {N : ℕ} {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hh : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ)) (he : g ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h) (hN : 0 < N) :
    g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet D R cπ nπ) := by
  have hpf : (single (nπ + μ) (cπ * a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single nπ cπ * single μ a := by rw [single_mul_single]
  have hπfR : (single (nπ + μ) (cπ * a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by rw [hpf]; exact R.mul_mem hπR hfR
  have hOL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R (cπ * a) (nπ + μ) := by
    have hi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cπ * a) (nπ + μ) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R (cπ * a) (nπ + μ) := Algebra.subset_adjoin (Or.inr rfl)
    have hXL : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R (cπ * a) (nπ + μ) := by
      refine le_trans hXl (Algebra.adjoin_le (Set.union_subset (fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx) ?_))
      refine Set.singleton_subset_iff.2 ?_
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul hcπ a μ nπ, mul_comm a cπ, add_comm μ nπ]
      exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hπR) hi
    exact Algebra.adjoin_le (Set.union_subset hXL (Set.singleton_subset_iff.2 hi))
  obtain ⟨n0, hn0⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem ha hfR (hXl hgX)
  obtain ⟨m0, hm0⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem (mul_ne_zero hcπ ha) hπfR (hOL hh)
  set M := n0 + m0
  have hgM : g * single μ a ^ M ∈ R := hn0 M (by omega)
  have hMN : m0 ≤ M * N := le_trans (Nat.le_add_left m0 n0) (Nat.le_mul_of_pos_right M hN)
  have hhM := hm0 (M * N) hMN
  have hiπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted
  have hgen : (⟨g * single μ a ^ M, hgM⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := by
    refine Ideal.subset_span ⟨N, h * single (nπ + μ) (cπ * a) ^ (M * N) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ (M * N),
      Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hhM) (Subalgebra.pow_mem _ hiπ _), ?_, hN⟩
    have E : (single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (M * N) = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ nπ hcπ, one_pow]
    show (g * single μ a ^ M) ^ N = _
    rw [hpf]
    linear_combination (single μ a ^ (M * N)) * he - (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h * single μ a ^ (M * N)) * E
  exact ⟨hgX, M, _, Submodule.subset_span ⟨⟨⟨_, hgM⟩, hgen, rfl⟩, hR hgM⟩, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_divisorIdeal_iff_mem_strictTransformSet (hR : R ≤ X) (hXl : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R a μ) (hcπ : cπ ≠ 0) (ha : a ≠ 0)
    (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R) (D : Fin r) (x : X) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D X (cπ * a) (nπ + μ) ↔ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet D R cπ nπ) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨N, h, hh, he, hN⟩ := hg
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_strictTransformSet_of_pow_eq hR hXl hcπ ha hπR hfR D g.2 hh he hN
    | zero => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.zero_mem_strictTransformSet
    | add x y _ _ h1 h2 => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.add_mem_strictTransformSet (hR hfR) h1 h2
    | smul c x _ h => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_strictTransformSet c.2 h
  · intro hx
    obtain ⟨M, hM, h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_pow_eq_coordinate_mul_of_mem_strictTransform hR hcπ ha hπR hfR D hx
    exact Ideal.subset_span ⟨M, h, hh, he, hM⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorContraction_eq_contraction (hR : R ≤ X) (hXl : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R a μ) (hcπ : cπ ≠ 0) (ha : a ≠ 0)
    (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D X (cπ * a) (nπ + μ) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet D R cπ nπ)) := by
  ext x
  constructor
  · rintro ⟨h0, hxX, hxI⟩
    exact ⟨h0, hxX, Ideal.subset_span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_divisorIdeal_iff_mem_strictTransformSet hR hXl hcπ ha hπR hfR D ⟨x, hxX⟩).1 hxI)⟩
  · rintro ⟨h0, hxX, hxS⟩
    exact ⟨h0, hxX, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_divisorIdeal_iff_mem_strictTransformSet hR hXl hcπ ha hπR hfR D ⟨x, hxX⟩).2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_strictTransformSet_of_mem_idealOfSet (hR hfR) hxX hxS)⟩

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictGenerators
