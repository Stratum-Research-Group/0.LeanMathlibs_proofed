import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero {w : Desingularization.LogRegularModels.SeminormPoint k K} {S} (h : w.HasCenter S) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem toFun_le_of_mem_span {w : Desingularization.LogRegularModels.SeminormPoint k K} {S} (h : w.HasCenter S) {A : Set K} (hA : A ⊆ S) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ f ∈ A, w.v f ≤ t) : ∀ f ∈ span S A, f ∈ S ∧ w.v f ≤ t := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact ⟨hA hx, hv x hx⟩
  | zero => exact ⟨zero_mem _, by rw [toFun_zero h]; exact ht⟩
  | add x y _ _ a b => exact ⟨add_mem a.1 b.1, (w.add x (h.1 a.1) y (h.1 b.1)).trans (max_le a.2 b.2)⟩
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, ?_⟩
    show w.v ((r : K) * x) ≤ t
    rw [w.mul _ (h.1 r.2) _ (h.1 a.1)]
    have := (h.2 r r.2).1
    nlinarith [w.nonneg r, w.nonneg x, a.2]

theorem mem_of_mem_span_of_subset {S : Subalgebra k K} {A : Set K} (hA : A ⊆ S) : ∀ f ∈ span S A, f ∈ S := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hA hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem r.2 a

theorem dominates_of_hasCenter_of_le {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S} (hR : w.HasCenter R) (hS : w.HasCenter S) (h : R ≤ S) : Desingularization.LogRegularModels.Dominates S R :=
  ⟨h, fun f hf => ⟨h hf.1, (hS.2 f (h hf.1)).2.1 ((hR.2 f hf.1).2.2 hf.2)⟩⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S} (hS : w.HasCenter S) (h : Desingularization.LogRegularModels.Dominates S R) : w.HasCenter R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  exact ⟨fun a b => a ⟨h.1 hf, b.2.1, h.1 b.2.2⟩, fun a => (h.2 ⟨hf, a⟩).2⟩

theorem span_coe_span_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) :
    span S ((span R A : Submodule R K) : Set K) = span S A := by
  apply le_antisymm _ (span_mono subset_span)
  rw [span_le]
  intro x hx
  induction hx using span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact smul_mem (span S A) ⟨r, h r.2⟩ a

theorem span_mulIdeal {R S : Subalgebra k K} (h : R ≤ S) (I J : Desingularization.LogRegularModels.IdealSheaf k K) :
    span S (mulIdeal I J R) = span S (I R) * span S (J R) := by
  rw [span_mul_span]
  refine (span_coe_span_of_le h _).trans (congrArg _ ?_)
  ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem span_addIdeal {R S : Subalgebra k K} (h : R ≤ S) (I J : Desingularization.LogRegularModels.IdealSheaf k K) :
    span S (addIdeal I J R) = span S (I R) ⊔ span S (J R) := by
  rw [← span_union]; exact span_coe_span_of_le h _

theorem span_powIdeal {R S : Subalgebra k K} (h : R ≤ S) (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) :
    span S (powIdeal I n R) = span S (I R) ^ n := by
  unfold powIdeal
  rw [span_pow, span_pow]; exact span_coe_span_of_le h _

theorem eq_span_singleton_of_toFun_le {w : Desingularization.LogRegularModels.SeminormPoint k K} {S} (h : w.HasCenter S) {N : Submodule S K} {g f : K} (hN : N = span S {g})
    (hg : g ∈ S) (hf : f ∈ N) (hp : 0 < w.v f) (hm : w.v g ≤ w.v f) : N = span S {f} := by
  subst hN
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 hf
  have e : w.v (s • g) = w.v s * w.v g := w.mul _ (h.1 s.2) _ (h.1 hg)
  rw [e] at hp hm
  have hg0 : 0 < w.v g := by
    rcases (w.nonneg g).lt_or_eq with a | a
    · exact a
    · rw [← a] at hp; simp at hp
  have hu : Desingularization.LogRegularModels.IsUnitIn S s := by
    by_contra hn
    have := (h.2 s s.2).2.2 hn
    nlinarith
  apply le_antisymm _ ((span_singleton_le_iff_mem _ _).2 hf)
  rw [span_singleton_le_iff_mem, mem_span_singleton]
  refine ⟨⟨_, hu.2.2⟩, ?_⟩
  show (s : K)⁻¹ * ((s : K) * g) = g
  rw [inv_mul_cancel_left₀ hu.2.1]

theorem le_localizationAt (A : Subalgebra k K) (p) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_normalizedBlowup_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R R' S : Subalgebra k K}
    (hu : ∀ R₁ ∈ W, w.HasCenter R₁ → R₁ = R) (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) (c' : w.HasCenter R') (cS : w.HasCenter S) (hRS : R ≤ S)
    (hn : ∀ x : K, IsIntegral S x → x ∈ S) (hJ : J R ⊆ R) {f : K} (hf : f ∈ J R) (hp : 0 < w.v f)
    {g : K} (hg : span S (J R) = span S {g}) : R' ≤ S := by
  obtain ⟨R₁, h1, j, hj, hj0, A, rfl, ⟨p, hp', rfl⟩, hd⟩ := hR'
  obtain rfl := hu R₁ h1 (hasCenter_of_dominates c' hd)
  let A₀ := Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' J R₁)
  have hA0 : A₀ ≤ Desingularization.LogRegularModels.normalization A₀ := fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := A₀) (x := ⟨x, hx⟩))
  have hmax : ∀ x ∈ J R₁, w.v x ≤ w.v j := fun x hx => by
    have m : x / j ∈ Desingularization.LogRegularModels.localizationAt _ p := le_localizationAt _ p (hA0 (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
    have e := w.mul _ (c'.1 m) _ (cS.1 (hRS (hJ hj)))
    rw [div_mul_cancel₀ _ hj0] at e
    have := (c'.2 _ m).1
    nlinarith [w.nonneg j]
  have hgm : g ∈ span S (J R₁) := hg ▸ mem_span_singleton_self g
  have hv := toFun_le_of_mem_span cS (fun x hx => hRS (hJ hx)) (w.nonneg j) hmax g hgm
  have e := eq_span_singleton_of_toFun_le cS hg hv.1 (subset_span hj) (hp.trans_le (hmax f hf)) hv.2
  have a0 : A₀ ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hRS hx
    · obtain ⟨s, hs⟩ := mem_span_singleton.1 (e ▸ subset_span hy : y ∈ span S {j})
      have : y / j = s := by rw [← hs]; exact mul_div_cancel_right₀ _ hj0
      show y / j ∈ S
      rw [this]; exact s.2
  have a1 : Desingularization.LogRegularModels.normalization A₀ ≤ S := by
    refine Algebra.adjoin_le fun x hx => hn x ?_
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl) hx
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact a1 hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)
    have u : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt _ p) (b : K) := ⟨le_localizationAt _ p b.2, hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    have : ¬ w.v b < 1 := fun h => (c'.2 _ u.1).2.1 h u
    by_contra hx
    exact this ((cS.2 _ (a1 b.2)).2.2 fun h => hx h.2.2)

def IsMonomialSubmodule (π : Desingularization.LogRegularModels.IdealSheaf k K) (S : Subalgebra k K) (N : Submodule S K) : Prop := ∃ T ⊆ Desingularization.LogRegularModels.monomials π S, N = span S T
def IsPrincipalSubmodule (S : Subalgebra k K) (N : Submodule S K) : Prop := ∃ g, N = span S {g}

theorem IsPrincipalSubmodule.mul {S : Subalgebra k K} {N N' : Submodule S K} (h : IsPrincipalSubmodule S N) (h' : IsPrincipalSubmodule S N') : IsPrincipalSubmodule S (N * N') := by
  obtain ⟨g, rfl⟩ := h; obtain ⟨g', rfl⟩ := h'
  exact ⟨g * g', by rw [span_mul_span, Set.singleton_mul_singleton]⟩
theorem IsPrincipalSubmodule.pow {S : Subalgebra k K} {N : Submodule S K} (h : IsPrincipalSubmodule S N) (n : ℕ) : IsPrincipalSubmodule S (N ^ n) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g ^ n, by rw [span_pow, Set.singleton_pow]⟩
theorem IsMonomialSubmodule.sup {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} {N N' : Submodule S K} (h : IsMonomialSubmodule π S N) (h' : IsMonomialSubmodule π S N') :
    IsMonomialSubmodule π S (N ⊔ N') := by
  obtain ⟨T, a, rfl⟩ := h; obtain ⟨T', a', rfl⟩ := h'
  exact ⟨T ∪ T', Set.union_subset a a', (span_union _ _).symm⟩
theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} {a b : K} (ha : a ∈ Desingularization.LogRegularModels.monomials π S) (hb : b ∈ Desingularization.LogRegularModels.monomials π S) :
    a * b ∈ Desingularization.LogRegularModels.monomials π S := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨h, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, m, hm⟩ := hb.2.2 hf
  refine ⟨h, n + m, ?_⟩
  have := mul_mem_mul (M := span S {a}) (N := span S {b}) hn hm
  rw [span_mul_span, Set.singleton_mul_singleton, ← pow_add] at this
  exact this
theorem IsMonomialSubmodule.mul {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} {N N' : Submodule S K} (h : IsMonomialSubmodule π S N) (h' : IsMonomialSubmodule π S N') :
    IsMonomialSubmodule π S (N * N') := by
  obtain ⟨T, a, rfl⟩ := h; obtain ⟨T', a', rfl⟩ := h'
  refine ⟨T * T', ?_, span_mul_span _ _ _⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_monomials (a hx) (a' hy)
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
