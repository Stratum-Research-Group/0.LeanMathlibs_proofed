import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open DirectSum

structure HomogeneousComponents {R : Type*} [CommRing R] {l : ℕ} (𝒜 : (Fin l → ℤ) → AddSubgroup R) where
  cp : (Fin l → ℤ) → R → R
  mem : ∀ d x, cp d x ∈ 𝒜 d
  sub : ∀ d x y, cp d (x - y) = cp d x - cp d y
  mul : ∀ c d P x, P ∈ 𝒜 c → cp (c + d) (P * x) = P * cp d x
  same : ∀ d x, x ∈ 𝒜 d → cp d x = x

section
variable {R : Type*} [CommRing R] {l : ℕ} {I : Ideal R} (𝒢 : GradedModPowers R I l) [hc : IsAdicComplete I R]
include hc

theorem eq_of_forall_mk_pow_eq {a b : R} (h : ∀ M, Ideal.Quotient.mk (I ^ M) a = Ideal.Quotient.mk (I ^ M) b) : a = b :=
  sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff I R) _ fun M => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]; exact h M)

def pieceModPow (M : ℕ) : (Fin l → ℤ) → AddSubgroup (R ⧸ I ^ M) := fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (I ^ M)).toAddMonoidHom
noncomputable instance instGradedRingPieceModPow (M : ℕ) :
    GradedRing (pieceModPow 𝒢 M) := 𝒢.graded M
omit hc in
theorem mk_mem_pieceModPow (M : ℕ) {d} {x : R} (h : x ∈ 𝒢.𝒜 d) : Ideal.Quotient.mk (I ^ M) x ∈ pieceModPow 𝒢 M d := ⟨x, h, rfl⟩

omit hc in
theorem gradedMonoid_homogeneous : SetLike.GradedMonoid 𝒢.𝒜 where
  one_mem := 𝒢.closed _ _ fun M => by
    obtain ⟨s, hs, h⟩ := (show (1 : R ⧸ I ^ M) ∈ pieceModPow 𝒢 M 0 from SetLike.GradedOne.one_mem)
    exact ⟨s, hs, Ideal.Quotient.eq.1 (by simpa using h.symm)⟩
  mul_mem := fun c d x y hx hy => 𝒢.closed _ _ fun M => by
    obtain ⟨s, hs, h⟩ := SetLike.GradedMul.mul_mem
      (A := pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M hx) (mk_mem_pieceModPow 𝒢 M hy)
    exact ⟨s, hs, Ideal.Quotient.eq.1 (by simpa using h.symm)⟩

noncomputable def componentModPow (M : ℕ) (d : Fin l → ℤ) (x : R ⧸ I ^ M) : R ⧸ I ^ M :=
  (decompose (pieceModPow 𝒢 M) x d : R ⧸ I ^ M)

omit hc in
theorem factorPow_componentModPow {m M : ℕ} (h : m ≤ M) (d : Fin l → ℤ) (x : R ⧸ I ^ M) :
    Ideal.Quotient.factorPow I h (componentModPow 𝒢 M d x) = componentModPow 𝒢 m d (Ideal.Quotient.factorPow I h x) := by
  unfold componentModPow
  refine DirectSum.Decomposition.inductionOn (pieceModPow 𝒢 M)
    (motive := fun x => Ideal.Quotient.factorPow I h (decompose
      (pieceModPow 𝒢 M) x d : R ⧸ I ^ M) =
      (decompose (pieceModPow 𝒢 m)
        (Ideal.Quotient.factorPow I h x) d : R ⧸ I ^ m)) (by simp) ?_ ?_ x
  · rintro i ⟨_, y, hy, rfl⟩
    change Ideal.Quotient.factorPow I h (decompose (pieceModPow 𝒢 M) (Ideal.Quotient.mk _ y) d : R ⧸ I ^ M) =
      (decompose (pieceModPow 𝒢 m) (Ideal.Quotient.mk _ y) d : R ⧸ I ^ m)
    by_cases e : i = d
    · subst e
      rw [decompose_of_mem_same (pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M hy), decompose_of_mem_same (pieceModPow 𝒢 m) (mk_mem_pieceModPow 𝒢 m hy)]; rfl
    · rw [decompose_of_mem_ne (pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M hy) e, decompose_of_mem_ne (pieceModPow 𝒢 m) (mk_mem_pieceModPow 𝒢 m hy) e, map_zero]
  · intro a b h1 h2
    simp only [map_add, decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, h1, h2]

theorem exists_mem_homogeneous_mk_eq_componentModPow (d : Fin l → ℤ) (x : R) : ∃ c ∈ 𝒢.𝒜 d, ∀ M,
    Ideal.Quotient.mk (I ^ M) c = componentModPow 𝒢 M d (Ideal.Quotient.mk _ x) := by
  have h : ∀ M, ∃ f ∈ 𝒢.𝒜 d, Ideal.Quotient.mk (I ^ M) f = componentModPow 𝒢 M d (Ideal.Quotient.mk _ x) := fun M => (decompose (pieceModPow 𝒢 M) (Ideal.Quotient.mk _ x) d).2
  choose f hf1 hf2 using h
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f := f) fun {m M} hle => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hf2]
    have := factorPow_componentModPow 𝒢 hle d (Ideal.Quotient.mk _ x)
    rw [← hf2] at this
    exact this.symm
  have hL' : ∀ M, L - f M ∈ I ^ M := fun M => by
    have := (hL M).symm
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  exact ⟨L, 𝒢.closed _ _ fun M => ⟨f M, hf1 M, hL' M⟩, fun M => (Ideal.Quotient.eq.2 (hL' M)).trans (hf2 M)⟩

theorem nonempty_homogeneousComponents : Nonempty (HomogeneousComponents 𝒢.𝒜) := by
  choose cp h1 h2 using exists_mem_homogeneous_mk_eq_componentModPow 𝒢
  refine ⟨⟨cp, h1, fun d x y => eq_of_forall_mk_pow_eq (I := I) fun M => ?_, fun c d P x hP => eq_of_forall_mk_pow_eq (I := I) fun M => ?_,
    fun d x hx => eq_of_forall_mk_pow_eq (I := I) fun M => ?_⟩⟩
  · rw [map_sub, h2, h2, h2, map_sub]; unfold componentModPow; rw [decompose_sub]; rfl
  · rw [map_mul, h2, h2, map_mul]; unfold componentModPow
    exact coe_decompose_mul_add_of_left_mem (pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M hP)
  · rw [h2]; unfold componentModPow
    exact decompose_of_mem_same (pieceModPow 𝒢 M) (mk_mem_pieceModPow 𝒢 M hx)
end

theorem HomogeneousComponents.component_mem_span_of_forall_mem_zero {R : Type*} [CommRing R] {l : ℕ} {𝒜 : (Fin l → ℤ) → AddSubgroup R} (K : HomogeneousComponents 𝒜) {S : Set R}
    (hS : ∀ y ∈ S, y ∈ 𝒜 0) {x : R} (hx : x ∈ Ideal.span S) (d : Fin l → ℤ) : K.cp d x ∈ Ideal.span S := by
  have h0 : K.cp d 0 = 0 := by simpa using K.sub d 0 0
  have key : ∀ x ∈ Ideal.span S, ∀ a, K.cp d (a * x) ∈ Ideal.span S := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro a
      have := K.mul 0 d y a (hS y hy)
      rw [zero_add] at this
      rw [mul_comm, this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span hy)
    | zero => intro a; rw [mul_zero, h0]; exact zero_mem _
    | add y z _ _ hy hz =>
      intro a
      rw [show a * (y + z) = a * y - (-a) * z by ring, K.sub]; exact sub_mem (hy a) (hz _)
    | smul c y _ hy => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hy _
  simpa using key x hx 1

section
variable {R : Type*} [CommRing R] {l : ℕ} (𝒜 : (Fin l → ℤ) → AddSubgroup R) [SetLike.GradedMonoid 𝒜]
  {L : Type*} [Field L] (ι : R →+* L)

def IsHomogeneousFraction (d : Fin l → ℤ) (x : L) : Prop :=
  ∃ (c : Fin l → ℤ) (P Q : R), P ∈ 𝒜 (d + c) ∧ Q ∈ 𝒜 c ∧ ι Q ≠ 0 ∧ x * ι Q = ι P

variable {𝒜 ι}

theorem IsHomogeneousFraction.of_mem {d : Fin l → ℤ} {r : R} (hr : r ∈ 𝒜 d) : IsHomogeneousFraction 𝒜 ι d (ι r) :=
  ⟨0, r, 1, by rwa [add_zero], SetLike.GradedOne.one_mem, by simp, by simp⟩

theorem IsHomogeneousFraction.zero (d : Fin l → ℤ) : IsHomogeneousFraction 𝒜 ι d 0 := by
  simpa using IsHomogeneousFraction.of_mem (𝒜 := 𝒜) (ι := ι) (d := d) (r := 0) (zero_mem _)

theorem IsHomogeneousFraction.mul {d d' : Fin l → ℤ} {x x' : L} (h : IsHomogeneousFraction 𝒜 ι d x) (h' : IsHomogeneousFraction 𝒜 ι d' x') :
    IsHomogeneousFraction 𝒜 ι (d + d') (x * x') := by
  obtain ⟨c, P, Q, hP, hQ, hQ0, hx⟩ := h
  obtain ⟨c', P', Q', hP', hQ', hQ0', hx'⟩ := h'
  refine ⟨c + c', P * P', Q * Q', ?_, SetLike.GradedMul.mul_mem hQ hQ', by simp [hQ0, hQ0'], ?_⟩
  · have := SetLike.GradedMul.mul_mem hP hP'
    convert this using 2; abel
  · simp only [map_mul, ← hx, ← hx']; ring

theorem IsHomogeneousFraction.add {d : Fin l → ℤ} {x x' : L} (h : IsHomogeneousFraction 𝒜 ι d x) (h' : IsHomogeneousFraction 𝒜 ι d x') : IsHomogeneousFraction 𝒜 ι d (x + x') := by
  obtain ⟨c, P, Q, hP, hQ, hQ0, hx⟩ := h
  obtain ⟨c', P', Q', hP', hQ', hQ0', hx'⟩ := h'
  refine ⟨c + c', P * Q' + Q * P', Q * Q', add_mem ?_ ?_, SetLike.GradedMul.mul_mem hQ hQ', by simp [hQ0, hQ0'], ?_⟩
  · have := SetLike.GradedMul.mul_mem hP hQ'
    convert this using 2; abel
  · have := SetLike.GradedMul.mul_mem hQ hP'
    convert this using 2; abel
  · simp only [map_mul, map_add, ← hx, ← hx']; ring

theorem IsHomogeneousFraction.inv {d : Fin l → ℤ} {x : L} (h : IsHomogeneousFraction 𝒜 ι d x) (hx0 : x ≠ 0) : IsHomogeneousFraction 𝒜 ι (-d) x⁻¹ := by
  obtain ⟨c, P, Q, hP, hQ, hQ0, hx⟩ := h
  have hP0 : ι P ≠ 0 := by rw [← hx]; exact mul_ne_zero hx0 hQ0
  refine ⟨d + c, Q, P, ?_, hP, hP0, ?_⟩
  · convert hQ using 2; abel
  · rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

theorem IsHomogeneousFraction.sum {d : Fin l → ℤ} {ιs : Type*} (s : Finset ιs) (f : ιs → L) (h : ∀ i ∈ s, IsHomogeneousFraction 𝒜 ι d (f i)) :
    IsHomogeneousFraction 𝒜 ι d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHomogeneousFraction.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mul_component_zero_eq_component_of_mul_eq (K : HomogeneousComponents 𝒜) (hker : ∀ x, ι x = 0 → ∀ c, ι (K.cp c x) = 0) {d : Fin l → ℤ} {x : L}
    (hx : IsHomogeneousFraction 𝒜 ι d x) {w z : R} (h : x * ι w = ι z) : x * ι (K.cp 0 w) = ι (K.cp d z) := by
  obtain ⟨c, P, Q, hP, hQ, hQ0, hxq⟩ := hx
  have h1 : ι (P * w - Q * z) = 0 := by
    rw [map_sub, map_mul, map_mul, ← h, ← hxq]; ring
  have h2 := hker _ h1 (d + c)
  have e1 := K.mul (d + c) 0 P w hP
  have e2 := K.mul c d Q z hQ
  rw [add_zero] at e1
  rw [add_comm c d] at e2
  rw [K.sub, e1, e2, map_sub, sub_eq_zero] at h2
  apply mul_left_cancel₀ hQ0
  rw [← map_mul, ← h2, map_mul, ← hxq]; ring
end

section
variable {R : Type*} [CommRing R] {L : Type*} [Field L] (ι : R →+* L) {Q : Type*} [CommRing Q]

def denominatorIdeal (x : L) (g₀ : R) : Ideal R where
  carrier := {w | ∃ z : R, ∃ n : ℕ, x * ι w * ι g₀ ^ n = ι z}
  add_mem' := by
    rintro w w' ⟨z, n, h⟩ ⟨z', n', h'⟩
    refine ⟨z * g₀ ^ n' + z' * g₀ ^ n, n + n', ?_⟩
    simp only [map_add, map_mul, map_pow, pow_add, ← h, ← h']; ring
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨z, n, h⟩
    refine ⟨c * z, n, ?_⟩
    simp only [smul_eq_mul, map_mul, ← h]; ring

variable {ι}

theorem exists_denominator_eq_one_of_forall_prime (e : R →+* Q) (he : Function.Surjective e) {x : L} {g₀ : R}
    (hreg : ∀ (u : Ideal Q) [u.IsPrime], ∃ w z : R, ∃ n : ℕ, e w ∉ u ∧ x * ι w * ι g₀ ^ n = ι z) :
    ∃ w z : R, ∃ n : ℕ, e w = 1 ∧ x * ι w * ι g₀ ^ n = ι z := by
  have htop : (denominatorIdeal ι x g₀).map e = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨w, z, n, hw, h⟩ := hreg M
    exact hw (hle (Ideal.mem_map_of_mem e ⟨z, n, h⟩))
  have h1 : (1 : Q) ∈ (denominatorIdeal ι x g₀).map e := by rw [htop]; trivial
  obtain ⟨w, ⟨z, n, h⟩, hw⟩ := (Ideal.mem_map_iff_of_surjective e he).mp h1
  exact ⟨w, z, n, hw, h⟩

end

section
variable {k : Type*} [CommRing k] {K' : Type*} [Field K'] [Algebra k K'] {l : ℕ} (pc : (Fin l → ℤ) → Submodule k K')
  {R : Type*} [CommRing R] (𝒜 : (Fin l → ℤ) → AddSubgroup R) [SetLike.GradedMonoid 𝒜] {L : Type*} [Field L] (ι : R →+* L)
  (T : K' →+* L)

def IsHomogeneousSum (x : K') : Prop := ∃ (ιs : Type) (_ : Fintype ιs) (ds : ιs → Fin l → ℤ) (ys : ιs → K'),
  (∀ i, ys i ∈ pc (ds i) ∧ IsHomogeneousFraction 𝒜 ι (ds i) (T (ys i))) ∧ x = ∑ i, ys i

variable {pc 𝒜 ι T}

theorem IsHomogeneousFraction.neg {d : Fin l → ℤ} {x : L} (h : IsHomogeneousFraction 𝒜 ι d x) : IsHomogeneousFraction 𝒜 ι d (-x) := by
  have := (IsHomogeneousFraction.of_mem (𝒜 := 𝒜) (ι := ι) (neg_mem (SetLike.GradedOne.one_mem (A := 𝒜)))).mul h
  rw [zero_add, map_neg, map_one, neg_one_mul] at this
  exact this

theorem isHomogeneousSum_of_mem_closure (hmul : ∀ d d' x y, x ∈ pc d → y ∈ pc d' → x * y ∈ pc (d + d')) (hone : (1 : K') ∈ pc 0)
    {s0 : Set K'} (hs0 : ∀ y ∈ s0, ∃ d, y ∈ pc d ∧ IsHomogeneousFraction 𝒜 ι d (T y)) {x : K'} (hx : x ∈ Subring.closure s0) :
    IsHomogeneousSum pc 𝒜 ι T x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd, hT⟩ := hs0 x hx
    exact ⟨Unit, inferInstance, fun _ => d, fun _ => x, fun _ => ⟨hd, hT⟩, by simp⟩
  | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, by simp⟩
  | one =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => ⟨hone, ?_⟩, by simp⟩
    rw [map_one, ← map_one ι]; exact IsHomogeneousFraction.of_mem SetLike.GradedOne.one_mem
  | add x y _ _ hx hy =>
    obtain ⟨ιs, _, ds, ys, hys, rfl⟩ := hx
    obtain ⟨ιt, _, es, zs, hzs, rfl⟩ := hy
    refine ⟨ιs ⊕ ιt, inferInstance, Sum.elim ds es, Sum.elim ys zs, ?_, by rw [Fintype.sum_sum_type]; rfl⟩
    rintro (i | i)
    · exact hys i
    · exact hzs i
  | neg x _ hx =>
    obtain ⟨ιs, _, ds, ys, hys, rfl⟩ := hx
    refine ⟨ιs, inferInstance, ds, fun i => -ys i, fun i => ⟨neg_mem (hys i).1, ?_⟩, by rw [Finset.sum_neg_distrib]⟩
    rw [map_neg]; exact (hys i).2.neg
  | mul x y _ _ hx hy =>
    obtain ⟨ιs, _, ds, ys, hys, rfl⟩ := hx
    obtain ⟨ιt, _, es, zs, hzs, rfl⟩ := hy
    refine ⟨ιs × ιt, inferInstance, fun p => ds p.1 + es p.2, fun p => ys p.1 * zs p.2,
      fun p => ⟨hmul _ _ _ _ (hys p.1).1 (hzs p.2).1, ?_⟩, ?_⟩
    · rw [map_mul]; exact (hys p.1).2.mul (hzs p.2).2
    · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]

theorem isHomogeneousFraction_of_mem (hmul : ∀ d d' x y, x ∈ pc d → y ∈ pc d' → x * y ∈ pc (d + d')) (hone : (1 : K') ∈ pc 0)
    (hindep : iSupIndep pc) {s0 : Set K'} (hs0 : ∀ y ∈ s0, ∃ d, y ∈ pc d ∧ IsHomogeneousFraction 𝒜 ι d (T y))
    (htop : Subfield.closure s0 = ⊤) {d : Fin l → ℤ} {h : K'} (hh : h ∈ pc d) : IsHomogeneousFraction 𝒜 ι d (T h) := by
  classical
  by_cases h0 : h = 0
  · rw [h0, map_zero]; exact IsHomogeneousFraction.zero d
  have hmem : h ∈ Subfield.closure s0 := by rw [htop]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.mp hmem
  have hz0 : z ≠ 0 := by rintro rfl; rw [div_zero] at hyz; exact h0 hyz.symm
  have hzy : h * z = y := by rw [← hyz, div_mul_cancel₀ _ hz0]
  obtain ⟨ιs, _, ds, ys, hys, rfl⟩ := isHomogeneousSum_of_mem_closure hmul hone hs0 hy
  obtain ⟨ιt, _, es, zs, hzs, rfl⟩ := isHomogeneousSum_of_mem_closure hmul hone hs0 hz
  set Zc : (Fin l → ℤ) → K' := fun e => ∑ j ∈ Finset.univ.filter (fun j => es j = e), zs j with hZc
  set Yc : (Fin l → ℤ) → K' := fun e => ∑ i ∈ Finset.univ.filter (fun i => ds i = e), ys i with hYc
  have hZmem : ∀ e, Zc e ∈ pc e := fun e => Submodule.sum_mem _ (fun j hj => by
    rw [← (Finset.mem_filter.mp hj).2]; exact (hzs j).1)
  have hZT : ∀ e, IsHomogeneousFraction 𝒜 ι e (T (Zc e)) := fun e => by
    rw [map_sum]; exact IsHomogeneousFraction.sum _ _ (fun j hj => by rw [← (Finset.mem_filter.mp hj).2]; exact (hzs j).2)
  have hYT : ∀ e, IsHomogeneousFraction 𝒜 ι e (T (Yc e)) := fun e => by
    rw [map_sum]; exact IsHomogeneousFraction.sum _ _ (fun i hi => by rw [← (Finset.mem_filter.mp hi).2]; exact (hys i).2)
  obtain ⟨e, hZe⟩ : ∃ e, Zc e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz0
    rw [← Finset.sum_fiberwise_of_maps_to (g := es) (t := Finset.univ.image es) (fun j _ => Finset.mem_image_of_mem es
      (Finset.mem_univ j))]
    exact Finset.sum_eq_zero (fun e _ => hall e)
  set W := Finset.univ.image (fun j => d + es j) ∪ Finset.univ.image ds with hW
  set vv : (Fin l → ℤ) → K' := fun w => (∑ j ∈ Finset.univ.filter (fun j => d + es j = w), h * zs j) - Yc w with hvv
  have hvmem : ∀ w ∈ W, vv w ∈ pc w := fun w _ => sub_mem (Submodule.sum_mem _ (fun j hj => by
      rw [← (Finset.mem_filter.mp hj).2]; exact hmul _ _ _ _ hh (hzs j).1)) (Submodule.sum_mem _ (fun i hi => by
      rw [← (Finset.mem_filter.mp hi).2]; exact (hys i).1))
  have hvsum : ∑ w ∈ W, vv w = 0 := by
    have hmt1 : ∀ j ∈ (Finset.univ : Finset ιt), d + es j ∈ W := fun j _ =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j => d + es j) (Finset.mem_univ j))
    have hmt2 : ∀ i ∈ (Finset.univ : Finset ιs), ds i ∈ W := fun i _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem ds (Finset.mem_univ i))
    simp only [hvv, hYc, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to hmt1, Finset.sum_fiberwise_of_maps_to hmt2, ← Finset.mul_sum, hzy, sub_self]
  have hdeW : d + e ∈ W := by
    obtain ⟨j, hj, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZe
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [(Finset.mem_filter.mp hj).2]⟩)
  have hv0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero pc).mp hindep W vv hvmem hvsum (d + e) hdeW
  have hfilt : Finset.univ.filter (fun j => d + es j = d + e) = Finset.univ.filter (fun j => es j = e) :=
    Finset.filter_congr (fun j _ => add_right_inj d)
  simp only [hvv, hfilt, ← Finset.mul_sum, sub_eq_zero] at hv0
  have hTZ : T (Zc e) ≠ 0 := (map_ne_zero T).mpr hZe
  have hTh : T h = T (Yc (d + e)) * (T (Zc e))⁻¹ := by
    rw [← hv0, map_mul, mul_assoc, mul_inv_cancel₀ hTZ, mul_one]
  have := (hYT (d + e)).mul ((hZT e).inv hTZ)
  rw [show d + e + -e = d by abel] at this
  rw [hTh]; exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
