import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem toFun_zero_of_isCenteredAt {w : LocalSeminorm k K} {S} (h : w.IsCentredAt S) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem toFun_le_of_mem_span {w : LocalSeminorm k K} {S} (h : w.IsCentredAt S) {A : Set K} (hA : A ⊆ S) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ f ∈ A, w.v f ≤ t) : ∀ f ∈ span S A, f ∈ S ∧ w.v f ≤ t := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact ⟨hA hx, hv x hx⟩
  | zero => exact ⟨zero_mem _, by rw [toFun_zero_of_isCenteredAt h]; exact ht⟩
  | add x y _ _ a b => exact ⟨add_mem a.1 b.1, (w.add x (h.1 a.1) y (h.1 b.1)).trans (max_le a.2 b.2)⟩
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, ?_⟩
    show w.v ((r : K) * x) ≤ t
    rw [w.mul _ (h.1 r.2) _ (h.1 a.1)]
    have := (h.2 r r.2).1
    nlinarith [w.nonneg r, w.nonneg x, a.2]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem isUnitIn_of_toFun_ne_zero {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn; exact h ((w.supp x hx).2 hn)

theorem toFun_mul_toFun_inv {w : LocalSeminorm k K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul _ hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

def integerSubalgebra (w : LocalSeminorm k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul _ ha _ hb]; nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, (w.add _ ha _ hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem toFun_eq_one_of_isUnit {w : LocalSeminorm k K} {f : K} (hf : f ∈ integerSubalgebra w) (hu : IsUnit (⟨f, hf⟩ : (integerSubalgebra w).toSubring)) :
    w.v f = 1 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
  have e : f * (g : K) = 1 := congrArg Subtype.val hg
  have := w.mul _ hf.1 _ g.2.1
  rw [e, w.one] at this
  nlinarith [hf.2, g.2.2, w.nonneg f, w.nonneg (g : K)]

theorem isUnit_of_toFun_eq_one {w : LocalSeminorm k K} {f : K} (hf : f ∈ integerSubalgebra w) (h1 : w.v f = 1) :
    IsUnit (⟨f, hf⟩ : (integerSubalgebra w).toSubring) := by
  have hu : IsUnitIn w.R f := isUnitIn_of_toFun_ne_zero hf.1 (by rw [h1]; norm_num)
  have hi := toFun_mul_toFun_inv hu
  rw [h1, one_mul] at hi
  refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2, hi.le⟩, Subtype.ext ?_⟩
  show f * f⁻¹ = 1
  exact mul_inv_cancel₀ hu.2.1

instance instIsLocalRingIntegerSubalgebra (w : LocalSeminorm k K) : IsLocalRing (integerSubalgebra w).toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨f, hf⟩ := a
  by_cases h : w.v f = 1
  · exact Or.inl (isUnit_of_toFun_eq_one hf h)
  · right
    have hf' : 1 - f ∈ integerSubalgebra w := sub_mem (one_mem _) hf
    have := w.add f hf.1 _ hf'.1
    rw [add_sub_cancel, w.one] at this
    have hlt : w.v f < 1 := lt_of_le_of_ne hf.2 h
    have h1 : w.v (1 - f) = 1 := by
      rcases le_max_iff.1 this with h' | h' <;> [linarith; linarith [hf'.2]]
    exact isUnit_of_toFun_eq_one hf' h1

theorem exists_isValuationSubalgebra_dominates_center (w : LocalSeminorm k K) : ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.IsCentredAt R → Dominates O R := by
  obtain ⟨B, hB⟩ := (LocalSubring.mk (integerSubalgebra w).toSubring).exists_le_valuationSubring
  obtain ⟨h, hl⟩ := hB
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => h ((integerSubalgebra w).algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun R hc => ⟨fun x hx => h ⟨hc.1 hx, (hc.2 x hx).1⟩, ?_⟩⟩
  rintro f ⟨hfR, hn⟩
  have hlt := ((hc.2 f hfR).2).2 hn
  have hfo : f ∈ integerSubalgebra w := ⟨hc.1 hfR, (hc.2 f hfR).1⟩
  refine ⟨h hfo, fun hu => ?_⟩
  have hU : IsUnit (Subring.inclusion h ⟨f, hfo⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2⟩, Subtype.ext ?_⟩
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ hu.2.1
  have := toFun_eq_one_of_isUnit hfo (hl.map_nonunit _ hU)
  linarith

theorem center_unique {W : PointSpace k K} {w : LocalSeminorm k K} {R R' : Subalgebra k K} (hW : IsNormalVariety W) (hR : R ∈ W)
    (hR' : R' ∈ W) (c : w.IsCentredAt R) (c' : w.IsCentredAt R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := exists_isValuationSubalgebra_dominates_center w
  exact hW.2 R hR R' hR' O hO (hd R c) (hd R' c')

theorem idealNorm_eq_sSup {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : IsNormalVariety W) (hR : R ∈ W)
    (c : w.IsCentredAt R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := center_unique hW hR' hR c' c
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem idealNorm_eq_of_le_toFun {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : IsNormalVariety W) (hR : R ∈ W)
    (c : w.IsCentredAt R) {g : K} (hg : g ∈ J R) (hb : ∀ f ∈ J R, w.v f ≤ w.v g) : idealNorm W J w = w.v g := by
  rw [idealNorm_eq_sSup hW hR c]
  refine IsGreatest.csSup_eq ⟨⟨g, hg, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

theorem exists_finite_spanIn_eq {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = spanIn R S := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have sub : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, hS, hSA, hne, hJS⟩ := hJ A (hs A hA) sub
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨S, hS, hSA.trans (le_localizationAt A p), hne, hJS _ ⟨p, hp, rfl⟩⟩

theorem exists_generator_max_toFun_spanIn {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {S : Set K} (hS : S.Finite) (hne : S.Nonempty)
    (hSR : S ⊆ R) : ∃ g ∈ S, ∀ f ∈ spanIn R S, f ∈ R ∧ w.v f ≤ w.v g := by
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image S w.v hS hne
  exact ⟨g, hg, toFun_le_of_mem_span c hSR (w.nonneg g) hmax⟩

theorem exists_mem_idealNorm_eq_toFun {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    (hR : R ∈ W) (c : w.IsCentredAt R) : ∃ g ∈ J R, ∃ S : Set K, J R = spanIn R S ∧
      (∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g) ∧ idealNorm W J w = w.v g := by
  obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := exists_finite_spanIn_eq hW hJ hR
  obtain ⟨g, hg, hb⟩ := exists_generator_max_toFun_spanIn c hS ⟨f0, hf0⟩ hSR
  have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
  have hb' : ∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g := fun f hf => hb f (hJS ▸ hf)
  exact ⟨g, hgJ, S, hJS, hb', idealNorm_eq_of_le_toFun hW hR c hgJ fun f hf => (hb' f hf).2⟩

theorem isLocalization_atPrime_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (h : A ≤ localizationAt A p) :
    @IsLocalization.AtPrime A _ (localizationAt A p) _ (Subalgebra.inclusion h).toRingHom.toAlgebra p hp := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
