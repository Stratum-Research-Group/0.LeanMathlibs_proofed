import Foliation.AllRanks.Global.Stages.ResolutionInCharts
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Classical
open scoped TensorProduct

theorem algHom_eq_of_formallyUnramified_of_sub_mem {C S V : Type*} [CommRing C] [CommRing S] [CommRing V] [IsDomain V] [Algebra C S] [Algebra C V]
    [Algebra.EssFiniteType C S] [Algebra.FormallyUnramified C S] (f g : S →ₐ[C] V) (I : Ideal V) (hI : I ≠ ⊤)
    (h : ∀ s, f s - g s ∈ I) : f = g := by
  obtain ⟨t, ht1, ht2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := C) (S := S)).1 inferInstance
  let φ : S ⊗[C] S →ₐ[C] V := Algebra.TensorProduct.productMap f g
  have key : ∀ x : S ⊗[C] S, φ x - f (Algebra.TensorProduct.lmul' C x) ∈ I := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have : φ (a ⊗ₜ[C] b) - f (Algebra.TensorProduct.lmul' C (a ⊗ₜ[C] b)) = - (f a * (f b - g b)) := by
        simp [φ, Algebra.TensorProduct.productMap_apply_tmul]; ring
      rw [this]; exact I.neg_mem (I.mul_mem_left _ (h b))
    | add x y hx hy =>
      have : φ (x + y) - f (Algebra.TensorProduct.lmul' C (x + y)) =
          (φ x - f (Algebra.TensorProduct.lmul' C x)) + (φ y - f (Algebra.TensorProduct.lmul' C y)) := by
        simp only [map_add]; ring
      rw [this]; exact I.add_mem hx hy
  have hne : φ t ≠ 0 := by
    intro h0
    have := key t
    rw [ht2, _root_.map_one, h0, zero_sub] at this
    exact hI ((Ideal.eq_top_iff_one I).2 (by simpa using I.neg_mem this))
  ext s
  have h1 := congrArg φ (ht1 s)
  rw [_root_.map_mul, map_zero, map_sub] at h1
  have h2 : (φ ((1 : S) ⊗ₜ[C] s) - φ (s ⊗ₜ[C] (1 : S))) = g s - f s := by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  rw [h2] at h1
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact (sub_eq_zero.1 h3).symm
  · exact absurd h3 hne

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnit_subring_mk_iff_inv_mem {S : Subring E} {f : E} (hf : f ∈ S) :
    IsUnit (⟨f, hf⟩ : S) ↔ (f ≠ 0 ∧ f⁻¹ ∈ S) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : f * (((u⁻¹ : Sˣ) : S) : E) = 1 := by
      have h := congrArg (fun z : S => (z : E)) u.mul_inv
      have hu' : ((u : S) : E) = f := by rw [hu]
      simp only [Subring.coe_mul, Subring.coe_one, hu'] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Sˣ) : S)).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem div_mem_nonUnits_localizationAt' {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∈ p)
    (hb : b ∉ p) : (a : E) / b ∈ nonUnits (localizationAt A p) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p a.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb)
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hinv
    have hd0 : (d : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hd
    have ha0 : (a : E) ≠ 0 := by
      intro h; apply h0; rw [h, zero_div]
    have e : (b : E) * d = a * c := by
      rw [inv_div, div_eq_div_iff ha0 hd0] at hcd
      linear_combination hcd
    have e' : b * d = a * c := Subtype.ext (by simpa using e)
    have hmem : b * d ∈ p := by rw [e']; exact p.mul_mem_right c ha
    rcases hp.mem_or_mem hmem with h | h
    · exact hb h
    · exact hd h

theorem exists_div_of_mem_nonUnits_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {x : E}
    (hx : x ∈ nonUnits (localizationAt A p)) : ∃ a b : A, a ∈ p ∧ b ∉ p ∧ x = (a : E) / b := by
  obtain ⟨hxR, hxU⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hxR
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hxU
  have ha0 : (a : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem ha
  have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
  refine ⟨hxR, div_ne_zero ha0 hb0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p b.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem a ha)

theorem isLocalRing_localizationAt' {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (localizationAt A p).toSubring := by
  have key : ∀ z : (localizationAt A p).toSubring, ¬ IsUnit z →
      ∃ a b : A, a ∈ p ∧ b ∉ p ∧ (z : E) = a / b := by
    intro z hz
    have hN : (z : E) ∈ nonUnits (localizationAt A p) :=
      ⟨z.2, fun hU => hz ((isUnit_subring_mk_iff_inv_mem z.2).2 ⟨hU.2.1, hU.2.2⟩)⟩
    exact exists_div_of_mem_nonUnits_localizationAt hp hN
  refine IsLocalRing.of_nonunits_add ?_
  intro z1 z2 h1 h2
  obtain ⟨a1, b1, ha1, hb1, hz1⟩ := key z1 h1
  obtain ⟨a2, b2, ha2, hb2, hz2⟩ := key z2 h2
  have hb12 : b1 * b2 ∉ p := fun h => (hp.mem_or_mem h).elim hb1 hb2
  have hz : ((z1 + z2 : (localizationAt A p).toSubring) : E) =
      ((a1 * b2 + b1 * a2 : A) : E) / ((b1 * b2 : A) : E) := by
    push_cast
    rw [hz1, hz2, div_add_div _ _ (InvariantIdeals.coe_ne_zero_of_not_mem hb1) (InvariantIdeals.coe_ne_zero_of_not_mem hb2)]
  have hN := div_mem_nonUnits_localizationAt' hp (a := a1 * b2 + b1 * a2)
    (p.add_mem (p.mul_mem_right b2 ha1) (p.mul_mem_left b1 ha2)) hb12
  rw [← hz] at hN
  show ¬ IsUnit (z1 + z2)
  intro hU
  obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff_inv_mem (z1 + z2).2).1 hU
  exact hN.2 ⟨(z1 + z2).2, h0, hi⟩

theorem mem_idealSet_iff_exists_mem_ideal {R : Subalgebra k E} {P : Ideal R} {x : E} :
    x ∈ Stages.idealSet P ↔ ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩; exact ⟨_, h, rfl⟩

theorem idealSet_sub_mem {R : Subalgebra k E} {P : Ideal R} {x y : E} (hx : x ∈ Stages.idealSet P)
    (hy : y ∈ Stages.idealSet P) : x - y ∈ Stages.idealSet P := by
  obtain ⟨hx1, hx2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hx
  obtain ⟨hy1, hy2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hy
  exact mem_idealSet_iff_exists_mem_ideal.2 ⟨R.sub_mem hx1 hy1, P.sub_mem hx2 hy2⟩

theorem idealSet_add_mem {R : Subalgebra k E} {P : Ideal R} {x y : E} (hx : x ∈ Stages.idealSet P)
    (hy : y ∈ Stages.idealSet P) : x + y ∈ Stages.idealSet P := by
  obtain ⟨hx1, hx2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hx
  obtain ⟨hy1, hy2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hy
  exact mem_idealSet_iff_exists_mem_ideal.2 ⟨R.add_mem hx1 hy1, P.add_mem hx2 hy2⟩

theorem mul_mem_idealSet_of_mem {R : Subalgebra k E} {P : Ideal R} {x y : E} (hy : y ∈ R)
    (hx : x ∈ Stages.idealSet P) : y * x ∈ Stages.idealSet P := by
  obtain ⟨hx1, hx2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hx
  exact mem_idealSet_iff_exists_mem_ideal.2 ⟨R.mul_mem hy hx1, P.mul_mem_left (⟨y, hy⟩ : R) hx2⟩

theorem coe_mem_of_mem_idealSet {R : Subalgebra k E} {P : Ideal R} {x : E} (hx : x ∈ Stages.idealSet P) : x ∈ R :=
  (mem_idealSet_iff_exists_mem_ideal.1 hx).1

theorem mul_not_mem_idealSet_of_isPrime {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) {x y : E} (hx : x ∈ R) (hy : y ∈ R)
    (hx' : x ∉ Stages.idealSet P) (hy' : y ∉ Stages.idealSet P) : x * y ∉ Stages.idealSet P := by
  intro h
  obtain ⟨_, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h
  rcases hP.mem_or_mem (show (⟨x, hx⟩ : R) * ⟨y, hy⟩ ∈ P from h2) with h3 | h3
  · exact hx' (mem_idealSet_iff_exists_mem_ideal.2 ⟨hx, h3⟩)
  · exact hy' (mem_idealSet_iff_exists_mem_ideal.2 ⟨hy, h3⟩)

theorem ne_zero_of_not_mem_idealSet {R : Subalgebra k E} {P : Ideal R} {x : E} (hx : x ∉ Stages.idealSet P) : x ≠ 0 := by
  rintro rfl; exact hx (mem_idealSet_iff_exists_mem_ideal.2 ⟨R.zero_mem, P.zero_mem⟩)

def decompositionSet (F : IntermediateField k E) (R : Subalgebra k E) (P : Set E) : Set (E ≃ₐ[F] E) :=
  {σ | ∀ y ∈ R, (σ y ∈ P ↔ y ∈ P)}

def decompositionRing (F : IntermediateField k E) (R : Subalgebra k E) (P : Set E) : Subalgebra k E :=
  R ⊓ ⨅ (σ : E ≃ₐ[F] E) (_ : σ ∈ decompositionSet F R P),
    AlgHom.equalizer (((σ : E ≃ₐ[F] E) : E →ₐ[F] E).restrictScalars k) (AlgHom.id k E)

theorem mem_decompositionRing_iff {F : IntermediateField k E} {R : Subalgebra k E} {P : Set E} {x : E} :
    x ∈ decompositionRing F R P ↔ x ∈ R ∧ ∀ σ ∈ decompositionSet F R P, σ x = x := by
  simp [decompositionRing, Algebra.mem_iInf, AlgHom.mem_equalizer]

def integralClosureInField (A : Subalgebra k E) {F : IntermediateField k E} (Ω : IntermediateField F E) : Subalgebra k E :=
  InvariantIdeals.normalizationIn A (Ω.restrictScalars k)

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion
open FieldCriterion

def DecompositionRingEtaleLocally (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (F : IntermediateField k E) (A : Subalgebra k E), Stages.IsNormalDomE A → A ≤ F.toSubalgebra →
  (∀ x ∈ F, x ∈ Stages.fracE A) →
  ∀ (Ω : IntermediateField F E), FiniteDimensional F Ω → Normal F Ω →
  ∀ P : Ideal (integralClosureInField A Ω), P.IsPrime → (∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ Stages.idealSet P) →
  ∃ h ∈ decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P), h ∉ Stages.idealSet P ∧
    Stages.IsEtaleOver A (Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h)

end Foliation.AllRanks.Global.FieldCriterion
