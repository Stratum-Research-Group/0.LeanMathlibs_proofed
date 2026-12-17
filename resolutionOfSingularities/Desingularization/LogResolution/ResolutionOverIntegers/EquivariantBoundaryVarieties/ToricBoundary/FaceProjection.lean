import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))

theorem monomial_add (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (a b : Q) :
    monomial k Q T (a + b) = monomial k Q T a * monomial k Q T b := by
  simp only [monomial, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem monomial_zero (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] :
    monomial k Q T 0 = 1 := by
  simp only [monomial]
  rw [← AddMonoidAlgebra.one_def, map_one]

def unitFaceSubmonoid (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (z : Ideal T) [z.IsPrime] :
    AddSubmonoid (Fin r → ℤ) where
  carrier := unitFace k Q T z
  zero_mem' := ⟨Q.zero_mem, by
    have := monomial_zero k Q T
    simp only [show (⟨0, Q.zero_mem⟩ : Q) = 0 from rfl, this]
    exact fun h => ‹z.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
  add_mem' := by
    rintro a b ⟨ha, hza⟩ ⟨hb, hzb⟩
    refine ⟨Q.add_mem ha hb, ?_⟩
    have : (⟨a + b, Q.add_mem ha hb⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, monomial_add]
    exact fun h => (‹z.IsPrime›.mem_or_mem h).elim hza hzb

def IsFace (G : AddSubmonoid (Fin r → ℤ)) : Prop :=
  G ≤ Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ G → a ∈ G

theorem isFace_unitFaceSubmonoid (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (z : Ideal T) [z.IsPrime] :
    IsFace Q (unitFaceSubmonoid k Q T z) := by
  refine ⟨fun a ha => ha.1, fun a ha b hb hab => ⟨ha, fun hz => ?_⟩⟩
  obtain ⟨_, hn⟩ := hab
  apply hn
  have : (⟨a + b, Q.add_mem ha hb⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [this, monomial_add]
  exact z.mul_mem_right _ hz

theorem IsFace.right_mem_of_add_mem {G : AddSubmonoid (Fin r → ℤ)} (hG : IsFace Q G) {a b : Fin r → ℤ}
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a + b ∈ G) : b ∈ G :=
  hG.2 b hb a ha (by rwa [add_comm])

end

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k)
  (G : AddSubmonoid (Fin r → ℤ))

noncomputable def faceMonomialHom (hG : IsFace Q G) :
    Multiplicative Q →* AddMonoidAlgebra (k ⧸ Ideal.span {p}) G := by
  classical
  exact { toFun := fun q => if h : ((Multiplicative.toAdd q : Q) : Fin r → ℤ) ∈ G then
            AddMonoidAlgebra.single ⟨_, h⟩ 1 else 0
          map_one' := by
            simp only [toAdd_one, ZeroMemClass.coe_zero, G.zero_mem, dite_true]
            rfl
          map_mul' := by
            intro a b
            simp only [toAdd_mul, AddSubmonoid.coe_add]
            by_cases ha : ((Multiplicative.toAdd a : Q) : Fin r → ℤ) ∈ G
            · by_cases hb : ((Multiplicative.toAdd b : Q) : Fin r → ℤ) ∈ G
              · rw [dif_pos (G.add_mem ha hb), dif_pos ha, dif_pos hb, AddMonoidAlgebra.single_mul_single,
                  one_mul]
                rfl
              · rw [dif_neg, dif_neg hb, mul_zero]
                exact fun h => hb (IsFace.right_mem_of_add_mem Q hG (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 h)
            · rw [dif_neg, dif_neg ha, zero_mul]
              exact fun h => ha (hG.2 _ (Multiplicative.toAdd a).2 _ (Multiplicative.toAdd b).2 h) }

noncomputable def faceProjection (hG : IsFace Q G) :
    AddMonoidAlgebra k Q →+* AddMonoidAlgebra (k ⧸ Ideal.span {p}) G :=
  (AddMonoidAlgebra.lift k (AddMonoidAlgebra (k ⧸ Ideal.span {p}) G) Q (faceMonomialHom k Q p G hG)).toRingHom

open Classical in
theorem faceProjection_single (hG : IsFace Q G) (q : Q) (a : k) :
    faceProjection k Q p G hG (AddMonoidAlgebra.single q a) =
      if h : (q : Fin r → ℤ) ∈ G then AddMonoidAlgebra.single ⟨_, h⟩ (Ideal.Quotient.mk _ a) else 0 := by
  classical
  rw [faceProjection, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  simp only [faceMonomialHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  split_ifs with h
  · rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
    rfl
  · rw [smul_zero]

end

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k)
  (G : AddSubmonoid (Fin r → ℤ))

theorem const_addMonoidAlgebra_eq_single (a : k) : const k Q (AddMonoidAlgebra k Q) a = AddMonoidAlgebra.single 0 a := rfl
theorem monomial_addMonoidAlgebra_eq_single (q : Q) : monomial k Q (AddMonoidAlgebra k Q) q = AddMonoidAlgebra.single q 1 := rfl

theorem faceProjection_coeff (hG : IsFace Q G) (g : AddMonoidAlgebra k Q) (q0 : Q) (h0 : (q0 : Fin r → ℤ) ∈ G) :
    (faceProjection k Q p G hG g).coeff ⟨q0, h0⟩ = Ideal.Quotient.mk _ (g.coeff q0) := by
  classical
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, AddMonoidAlgebra.coeff_add, hx, hy]
  | single q a =>
    rw [faceProjection_single]
    by_cases hq : q = q0
    · subst hq
      simp [h0, AddMonoidAlgebra.coeff_single]
    · have hq' : (q : Fin r → ℤ) ≠ q0 := fun h => hq (Subtype.ext h)
      split_ifs with h
      · simp [AddMonoidAlgebra.coeff_single, hq, hq']
      · simp [AddMonoidAlgebra.coeff_single, hq]

noncomputable def faceKernelIdeal : Ideal (AddMonoidAlgebra k Q) :=
  Ideal.span {const k Q (AddMonoidAlgebra k Q) p} ⊔ monomialIdeal k Q (AddMonoidAlgebra k Q) ((Q : Set (Fin r → ℤ)) \ G)

theorem ker_faceProjection (hG : IsFace Q G) : RingHom.ker (faceProjection k Q p G hG) = faceKernelIdeal k Q p G := by
  classical
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker] at hg
    rw [← AddMonoidAlgebra.sum_coeff_single g]
    refine Ideal.sum_mem _ fun q _ => ?_
    by_cases hq : (q : Fin r → ℤ) ∈ G
    · have h1 := faceProjection_coeff k Q p G hG g q hq
      rw [hg, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
      obtain ⟨b, hb⟩ := h1
      have : AddMonoidAlgebra.single q (g.coeff q) =
          AddMonoidAlgebra.single q b * const k Q (AddMonoidAlgebra k Q) p := by
        rw [const_addMonoidAlgebra_eq_single, AddMonoidAlgebra.single_mul_single, add_zero, hb]
      rw [this]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · have : AddMonoidAlgebra.single q (g.coeff q) =
          AddMonoidAlgebra.single 0 (g.coeff q) * monomial k Q (AddMonoidAlgebra k Q) q := by
        rw [monomial_addMonoidAlgebra_eq_single, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [this]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, ⟨q.2, hq⟩, rfl⟩))
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, const_addMonoidAlgebra_eq_single, faceProjection_single, dif_pos (by simpa using G.zero_mem)]
      simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_self]
    · rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, monomial_addMonoidAlgebra_eq_single, faceProjection_single, dif_neg (by exact_mod_cast hq)]

theorem faceProjection_surjective (hG : IsFace Q G) : Function.Surjective (faceProjection k Q p G hG) := by
  intro h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single m a =>
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨AddMonoidAlgebra.single ⟨m, hG.1 m.2⟩ a', ?_⟩
    rw [faceProjection_single, dif_pos m.2]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
