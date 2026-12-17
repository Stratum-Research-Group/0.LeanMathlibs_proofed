import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open MvPolynomial

section

variable {k A S : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
  {m : ℕ} (f : Fin m → A) (φ : Fin m → S)

private lemma algHom_aeval_of_apply_eq {B : Type u} [CommRing B] [Algebra k B] (g : A →ₐ[k] B) (ψ : Fin m → B)
    (h : ∀ i, g (f i) = ψ i) (p : MvPolynomial (Fin m) k) : g (aeval f p) = aeval ψ p := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [h]

lemma algHom_eq_of_formallyUnramified
    (hA : @Algebra.FormallyUnramified (MvPolynomial (Fin m) k) A _ _ (aeval f).toRingHom.toAlgebra)
    (J I : Ideal S) (e : ℕ) (hIJ : I ^ e ≤ J) (g₁ g₂ : A →ₐ[k] S ⧸ J)
    (h₁ : ∀ i, g₁ (f i) = Ideal.Quotient.mk J (φ i))
    (h₂ : ∀ i, g₂ (f i) = Ideal.Quotient.mk J (φ i))
    (h : ∀ x, g₁ x - g₂ x ∈ I.map (Ideal.Quotient.mk J)) : g₁ = g₂ := by
  letI iA : Algebra (MvPolynomial (Fin m) k) A := (aeval f).toRingHom.toAlgebra
  haveI : Algebra.FormallyUnramified (MvPolynomial (Fin m) k) A := hA
  letI iQ : Algebra (MvPolynomial (Fin m) k) (S ⧸ J) :=
    (aeval fun i => Ideal.Quotient.mk J (φ i)).toRingHom.toAlgebra
  let G₁ : A →ₐ[MvPolynomial (Fin m) k] S ⧸ J :=
    { g₁.toRingHom with commutes' := fun p => algHom_aeval_of_apply_eq f g₁ _ h₁ p }
  let G₂ : A →ₐ[MvPolynomial (Fin m) k] S ⧸ J :=
    { g₂.toRingHom with commutes' := fun p => algHom_aeval_of_apply_eq f g₂ _ h₂ p }
  have hnil : IsNilpotent (I.map (Ideal.Quotient.mk J)) := by
    refine ⟨e, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hIJ
  have hG : G₁ = G₂ :=
    Algebra.FormallyUnramified.ext (I.map (Ideal.Quotient.mk J)) hnil
      (fun x => Ideal.Quotient.eq.2 (h x))
  ext x
  exact AlgHom.congr_fun hG x

lemma exists_lift_of_formallySmooth
    (hA : @Algebra.FormallySmooth (MvPolynomial (Fin m) k) A _ _ (aeval f).toRingHom.toAlgebra)
    (I : Ideal S) [IsAdicComplete I S] (g : A →ₐ[k] S ⧸ I)
    (hg : ∀ i, g (f i) = Ideal.Quotient.mk I (φ i)) :
    ∃ g' : A →ₐ[k] S, (∀ i, g' (f i) = φ i) ∧ ∀ x, Ideal.Quotient.mk I (g' x) = g x := by
  letI iA : Algebra (MvPolynomial (Fin m) k) A := (aeval f).toRingHom.toAlgebra
  haveI : Algebra.FormallySmooth (MvPolynomial (Fin m) k) A := hA
  letI iS : Algebra (MvPolynomial (Fin m) k) S := (aeval φ).toRingHom.toAlgebra
  have hc : ∀ p : MvPolynomial (Fin m) k,
      g (algebraMap (MvPolynomial (Fin m) k) A p) = algebraMap (MvPolynomial (Fin m) k) (S ⧸ I) p := by
    intro p
    change g (aeval f p) = Ideal.Quotient.mk I (aeval φ p)
    rw [algHom_aeval_of_apply_eq f g _ hg p]
    exact (algHom_aeval_of_apply_eq φ (Ideal.Quotient.mkₐ k I) _ (fun i => rfl) p).symm
  let G : A →ₐ[MvPolynomial (Fin m) k] S ⧸ I := { g.toRingHom with commutes' := hc }
  obtain ⟨G', hG'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete G
  refine ⟨{ G'.toRingHom with commutes' := fun c => ?_ }, fun i => ?_, fun x => ?_⟩
  · have h1 := G'.commutes (MvPolynomial.C c)
    have e1 : algebraMap (MvPolynomial (Fin m) k) A (MvPolynomial.C c) = algebraMap k A c :=
      MvPolynomial.aeval_C f c
    have e2 : algebraMap (MvPolynomial (Fin m) k) S (MvPolynomial.C c) = algebraMap k S c :=
      MvPolynomial.aeval_C φ c
    rw [e1, e2] at h1
    exact h1
  · have h1 := G'.commutes (MvPolynomial.X i)
    have e1 : algebraMap (MvPolynomial (Fin m) k) A (MvPolynomial.X i) = f i :=
      MvPolynomial.aeval_X f i
    have e2 : algebraMap (MvPolynomial (Fin m) k) S (MvPolynomial.X i) = φ i :=
      MvPolynomial.aeval_X φ i
    rw [e1, e2] at h1
    exact h1
  · exact AlgHom.congr_fun hG' x

end

theorem exists_unique_taylor_lift : TaylorExpansion.{u} := by
  unfold TaylorExpansion
  intro k A _ _ _ T R y d hE hdT hdy S _ _ y₀ z hS hz
  obtain ⟨-, hcomp⟩ := hS
  haveI := hcomp
  let f : Fin (R + 1) → A := Fin.cons T y
  let φ : Fin (R + 1) → S := Fin.cons (y₀ T) fun i => y₀ (y i) + z i
  letI iA : Algebra (MvPolynomial (Fin (R + 1)) k) A := (aeval f).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (R + 1)) k) A := hE
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin (R + 1)) k) A := inferInstance
  have hSm : Algebra.FormallySmooth (MvPolynomial (Fin (R + 1)) k) A := inferInstance
  have hzI : ∀ i, z i ∈ Ideal.span {y₀ T} := hz
  have hsumI : ∀ w : Fin R → S, ∑ i, z i * w i ∈ Ideal.span {y₀ T} := fun w =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hzI i)
  have hsumZ : ∀ w : Fin R → S, ∑ i, z i * w i ∈ Ideal.span (Set.range z) := fun w =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hdsum : ∀ j : Fin R, ∑ i, z i * y₀ (d i (y j)) = z j := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [hdy, if_pos rfl, map_one, mul_one]
    · intro i _ hij
      rw [hdy, if_neg (fun h => hij h.symm), map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  
  have hlift : ∀ y' : A →ₐ[k] S, y' T = y₀ T → (∀ i, y' (y i) = y₀ (y i) + z i) →
      ∀ i, y' (f i) = φ i := by
    intro y' h0 hs i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact hs j
  have h₀ : ∀ i, ((Ideal.Quotient.mkₐ k (Ideal.span {y₀ T})).comp y₀) (f i) =
      Ideal.Quotient.mk (Ideal.span {y₀ T}) (φ i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change Ideal.Quotient.mk _ (y₀ (y j)) = Ideal.Quotient.mk _ (y₀ (y j) + z j)
      rw [Ideal.Quotient.eq, sub_add_cancel_left]
      exact (Ideal.neg_mem_iff _).2 (hzI j)
  obtain ⟨y', hy'f, hy'x⟩ := exists_lift_of_formallySmooth f φ hSm (Ideal.span {y₀ T})
    ((Ideal.Quotient.mkₐ k (Ideal.span {y₀ T})).comp y₀) h₀
  have hdiff : ∀ a, y' a - y₀ a ∈ Ideal.span {y₀ T} := fun a =>
    Ideal.Quotient.eq.1 (hy'x a)
  have hT : y' T = y₀ T := hy'f 0
  have hy : ∀ i, y' (y i) = y₀ (y i) + z i := fun i => hy'f i.succ
  refine ⟨y', ⟨hT, hy, fun a => ⟨hdiff a, fun n => ?_⟩⟩, ?_⟩
  · set J : Ideal S := Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y₀ T ^ n} with hJ
    let ψ : A →ₐ[k] S ⧸ J :=
      { toFun := fun a => Ideal.Quotient.mk J (y₀ a + ∑ i, z i * y₀ (d i a))
        map_one' := by simp
        map_mul' := fun a b => by
          rw [← map_mul, Ideal.Quotient.eq]
          have hs : ∑ i, z i * y₀ (d i (a * b)) =
              y₀ a * ∑ i, z i * y₀ (d i b) + y₀ b * ∑ i, z i * y₀ (d i a) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
            ring
          have key : y₀ (a * b) + ∑ i, z i * y₀ (d i (a * b)) -
              (y₀ a + ∑ i, z i * y₀ (d i a)) * (y₀ b + ∑ i, z i * y₀ (d i b)) =
              -((∑ i, z i * y₀ (d i a)) * ∑ i, z i * y₀ (d i b)) := by
            rw [map_mul, hs]
            ring
          rw [key]
          refine (Ideal.neg_mem_iff _).2 (Ideal.mem_sup_left ?_)
          rw [pow_two]
          exact Ideal.mul_mem_mul (hsumZ _) (hsumZ _)
        map_zero' := by simp
        map_add' := fun a b => by
          rw [← map_add]
          congr 1
          simp only [map_add, mul_add, Finset.sum_add_distrib]
          ring
        commutes' := fun c => by simp }
    have hIJ : Ideal.span {y₀ T} ^ n ≤ J := by
      rw [Ideal.span_singleton_pow]
      exact le_sup_right
    have h₂ : ∀ i, ψ (f i) = Ideal.Quotient.mk J (φ i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Ideal.Quotient.mk J (y₀ T + ∑ i, z i * y₀ (d i T)) = Ideal.Quotient.mk J (y₀ T)
        simp [hdT]
      · change Ideal.Quotient.mk J (y₀ (y j) + ∑ i, z i * y₀ (d i (y j))) =
          Ideal.Quotient.mk J (y₀ (y j) + z j)
        rw [hdsum j]
    have heq := algHom_eq_of_formallyUnramified f φ hU J (Ideal.span {y₀ T}) n hIJ
      ((Ideal.Quotient.mkₐ k J).comp y') ψ (fun i => congrArg (Ideal.Quotient.mk J) (hy'f i)) h₂
      (fun x => by
        change Ideal.Quotient.mk J (y' x) - Ideal.Quotient.mk J (y₀ x + ∑ i, z i * y₀ (d i x)) ∈ _
        rw [← map_sub]
        refine Ideal.mem_map_of_mem _ ?_
        have e : y' x - (y₀ x + ∑ i, z i * y₀ (d i x)) =
            (y' x - y₀ x) - ∑ i, z i * y₀ (d i x) := by ring
        rw [e]
        exact Ideal.sub_mem _ (hdiff x) (hsumI _))
    have ha := AlgHom.congr_fun heq a
    change Ideal.Quotient.mk J (y' a) = Ideal.Quotient.mk J (y₀ a + ∑ i, z i * y₀ (d i a)) at ha
    rw [sub_sub]
    exact Ideal.Quotient.eq.1 ha
  · rintro y'' ⟨h1, h2, h3⟩
    have hf'' := hlift y'' h1 h2
    apply DFunLike.coe_injective
    refine IsHausdorff.funext' (Ideal.span {y₀ T}) fun n r => ?_
    have heq := algHom_eq_of_formallyUnramified f φ hU (Ideal.span {y₀ T} ^ n) (Ideal.span {y₀ T}) n
      le_rfl ((Ideal.Quotient.mkₐ k _).comp y'') ((Ideal.Quotient.mkₐ k _).comp y')
      (fun i => congrArg (Ideal.Quotient.mk _) (hf'' i))
      (fun i => congrArg (Ideal.Quotient.mk _) (hy'f i))
      (fun x => by
        change Ideal.Quotient.mk _ (y'' x) - Ideal.Quotient.mk _ (y' x) ∈ _
        rw [← map_sub]
        refine Ideal.mem_map_of_mem _ ?_
        have e : y'' x - y' x = (y'' x - y₀ x) - (y' x - y₀ x) := by ring
        rw [e]
        exact Ideal.sub_mem _ (h3 x).1 (hdiff x))
    exact AlgHom.congr_fun heq r

end Desingularization.FunctorialResolution.FormalTubes
