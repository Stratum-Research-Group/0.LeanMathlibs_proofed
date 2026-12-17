import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

section Poly

variable {B : Type u} [CommRing B]

private theorem heightEvalZero_poly_le {q : Ideal B} {Q : Ideal (Polynomial B)}
    (hX : (Polynomial.X : Polynomial B) ∈ Q) (hq : q ≤ Q.comap Polynomial.C) :
    q.comap (Polynomial.evalRingHom 0) ≤ Q := by
  intro f hf
  have h0 : f.coeff 0 ∈ q := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hf
  have h1 : f - Polynomial.C (f.coeff 0) ∈ Q := by
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
    rw [hg]
    exact Q.mul_mem_right g hX
  have h2 : Polynomial.C (f.coeff 0) ∈ Q := hq h0
  simpa using Q.add_mem h1 h2

theorem heightEvalZero_poly [IsNoetherianRing B] (q : Ideal B) [q.IsPrime] :
    (q.comap (Polynomial.evalRingHom 0)).height = q.height + 1 := by
  have hXP : (Polynomial.X : Polynomial B) ∈ q.comap (Polynomial.evalRingHom 0) := by
    simp
  have hCP : (q.comap (Polynomial.evalRingHom (0 : B))).comap Polynomial.C = q := by
    ext x
    simp
  apply le_antisymm
  · classical
    obtain ⟨s, hs, hcard⟩ := q.exists_finset_card_eq_height_of_isNoetherianRing
    let t : Finset (Polynomial B) := insert Polynomial.X (s.image Polynomial.C)
    have hmin : q.comap (Polynomial.evalRingHom 0) ∈ (Ideal.span (t : Set (Polynomial B))).minimalPrimes := by
      refine ⟨⟨inferInstance, ?_⟩, fun Q hQ hQP => ?_⟩
      · rw [Ideal.span_le]
        intro y hy
        simp only [t, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe] at hy
        rcases hy with rfl | ⟨x, hx, rfl⟩
        · exact hXP
        · have hxq : x ∈ q := hs.1.2 (Ideal.subset_span hx)
          simpa using hxq
      · obtain ⟨hQp, htQ⟩ := hQ
        have hXQ : (Polynomial.X : Polynomial B) ∈ Q := htQ (Ideal.subset_span (by simp [t]))
        have hsQ : Ideal.span (s : Set B) ≤ Q.comap Polynomial.C := by
          rw [Ideal.span_le]
          intro x hx
          exact htQ (Ideal.subset_span (by
            simp only [t, Finset.coe_insert, Finset.coe_image]
            exact Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
        have hle : Q.comap Polynomial.C ≤ q := hCP ▸ Ideal.comap_mono hQP
        have hq : q ≤ Q.comap Polynomial.C := hs.2 ⟨Ideal.comap_isPrime _ _, hsQ⟩ hle
        exact heightEvalZero_poly_le hXQ hq
    calc (q.comap (Polynomial.evalRingHom 0)).height ≤ t.card :=
          Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
      _ ≤ s.card + 1 := by
          have h1 := Finset.card_insert_le Polynomial.X (s.image Polynomial.C)
          have h2 := Finset.card_image_le (s := s) (f := Polynomial.C)
          exact_mod_cast h1.trans (Nat.add_le_add_right h2 1)
      _ = q.height + 1 := by rw [hcard]
  · have hcomap : (q.map (Polynomial.C : B →+* Polynomial B)).comap Polynomial.C = q := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_C_iff]
      constructor
      · intro h
        simpa using h 0
      · intro h n
        rw [Polynomial.coeff_C]
        split_ifs
        · exact h
        · exact q.zero_mem
    have : (q.map (Polynomial.C : B →+* Polynomial B)).LiesOver q :=
      ⟨by rw [Ideal.under_def, Polynomial.algebraMap_eq]; exact hcomap.symm⟩
    have hlt : q.map (Polynomial.C : B →+* Polynomial B) < q.comap (Polynomial.evalRingHom 0) := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [Ideal.map_le_iff_le_comap, hCP]
      · intro h
        have hX0 : (Polynomial.X : Polynomial B) ∈ q.map Polynomial.C := h ▸ hXP
        rw [Ideal.mem_map_C_iff] at hX0
        have h1 := hX0 1
        rw [Polynomial.coeff_X_one] at h1
        exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one q).2 h1)
    have hQ0 : q.height ≤ (q.map (Polynomial.C : B →+* Polynomial B)).height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q (q.map Polynomial.C)]
      exact le_self_add
    calc q.height + 1 ≤ (q.map (Polynomial.C : B →+* Polynomial B)).height + 1 := by gcongr
      _ ≤ (q.comap (Polynomial.evalRingHom 0)).height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

end Poly

section MvPoly

variable {A : Type u} [CommRing A]

private theorem heightEvalZero_eval_eq_coeff {σ : Type*} (f : MvPolynomial σ A) :
    MvPolynomial.eval (fun _ : σ => (0 : A)) f = f.coeff 0 := by
  rw [MvPolynomial.eval_zero']
  rfl

private theorem heightEvalZero_eval_succ (a : ℕ) (f : MvPolynomial (Fin (a + 1)) A) :
    MvPolynomial.eval (fun _ : Fin (a + 1) => (0 : A)) f =
      MvPolynomial.eval (fun _ : Fin a => (0 : A)) (Polynomial.eval 0 (MvPolynomial.finSuccEquiv A a f)) := by
  have h : MvPolynomial.eval (fun _ : Fin (a + 1) => (0 : A)) =
      ((MvPolynomial.eval (fun _ : Fin a => (0 : A))).comp (Polynomial.evalRingHom 0)).comp
        (MvPolynomial.finSuccEquiv A a).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun h f

private theorem heightEvalZero_comap_succ (𝔭 : Ideal A) (a : ℕ) :
    𝔭.comap (MvPolynomial.eval (fun _ : Fin (a + 1) => (0 : A))) =
      ((𝔭.comap (MvPolynomial.eval (fun _ : Fin a => (0 : A)))).comap (Polynomial.evalRingHom 0)).comap
        (MvPolynomial.finSuccEquiv A a).toRingEquiv := by
  ext f
  simp only [Ideal.mem_comap, Polynomial.coe_evalRingHom]
  rw [heightEvalZero_eval_succ]
  rfl

theorem heightEvalZero_comap [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime] (a : ℕ) :
    (𝔭.comap (MvPolynomial.eval (fun _ : Fin a => (0 : A)))).height = 𝔭.height + a := by
  induction a with
  | zero =>
    have hinj : Function.Injective (MvPolynomial.eval (fun _ : Fin 0 => (0 : A))) := by
      intro f g hfg
      rw [heightEvalZero_eval_eq_coeff, heightEvalZero_eval_eq_coeff] at hfg
      rw [MvPolynomial.eq_C_of_isEmpty f, MvPolynomial.eq_C_of_isEmpty g, hfg]
    have hsurj : Function.Surjective (MvPolynomial.eval (fun _ : Fin 0 => (0 : A))) :=
      fun r => ⟨MvPolynomial.C r, by simp⟩
    let e := RingEquiv.ofBijective (MvPolynomial.eval (fun _ : Fin 0 => (0 : A))) ⟨hinj, hsurj⟩
    have he : 𝔭.comap (MvPolynomial.eval (fun _ : Fin 0 => (0 : A))) = 𝔭.comap e := by
      ext f
      rfl
    rw [he, RingEquiv.height_comap]
    simp
  | succ a ih =>
    rw [heightEvalZero_comap_succ, RingEquiv.height_comap, heightEvalZero_poly, ih]
    push_cast
    rw [add_assoc]

theorem heightEvalZero_sup_eq (𝔭 : Ideal A) (a : ℕ) :
    Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) =
      𝔭.comap (MvPolynomial.eval (fun _ : Fin a => (0 : A))) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa using hx
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
  · intro f hf
    have h0 : f.coeff 0 ∈ 𝔭 := by
      rw [Ideal.mem_comap, heightEvalZero_eval_eq_coeff] at hf
      exact hf
    have h1 : f - MvPolynomial.C (f.coeff 0) ∈
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C] at hm
        simp at hm
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      exact ⟨i, Set.mem_univ _, by simpa using hi⟩
    have h2 : MvPolynomial.C (f.coeff 0) ∈ Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 :=
      Ideal.mem_map_of_mem _ h0
    simpa using Ideal.add_mem _ (Ideal.mem_sup_right h1) (Ideal.mem_sup_left h2)

theorem heightEvalZero_height {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (a : ℕ) :
    (Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).height = 𝔭.height + a := by
  rw [heightEvalZero_sup_eq, heightEvalZero_comap]

end MvPoly

end LargeCharacteristic.Mixed

