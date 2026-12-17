import Mathlib
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange

section
variable {R R' B B₁ : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B₁]
  (s : R →+* B) (s₁ : R' →+* B₁) (m : R →+* R') (β : B →+* B₁)

def IsGeneratedByMapCoeffsAndPolynomials : Prop := ∀ T : Subring B₁, (∀ b, β b ∈ T) → (∀ r, s₁ r ∈ T) → T = ⊤

theorem formallyUnramified_of_comp_eq (hc : β.comp s = s₁.comp m) (hs : s.FormallyUnramified) (hg : IsGeneratedByMapCoeffsAndPolynomials s₁ β) :
    s₁.FormallyUnramified := by
  letI := s₁.toAlgebra
  show Algebra.FormallyUnramified R' B₁
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI g₁ g₂ e
  letI : Algebra R C := ((algebraMap R' C).comp m).toAlgebra
  letI := s.toAlgebra
  haveI : Algebra.FormallyUnramified R B := hs
  have hcr : ∀ r, β (s r) = s₁ (m r) := fun r => RingHom.congr_fun hc r
  have c₁ : ∀ r, g₁.toRingHom.comp β (algebraMap R B r) = algebraMap R C r := fun r => by
    show g₁ (β (s r)) = algebraMap R' C (m r)
    rw [hcr]; exact g₁.commutes (m r)
  have c₂ : ∀ r, g₂.toRingHom.comp β (algebraMap R B r) = algebraMap R C r := fun r => by
    show g₂ (β (s r)) = algebraMap R' C (m r)
    rw [hcr]; exact g₂.commutes (m r)
  let h₁ : B →ₐ[R] C := AlgHom.mk (g₁.toRingHom.comp β) c₁
  let h₂ : B →ₐ[R] C := AlgHom.mk (g₂.toRingHom.comp β) c₂
  have hh : h₁ = h₂ := by
    apply Algebra.FormallyUnramified.comp_injective I hI
    ext b
    exact AlgHom.congr_fun e (β b)
  have hT := hg (RingHom.eqLocus g₁.toRingHom g₂.toRingHom) (fun b => AlgHom.congr_fun hh b)
    (fun r => by show g₁ (s₁ r) = g₂ (s₁ r); exact (g₁.commutes r).trans (g₂.commutes r).symm)
  ext x
  have : x ∈ RingHom.eqLocus g₁.toRingHom g₂.toRingHom := by rw [hT]; trivial
  exact this

theorem finiteType_of_comp_eq (hc : β.comp s = s₁.comp m) (hs : s.FiniteType) (hg : IsGeneratedByMapCoeffsAndPolynomials s₁ β) :
    s₁.FiniteType := by
  classical
  letI := s.toAlgebra
  haveI : Algebra.FiniteType R B := hs
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R B).FG)
  letI := s₁.toAlgebra
  show Algebra.FiniteType R' B₁
  refine ⟨⟨G.image β, ?_⟩⟩
  have hcr : ∀ r, β (s r) = s₁ (m r) := fun r => RingHom.congr_fun hc r
  have hT := hg (Algebra.adjoin R' ((G.image β : Finset B₁) : Set B₁)).toSubring (fun b => by
      have hb : b ∈ Algebra.adjoin R (G : Set B) := by rw [hG]; trivial
      induction hb using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (by simpa using ⟨x, hx, rfl⟩)
      | algebraMap r =>
        show β (s r) ∈ _
        rw [hcr]; exact Subalgebra.algebraMap_mem _ (m r)
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy)
    (fun r => Subalgebra.algebraMap_mem _ r)
  rw [eq_top_iff]
  intro x _
  have : x ∈ (Algebra.adjoin R' ((G.image β : Finset B₁) : Set B₁)).toSubring := by rw [hT]; trivial
  exact this

theorem exists_mul_sub_mem_of_comp_eq (hc : β.comp s = s₁.comp m) (hg : IsGeneratedByMapCoeffsAndPolynomials s₁ β) (Z : Set B)
    (hs : ∀ q : Ideal B, q.IsPrime → (∀ b ∈ Z, b ∈ q) → ∀ b : B, ∃ n d, s d ∉ q ∧ s d * b - s n ∈ q)
    (q₁ : Ideal B₁) (hq : q₁.IsPrime) (hZ : ∀ b ∈ Z, β b ∈ q₁) :
    ∀ b : B₁, ∃ n d, s₁ d ∉ q₁ ∧ s₁ d * b - s₁ n ∈ q₁ := by
  have hcr : ∀ r, β (s r) = s₁ (m r) := fun r => RingHom.congr_fun hc r
  let T : Subring B₁ :=
    { carrier := {b | ∃ n d, s₁ d ∉ q₁ ∧ s₁ d * b - s₁ n ∈ q₁}
      mul_mem' := by
        rintro x y ⟨n, d, hd, e⟩ ⟨n', d', hd', e'⟩
        refine ⟨n * n', d * d', by rw [map_mul]; exact hq.mul_notMem hd hd', ?_⟩
        have : s₁ (d * d') * (x * y) - s₁ (n * n') =
          (s₁ d * x - s₁ n) * (s₁ d' * y) + s₁ n * (s₁ d' * y - s₁ n') := by rw [map_mul, map_mul]; ring
        rw [this]
        exact q₁.add_mem (q₁.mul_mem_right _ e) (q₁.mul_mem_left _ e')
      one_mem' := ⟨1, 1, by rw [map_one]; exact (Ideal.ne_top_iff_one _).mp hq.ne_top, by simp⟩
      add_mem' := by
        rintro x y ⟨n, d, hd, e⟩ ⟨n', d', hd', e'⟩
        refine ⟨n * d' + d * n', d * d', by rw [map_mul]; exact hq.mul_notMem hd hd', ?_⟩
        have : s₁ (d * d') * (x + y) - s₁ (n * d' + d * n') =
          (s₁ d * x - s₁ n) * s₁ d' + s₁ d * (s₁ d' * y - s₁ n') := by
            rw [map_add, map_mul, map_mul, map_mul]; ring
        rw [this]
        exact q₁.add_mem (q₁.mul_mem_right _ e) (q₁.mul_mem_left _ e')
      zero_mem' := ⟨0, 1, by rw [map_one]; exact (Ideal.ne_top_iff_one _).mp hq.ne_top, by simp⟩
      neg_mem' := by
        rintro x ⟨n, d, hd, e⟩
        refine ⟨-n, d, hd, ?_⟩
        have : s₁ d * -x - s₁ (-n) = -(s₁ d * x - s₁ n) := by rw [map_neg]; ring
        rw [this]; exact q₁.neg_mem_iff.mpr e }
  have hT := hg T (fun b => by
      obtain ⟨n, d, hd, e⟩ := hs (q₁.comap β) (Ideal.comap_isPrime _ _) (fun b hb => hZ b hb) b
      refine ⟨m n, m d, by rw [← hcr]; exact hd, ?_⟩
      rw [← hcr, ← hcr, ← map_mul, ← map_sub]; exact e)
    (fun r => ⟨r, 1, by rw [map_one]; exact (Ideal.ne_top_iff_one _).mp hq.ne_top, by simp⟩)
  intro b
  have : b ∈ T := by rw [hT]; trivial
  exact this

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierBaseChange
