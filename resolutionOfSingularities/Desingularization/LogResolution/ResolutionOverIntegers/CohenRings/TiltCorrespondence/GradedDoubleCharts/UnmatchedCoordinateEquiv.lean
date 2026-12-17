import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MatchedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnmatchedCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

variable (σ₁ J₁) in
def unmatchedCoordEquiv (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) :
    {l₁ // l₁ ∉ J₁} ≃ {l : Fin zc.n // l ∉ matchedCoords J₁ σ₁} ⊕ Fin (e₁ + e₂) :=
  (Equiv.subtypeEquiv (q := fun x => σ₁.symm x ∉ J₁) σ₁ (fun l₁ => by simp)).trans
    (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight (fun l => by simp [matchedCoords]))
      (Equiv.subtypeUnivEquiv hr)))

theorem unmatchedCoordEquiv_of_inl (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) (n : {l₁ // l₁ ∉ J₁}) (l : Fin zc.n)
    (h : σ₁ n.1 = Sum.inl l) : ∃ hl, unmatchedCoordEquiv J₁ σ₁ hr n = Sum.inl ⟨l, hl⟩ := by
  have hl : l ∉ matchedCoords J₁ σ₁ := by
    simp only [matchedCoords, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← h, Equiv.symm_apply_apply]; exact n.2
  refine ⟨hl, ?_⟩
  simp only [unmatchedCoordEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  have e : (⟨σ₁ n.1, by simpa using n.2⟩ : {x // σ₁.symm x ∉ J₁}) = ⟨Sum.inl l, by rw [← h]; simpa using n.2⟩ :=
    Subtype.ext h
  rw [e]; rfl

theorem unmatchedCoordEquiv_of_inr (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) (n : {l₁ // l₁ ∉ J₁}) (k : Fin (e₁ + e₂))
    (h : σ₁ n.1 = Sum.inr k) : unmatchedCoordEquiv J₁ σ₁ hr n = Sum.inr k := by
  simp only [unmatchedCoordEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  have e : (⟨σ₁ n.1, by simpa using n.2⟩ : {x // σ₁.symm x ∉ J₁}) = ⟨Sum.inr k, hr k⟩ := Subtype.ext h
  rw [e]; rfl

theorem symm_inr_not_mem_of_subset_logCoords (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs) :
    ∀ k, σ₁.symm (Sum.inr k) ∉ J₁ := by
  intro k hk
  obtain ⟨l', hl', -⟩ := (hσ₁x _).1 (hJ₁ hk)
  simp at hl'

variable (σ₁ σ₂ σ₃ J₁) in
noncomputable def coordEquiv (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) :
    Fin zh.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ matchedCoords J₁ σ₁} ⊕ {i // i ∈ I} ⊕ Fin (e₁ + e₂ + (e₃ + e₄)) :=
  σ₃.trans ((Equiv.sumCongr (σ₂.trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (unmatchedCoordEquiv J₁ σ₁ hr) (Equiv.refl _)))) (Equiv.refl _)).trans (sumReassocEquiv _ _ _ _ _))

theorem coordEquiv_of_inl (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {l₂ : Fin zc₂.n} (h3 : σ₃ l = Sum.inl l₂) :
    coordEquiv J₁ σ₁ σ₂ σ₃ hr l =
      sumReassocEquiv _ _ _ _ _ (Sum.inl (Sum.map id (Sum.map (unmatchedCoordEquiv J₁ σ₁ hr) id) (σ₂ l₂))) := by
  simp only [coordEquiv, Equiv.trans_apply, h3, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]; rfl

theorem coordEquiv_of_inr (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {k : Fin (e₃ + e₄)} (h3 : σ₃ l = Sum.inr k) :
    coordEquiv J₁ σ₁ σ₂ σ₃ hr l = Sum.inr (Sum.inr (Sum.inr (finSumFinEquiv (Sum.inr k)))) := by
  simp only [coordEquiv, Equiv.trans_apply, h3, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]; rfl

theorem coordEquiv_of_inl_of_inl (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {l₂ : Fin zc₂.n} {i : Fin r}
    (h3 : σ₃ l = Sum.inl l₂) (h2 : σ₂ l₂ = Sum.inl i) : coordEquiv J₁ σ₁ σ₂ σ₃ hr l = Sum.inl i := by
  rw [coordEquiv_of_inl hr h3, h2]; rfl

theorem coordEquiv_of_inl_of_inr_inr (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {l₂ : Fin zc₂.n} {i : {i // i ∈ I}}
    (h3 : σ₃ l = Sum.inl l₂) (h2 : σ₂ l₂ = Sum.inr (Sum.inr i)) :
    coordEquiv J₁ σ₁ σ₂ σ₃ hr l = Sum.inr (Sum.inr (Sum.inl i)) := by
  rw [coordEquiv_of_inl hr h3, h2]; rfl

theorem exists_coordEquiv_of_inl_of_inr_inl_of_inl (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {l₂ : Fin zc₂.n} {n : {l₁ // l₁ ∉ J₁}}
    {l' : Fin zc.n} (h3 : σ₃ l = Sum.inl l₂) (h2 : σ₂ l₂ = Sum.inr (Sum.inl n)) (h1 : σ₁ n.1 = Sum.inl l') :
    ∃ hl, coordEquiv J₁ σ₁ σ₂ σ₃ hr l = Sum.inr (Sum.inl ⟨l', hl⟩) := by
  obtain ⟨hl, ht⟩ := unmatchedCoordEquiv_of_inl hr n l' h1
  refine ⟨hl, ?_⟩
  rw [coordEquiv_of_inl hr h3, h2]; simp only [Sum.map_inr, Sum.map_inl, ht]; rfl

theorem coordEquiv_of_inl_of_inr_inl_of_inr (hr : ∀ k, σ₁.symm (Sum.inr k) ∉ J₁) {l : Fin zh.n} {l₂ : Fin zc₂.n} {n : {l₁ // l₁ ∉ J₁}}
    {k : Fin (e₁ + e₂)} (h3 : σ₃ l = Sum.inl l₂) (h2 : σ₂ l₂ = Sum.inr (Sum.inl n)) (h1 : σ₁ n.1 = Sum.inr k) :
    coordEquiv J₁ σ₁ σ₂ σ₃ hr l = Sum.inr (Sum.inr (Sum.inr (finSumFinEquiv (Sum.inl k)))) := by
  rw [coordEquiv_of_inl hr h3, h2]; simp only [Sum.map_inr, Sum.map_inl, unmatchedCoordEquiv_of_inr hr n k h1]; rfl

end

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

theorem exists_composite_coordEquiv_and_ringHom (hι : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)))
    (m₁ : ∀ x ∈ zc.A, algebraMap K K₁ x ∈ zc₁.A) (m₂ : ∀ x ∈ zc₁.A, algebraMap K₁ K₂ x ∈ zc₂.A)
    (m₃ : ∀ x ∈ zc₂.A, algebraMap K₂ K₃ x ∈ zh.A)
    (Φ₁ : zc.S →+* zc₁.S) (Φ₂ : zc₁.S →+* zc₂.S) (Φ₃ : zc₂.S →+* zh.S)
    (h1t : ∀ l l', σ₁ l = Sum.inl l' → Φ₁ (zc.C.coord l') = zc₁.C.coord l)
    (h1z : ∀ l k, σ₁ l = Sum.inr k → ∃ x : zc₁.A, (x : K₁) = f k ∧ zc₁.fch.ι x = Ideal.Quotient.mk _ (zc₁.C.coord l))
    (h1m : ∀ (a : zc.A) (x : zc₁.A) (s₀ : zc.S), (x : K₁) = algebraMap K K₁ (a : K) →
      zc.fch.ι a = Ideal.Quotient.mk _ s₀ → zc₁.fch.ι x = Ideal.Quotient.mk _ (Φ₁ s₀))
    (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs)
    (h2X : ∀ l i, σ₂ l = Sum.inl i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₂ l = X i)
    (h2t : ∀ l (l' : {l // l ∉ J₁}), σ₂ l = Sum.inr (Sum.inl l') → Φ₂ (zc₁.C.coord l'.1) = zc₂.C.coord l)
    (h2l : ∀ l (i : {i // i ∈ I}), σ₂ l = Sum.inr (Sum.inr i) →
      ∃ x : zc₂.A, (x : K₂) = lam i.1 ∧ zc₂.fch.ι x = Ideal.Quotient.mk _ (zc₂.C.coord l))
    (h2m : ∀ (a : zc₁.A) (x : zc₂.A) (s₀ : zc₁.S), (x : K₂) = algebraMap K₁ K₂ (a : K₁) →
      zc₁.fch.ι a = Ideal.Quotient.mk _ s₀ → zc₂.fch.ι x = Ideal.Quotient.mk _ (Φ₂ s₀))
    (h2x : ∀ l, l ∈ zc₂.C.xs ↔ ∃ i, σ₂ l = Sum.inl i) (h2α : ∀ l i, σ₂ l = Sum.inl i → zc₂.C.α l = α i)
    (h3t : ∀ l l', σ₃ l = Sum.inl l' → Φ₃ (zc₂.C.coord l') = zh.C.coord l)
    (h3c : ∀ l l', σ₃ l = Sum.inl l' → l' ∈ zc₂.C.xs →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zh l = algebraMap K₂ K₃ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₂ l'))
    (h3z : ∀ l k, σ₃ l = Sum.inr k → ∃ x : zh.A, (x : K₃) = z k ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l))
    (h3m : ∀ (a : zc₂.A) (x : zh.A) (s₀ : zc₂.S), (x : K₃) = algebraMap K₂ K₃ (a : K₂) →
      zc₂.fch.ι a = Ideal.Quotient.mk _ s₀ → zh.fch.ι x = Ideal.Quotient.mk _ (Φ₃ s₀))
    (h3x : ∀ l, l ∈ zh.C.xs ↔ ∃ l', σ₃ l = Sum.inl l' ∧ l' ∈ zc₂.C.xs)
    (h3α : ∀ l l', σ₃ l = Sum.inl l' → zh.C.α l = zc₂.C.α l') :
    ∃ (σ : Fin zh.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ matchedCoords J₁ σ₁} ⊕ {i // i ∈ I} ⊕ Fin (e₁ + e₂ + (e₃ + e₄)))
      (Φ : zc.S →+* zh.S),
      (∀ l i, σ l = Sum.inl i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zh l = algebraMapFamily K₃ X i) ∧
      (∀ l (l' : {l : Fin zc.n // l ∉ matchedCoords J₁ σ₁}), σ l = Sum.inr (Sum.inl l') → Φ (zc.C.coord l'.1) = zh.C.coord l) ∧
      (∀ l (i : {i : Fin r // i ∈ I}), σ l = Sum.inr (Sum.inr (Sum.inl i)) →
        ∃ x : zh.A, (x : K₃) = algebraMapFamily K₃ lam i.1 ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l)) ∧
      (∀ l k, σ l = Sum.inr (Sum.inr (Sum.inr k)) →
        ∃ x : zh.A, (x : K₃) = fiberCoords K₂ f z k ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l)) ∧
      (∀ (a : zc.A) (x : zh.A) (s₀ : zc.S), (x : K₃) = ι (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
        zh.fch.ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
      (∀ l, l ∈ zh.C.xs ↔ ∃ i, σ l = Sum.inl i) ∧ (∀ l i, σ l = Sum.inl i → zh.C.α l = α i) := by
  have hr := symm_inr_not_mem_of_subset_logCoords hσ₁x hJ₁
  have up₃ : ∀ (x₂ : zc₂.A) (l : Fin zh.n) (l₂ : Fin zc₂.n), σ₃ l = Sum.inl l₂ →
      zc₂.fch.ι x₂ = Ideal.Quotient.mk _ (zc₂.C.coord l₂) →
      ∃ x : zh.A, (x : K₃) = algebraMap K₂ K₃ (x₂ : K₂) ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l) := by
    intro x₂ l l₂ h3 hx₂
    refine ⟨⟨algebraMap K₂ K₃ (x₂ : K₂), m₃ _ x₂.2⟩, rfl, ?_⟩
    rw [h3m x₂ _ _ rfl hx₂, h3t l l₂ h3]
  refine ⟨coordEquiv J₁ σ₁ σ₂ σ₃ hr, Φ₃.comp (Φ₂.comp Φ₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l i h
    rcases h3 : σ₃ l with l₂ | k
    · rcases h2 : σ₂ l₂ with i' | n | i'
      · rw [coordEquiv_of_inl_of_inl hr h3 h2] at h
        cases h
        rw [h3c l l₂ h3 ((h2x l₂).2 ⟨_, h2⟩), h2X l₂ _ h2]; rfl
      · rcases h1 : σ₁ n.1 with l' | k
        · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1; rw [e] at h; exact absurd h (by simp)
        · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h; exact absurd h (by simp)
      · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h; exact absurd h (by simp)
    · rw [coordEquiv_of_inr hr h3] at h; exact absurd h (by simp)
  · intro l l' h
    rcases h3 : σ₃ l with l₂ | k
    · rcases h2 : σ₂ l₂ with i' | n | i'
      · rw [coordEquiv_of_inl_of_inl hr h3 h2] at h; exact absurd h (by simp)
      · rcases h1 : σ₁ n.1 with l'' | k
        · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1
          rw [e] at h
          simp only [Sum.inr.injEq, Sum.inl.injEq] at h
          subst h
          show Φ₃ (Φ₂ (Φ₁ (zc.C.coord l''))) = zh.C.coord l
          rw [h1t n.1 l'' h1, h2t l₂ n h2, h3t l l₂ h3]
        · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h; exact absurd h (by simp)
      · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h; exact absurd h (by simp)
    · rw [coordEquiv_of_inr hr h3] at h; exact absurd h (by simp)
  · intro l i h
    rcases h3 : σ₃ l with l₂ | k
    · rcases h2 : σ₂ l₂ with i' | n | i'
      · rw [coordEquiv_of_inl_of_inl hr h3 h2] at h; exact absurd h (by simp)
      · rcases h1 : σ₁ n.1 with l' | k
        · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1; rw [e] at h; exact absurd h (by simp)
        · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h; exact absurd h (by simp)
      · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h
        simp only [Sum.inr.injEq, Sum.inl.injEq] at h
        subst h
        obtain ⟨x₂, hx₂, hι₂⟩ := h2l l₂ i' h2
        obtain ⟨x, hx, hιx⟩ := up₃ x₂ l l₂ h3 hι₂
        exact ⟨x, by rw [hx, hx₂]; rfl, hιx⟩
    · rw [coordEquiv_of_inr hr h3] at h; exact absurd h (by simp)
  · intro l k h
    rcases h3 : σ₃ l with l₂ | k₂
    · rcases h2 : σ₂ l₂ with i' | n | i'
      · rw [coordEquiv_of_inl_of_inl hr h3 h2] at h; exact absurd h (by simp)
      · rcases h1 : σ₁ n.1 with l' | k₁
        · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1; rw [e] at h; exact absurd h (by simp)
        · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h
          simp only [Sum.inr.injEq] at h
          subst h
          obtain ⟨x₁, hx₁, hι₁⟩ := h1z n.1 k₁ h1
          have hι₂ : zc₂.fch.ι ⟨algebraMap K₁ K₂ (x₁ : K₁), m₂ _ x₁.2⟩ = Ideal.Quotient.mk _ (zc₂.C.coord l₂) := by
            rw [h2m x₁ _ _ rfl hι₁, h2t l₂ n h2]
          obtain ⟨x, hx, hιx⟩ := up₃ _ l l₂ h3 hι₂
          refine ⟨x, ?_, hιx⟩
          rw [hx]; simp [fiberCoords, hx₁]
      · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h; exact absurd h (by simp)
    · rw [coordEquiv_of_inr hr h3] at h
      simp only [Sum.inr.injEq] at h
      subst h
      obtain ⟨x, hx, hιx⟩ := h3z l k₂ h3
      refine ⟨x, ?_, hιx⟩
      rw [hx]; simp [fiberCoords]
  · intro a x s₀ hx ha
    let a₁ : zc₁.A := ⟨algebraMap K K₁ (a : K), m₁ _ a.2⟩
    let a₂ : zc₂.A := ⟨algebraMap K₁ K₂ (a₁ : K₁), m₂ _ a₁.2⟩
    have e₁ := h1m a a₁ s₀ rfl ha
    have e₂ := h2m a₁ a₂ _ rfl e₁
    have e₃ := h3m a₂ x _ (by rw [hx, hι]; try rfl) e₂
    rw [e₃]; rfl
  · intro l
    rw [h3x l]
    constructor
    · rintro ⟨l₂, h3, hx₂⟩
      obtain ⟨i, h2⟩ := (h2x l₂).1 hx₂
      exact ⟨i, coordEquiv_of_inl_of_inl hr h3 h2⟩
    · rintro ⟨i, h⟩
      rcases h3 : σ₃ l with l₂ | k
      · rcases h2 : σ₂ l₂ with i' | n | i'
        · exact ⟨l₂, rfl, (h2x l₂).2 ⟨i', h2⟩⟩
        · rcases h1 : σ₁ n.1 with l' | k
          · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1; rw [e] at h; exact absurd h (by simp)
          · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h; exact absurd h (by simp)
        · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h; exact absurd h (by simp)
      · rw [coordEquiv_of_inr hr h3] at h; exact absurd h (by simp)
  · intro l i h
    rcases h3 : σ₃ l with l₂ | k
    · rcases h2 : σ₂ l₂ with i' | n | i'
      · rw [coordEquiv_of_inl_of_inl hr h3 h2] at h
        cases h
        rw [h3α l l₂ h3, h2α l₂ _ h2]
      · rcases h1 : σ₁ n.1 with l' | k
        · obtain ⟨hl, e⟩ := exists_coordEquiv_of_inl_of_inr_inl_of_inl hr h3 h2 h1; rw [e] at h; exact absurd h (by simp)
        · rw [coordEquiv_of_inl_of_inr_inl_of_inr hr h3 h2 h1] at h; exact absurd h (by simp)
      · rw [coordEquiv_of_inl_of_inr_inr hr h3 h2] at h; exact absurd h (by simp)
    · rw [coordEquiv_of_inr hr h3] at h; exact absurd h (by simp)

theorem exists_embedding_logCoords_eq_of_equiv {T : Type*} (σ : Fin zh.n ≃ Fin r ⊕ T) (Y : Fin r → K₃)
    (hc : ∀ l i, σ l = Sum.inl i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zh l = Y i) (hx : ∀ l, l ∈ zh.C.xs ↔ ∃ i, σ l = Sum.inl i)
    (hα : ∀ l i, σ l = Sum.inl i → zh.C.α l = α i) :
    ∃ e : Fin r ↪ Fin zh.n, zh.C.xs = Finset.univ.map e ∧
      ∀ i, ((zh.xA (e i) : zh.A) : K₃) = Y i ∧ zh.C.α (e i) = α i := by
  refine ⟨⟨fun i => σ.symm (Sum.inl i), by intro i i' h; exact Sum.inl_injective (σ.symm.injective h)⟩, ?_,
    fun i => ⟨?_, ?_⟩⟩
  · ext l
    rw [hx l, Finset.mem_map]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ _, show σ.symm (Sum.inl i) = l by rw [← hi, Equiv.symm_apply_apply]⟩
    · rintro ⟨i, -, rfl⟩; exact ⟨i, show σ (σ.symm (Sum.inl i)) = Sum.inl i by simp⟩
  · exact hc _ i (show σ (σ.symm (Sum.inl i)) = Sum.inl i by simp)
  · exact hα _ i (show σ (σ.symm (Sum.inl i)) = Sum.inl i by simp)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
