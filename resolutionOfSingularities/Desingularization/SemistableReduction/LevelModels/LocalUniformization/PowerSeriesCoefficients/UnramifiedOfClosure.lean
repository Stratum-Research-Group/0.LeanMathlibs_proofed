import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
universe u
variable {R₀ B P A₀ : Type u} [CommRing R₀] [CommRing B] [CommRing P] [CommRing A₀]

theorem formallyUnramified_of_closure_eq_top (u : R₀ →+* B) (ι : P →+* A₀) (ρ : A₀ →+* B) (W : Set B)
    (hι : ι.FormallyUnramified) (hW : ∀ w ∈ W, ∃ e, u e * w = 1)
    (hP : ∀ p, ρ (ι p) ∈ Subring.closure (Set.range u ∪ W))
    (hgen : ∀ b, b ∈ Subring.closure (Set.range u ∪ W ∪ Set.range ρ)) : u.FormallyUnramified := by
  letI := u.toAlgebra
  show Algebra.FormallyUnramified R₀ B
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro D _ _ I hI g₁ g₂ he
  have hE : Subring.closure (Set.range u ∪ W) ≤ (AlgHom.equalizer g₁ g₂).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨e, rfl⟩ | hx)
    · show g₁ (u e) = g₂ (u e)
      exact (g₁.commutes e).trans (g₂.commutes e).symm
    · show g₁ x = g₂ x
      obtain ⟨e, he⟩ := hW x hx
      have h1 : g₁ (u e) * g₁ x = 1 := by rw [← map_mul, he, map_one]
      have h2 : g₂ (u e) * g₂ x = 1 := by rw [← map_mul, he, map_one]
      have h3 : g₁ (u e) = g₂ (u e) := (g₁.commutes e).trans (g₂.commutes e).symm
      calc g₁ x = g₁ x * (g₂ (u e) * g₂ x) := by rw [h2, mul_one]
        _ = (g₁ (u e) * g₁ x) * g₂ x := by rw [h3]; ring
        _ = g₂ x := by rw [h1, one_mul]
  have hρ : ∀ a, g₁ (ρ a) = g₂ (ρ a) := by
    letI : Algebra P A₀ := ι.toAlgebra
    haveI : Algebra.FormallyUnramified P A₀ := hι
    letI : Algebra P D := ((g₁.toRingHom.comp ρ).comp ι).toAlgebra
    let f₁ : A₀ →ₐ[P] D := { (g₁.toRingHom.comp ρ) with commutes' := fun p => rfl }
    let f₂ : A₀ →ₐ[P] D := { (g₂.toRingHom.comp ρ) with
      commutes' := fun p => (hE (hP p) : g₁ (ρ (ι p)) = g₂ (ρ (ι p))).symm }
    have : f₁ = f₂ := by
      apply Algebra.FormallyUnramified.comp_injective I hI
      ext a
      exact AlgHom.congr_fun he (ρ a)
    exact fun a => AlgHom.congr_fun this a
  ext b
  have hall : Subring.closure (Set.range u ∪ W ∪ Set.range ρ) ≤
      (AlgHom.equalizer g₁ g₂).toSubring := by
    rw [Subring.closure_le]
    rintro x ((hx | hx) | ⟨a, rfl⟩)
    · exact hE (Subring.subset_closure (Or.inl hx))
    · exact hE (Subring.subset_closure (Or.inr hx))
    · exact hρ a
  exact hall (hgen b)

theorem finiteType_of_closure_eq_top (u : R₀ →+* B) (ι : P →+* A₀) (ρ : A₀ →+* B) (W : Set B)
    (hι : ι.FiniteType) (hWf : W.Finite)
    (hP : ∀ p, ρ (ι p) ∈ Subring.closure (Set.range u ∪ W))
    (hgen : ∀ b, b ∈ Subring.closure (Set.range u ∪ W ∪ Set.range ρ)) : u.FiniteType := by
  letI := u.toAlgebra
  letI : Algebra P A₀ := ι.toAlgebra
  obtain ⟨s, hs⟩ := (hι : Algebra.FiniteType P A₀).out
  classical
  refine ⟨⟨hWf.toFinset ∪ s.image ρ, ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  set Sa := Algebra.adjoin R₀ ((hWf.toFinset ∪ s.image ρ : Finset B) : Set B)
  have hE : Subring.closure (Set.range u ∪ W) ≤ Sa.toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨e, rfl⟩ | hx)
    · exact Sa.algebraMap_mem e
    · exact Algebra.subset_adjoin (by simp [hx])
  have hρ : ∀ a, ρ a ∈ Sa := by
    intro a
    have ha : a ∈ Algebra.adjoin P (s : Set A₀) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (by
        simp only [Finset.coe_union, Finset.coe_image]
        exact Or.inr ⟨x, hx, rfl⟩)
    | algebraMap p => exact hE (hP p)
    | add x y _ _ hx hy => rw [map_add]; exact Sa.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Sa.mul_mem hx hy
  have hall : Subring.closure (Set.range u ∪ W ∪ Set.range ρ) ≤ Sa.toSubring := by
    rw [Subring.closure_le]
    rintro x ((hx | hx) | ⟨a, rfl⟩)
    · exact hE (Subring.subset_closure (Or.inl hx))
    · exact hE (Subring.subset_closure (Or.inr hx))
    · exact hρ a
  exact hall (hgen b)

open scoped TensorProduct in
theorem exists_sum_mul_eq_one_of_formallyUnramified (ι : P →+* A₀) (hι : ι.FormallyUnramified) (hft : ι.FiniteType) :
    ∃ S : Finset (A₀ × A₀), (∑ x ∈ S, x.1 * x.2 = 1) ∧ ∀ {D : Type u} [CommRing D] [IsDomain D]
      (α β : A₀ →+* D), (∀ p, α (ι p) = β (ι p)) → (∑ x ∈ S, α x.1 * β x.2) ≠ 0 → α = β := by
  letI : Algebra P A₀ := ι.toAlgebra
  haveI : Algebra.FormallyUnramified P A₀ := hι
  haveI : Algebra.FiniteType P A₀ := hft
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Algebra.FormallyUnramified.elem P A₀)
  refine ⟨S, ?_, ?_⟩
  · have := Algebra.FormallyUnramified.lmul_elem (R := P) (S := A₀)
    rw [hS, map_sum] at this
    simpa [Algebra.TensorProduct.lmul'_apply_tmul] using this
  · intro D _ _ α β hαβ hne
    letI : Algebra P D := (α.comp ι).toAlgebra
    let αₐ : A₀ →ₐ[P] D := { α with commutes' := fun p => rfl }
    let βₐ : A₀ →ₐ[P] D := { β with commutes' := fun p => (hαβ p).symm }
    let φ := Algebra.TensorProduct.productMap αₐ βₐ
    have hφ : φ (Algebra.FormallyUnramified.elem P A₀) = ∑ x ∈ S, α x.1 * β x.2 := by
      rw [hS, map_sum]; rfl
    ext a
    have h0 := congrArg φ (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := P) a)
    rw [map_mul, map_sub, hφ, map_zero] at h0
    have h1 : φ ((1 : A₀) ⊗ₜ[P] a) = β a := by
      show αₐ 1 * βₐ a = β a; simp [αₐ, βₐ]
    have h2 : φ (a ⊗ₜ[P] (1 : A₀)) = α a := by
      show αₐ a * βₐ 1 = α a; simp [αₐ, βₐ]
    rw [h1, h2] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hne

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
