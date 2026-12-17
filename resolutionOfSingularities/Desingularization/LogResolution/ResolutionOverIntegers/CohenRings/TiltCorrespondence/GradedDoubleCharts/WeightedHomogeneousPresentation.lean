import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.WeightedHomogeneousPresentation
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.WeightedHomogeneousPresentation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial IsLocalRing
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {n : ℕ}

theorem exists_weightedHomogeneous_presentation (G : TorusGrading Λ K n) (A₀ : Subalgebra Λ K) (hinv : G.IsHomogeneous A₀) (hfg : A₀.FG) {r : ℕ}
    (Xs : Fin r → A₀) (wX : Fin r → Fin n → ℤ) (hX : ∀ i, (Xs i : K) ∈ G.pc (wX i)) {k : ℕ} (g : Fin k → A₀)
    (dg : Fin k → Fin n → ℤ) (hg : ∀ j, (g j : K) ∈ G.pc (dg j)) :
    ∃ (N₀ : ℕ) (w₀ : Fin r ⊕ Fin N₀ → (Fin n → ℤ)) (ψ₀ : PresentationRing Λ r N₀ →ₐ[Λ] A₀) (yv : Fin k → Fin N₀)
      (G₀ : Finset (PresentationRing Λ r N₀)),
      Function.Surjective ψ₀ ∧ (∀ i, ψ₀ (X (Sum.inl i)) = Xs i) ∧ (∀ i, w₀ (Sum.inl i) = wX i) ∧
      (∀ v, ((ψ₀ (X v) : A₀) : K) ∈ G.pc (w₀ v)) ∧
      RingHom.ker ψ₀.toRingHom = Ideal.span (G₀ : Set (PresentationRing Λ r N₀)) ∧
      (∀ g ∈ G₀, ∃ e, IsWeightedHomogeneous w₀ g e) ∧ Function.Injective yv ∧
      (∀ j, w₀ (Sum.inr (yv j)) = dg j) ∧ (∀ j, ψ₀ (X (Sum.inr (yv j))) = g j) := by
  classical
  obtain ⟨T, hTf, hTh, hTA⟩ := GradingProperties.exists_finite_isHomogeneous_adjoin_eq_of_fg G hinv hfg
  obtain ⟨m, f, hf⟩ := hTf.fin_embedding
  have hfT : ∀ j, f j ∈ T := fun j => hf ▸ Set.mem_range_self j
  have hfA : ∀ j, f j ∈ A₀ := fun j => hTA ▸ Algebra.subset_adjoin (hfT j)
  choose dT hdT using fun j => hTh (f j) (hfT j)
  let gens : Fin (k + m) → A₀ := Fin.append g fun j => ⟨f j, hfA j⟩
  let dY : Fin (k + m) → Fin n → ℤ := Fin.append dg dT
  let w₀ : Fin r ⊕ Fin (k + m) → Fin n → ℤ := Sum.elim wX dY
  let ψ₀ : PresentationRing Λ r (k + m) →ₐ[Λ] A₀ := aeval (Sum.elim Xs gens)
  have hψX : ∀ v, ψ₀ (X v) = Sum.elim Xs gens v := fun v => aeval_X _ _
  have hw : ∀ v, ((ψ₀ (X v) : A₀) : K) ∈ G.pc (w₀ v) := by
    intro v
    rw [hψX]
    rcases v with i | j
    · exact hX i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [gens, w₀, dY, Fin.append_left] using hg j
      · simpa [gens, w₀, dY, Fin.append_right] using hdT j
  have hsurj : Function.Surjective ψ₀ := by
    have key : ∀ x ∈ Algebra.adjoin Λ T, ∃ P, ((ψ₀ P : A₀) : K) = x := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ : x ∈ Set.range f := hf ▸ hx
        exact ⟨X (Sum.inr (Fin.natAdd k j)), by rw [hψX]; simp [gens, Fin.append_right]⟩
      | algebraMap c => exact ⟨C c, by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨P, hP⟩ := hx
        obtain ⟨Q, hQ⟩ := hy
        exact ⟨P + Q, by rw [map_add, Subalgebra.coe_add, hP, hQ]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨P, hP⟩ := hx
        obtain ⟨Q, hQ⟩ := hy
        exact ⟨P * Q, by rw [map_mul, Subalgebra.coe_mul, hP, hQ]⟩
    intro a
    obtain ⟨P, hP⟩ := key a (hTA ▸ a.2)
    exact ⟨P, Subtype.ext hP⟩
  obtain ⟨G₀, hG₀, hG₀h⟩ := exists_finset_weightedHomogeneous_span_ker G ψ₀ w₀ hw
  refine ⟨k + m, w₀, ψ₀, Fin.castAdd m, G₀, hsurj, fun i => by rw [hψX]; rfl, fun i => rfl, hw, hG₀, hG₀h,
    Fin.castAdd_injective k m, fun j => by simp [w₀, dY, Fin.append_left],
    fun j => by rw [hψX]; simp [gens, Fin.append_left]⟩

end

theorem natCast_ne_zero_of_maximalIdeal_eq_span_insert {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {m : ℕ} (p : ℕ) (t : Fin m → Λ)
    (hmax : maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t)))
    (hdim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)) : (p : Λ) ≠ 0 := by
  intro h0
  rw [h0, Ideal.span_insert_zero] at hmax
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Λ) (Set.finite_range t)
  have h2 : (Set.range t).ncard ≤ m := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal Λ
  rw [hdim, hmax] at h3
  have h4 : (Ideal.span (Set.range t)).spanFinrank ≤ m := h1.trans h2
  have h5 : m + 1 ≤ (Ideal.span (Set.range t)).spanFinrank := by exact_mod_cast h3
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.WeightedHomogeneousPresentation
