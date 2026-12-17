import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.SplittingCoordinate
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

def trivialSplitting (p : ℕ) {κ : Type u} [Field κ] {m n : ℕ} (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) :
    Prop :=
  ∃ (r e : ℕ) (T' : Tower κ m (r + e)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), r + e = n ∧
    IsAnisotropic p d α ∧ (∀ l, T.IsCharacteristic (T'.ξ (Fin.castAdd e l))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T'.image R = T.image R ∧ ∀ g ∈ T.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T'.ξ (Fin.castAdd e l))

section
variable {p : ℕ} {κ : Type u} [Field κ] {m : ℕ}

theorem splits_trivial {n : ℕ} (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ)
    (h : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.image R, aeval (entry g) c = 0) :
    trivialSplitting p T c := by
  obtain ⟨T', hIm, -⟩ := cast_eq (show n = 0 + n by omega) T
  refine ⟨0, n, T', fun l => l.elim0, fun l => l.elim0, by omega, isAnisotropic_length_zero _ _,
    fun l => l.elim0, fun R _ _ => ⟨hIm R, fun g hg => ?_⟩⟩
  rw [h R g hg, addOne_length_zero]

theorem splits_of_mem_range {a b : ℕ} (hab : a = b) {T : Tower κ m a} {T₂ : Tower κ m b}
    (h : ∀ (R : Type u) [CommRing R] [Algebra κ R], T₂.image R = T.image R)
    {c : MvPolynomial (Fin m × Fin m) κ} (hs : trivialSplitting p T c) : trivialSplitting p T₂ c := by
  obtain ⟨r, e, T', d, α, hdim, han, hch, hIm⟩ := hs
  refine ⟨r, e, T', d, α, by omega, han, fun l => charpoly_of_range T (fun R _ _ => h R) (hch l),
    fun R _ _ => ⟨(hIm R).1.trans (h R).symm, fun g hg => (hIm R).2 g (by rw [← h R]; exact hg)⟩⟩

end

section
variable {p : ℕ} {κ : Type u} [Field κ] {m : ℕ}

theorem splits_succ (hp : p.Prime) [CharP κ p] (hPA : IsAnisotropicPolynomial.{u} p) (hNF : additiveNormalForm.{u} p)
    (hCL : lowerCocycle.{u} p) {n : ℕ} (T : Tower κ m (1 + n)) (T₁ : Tower κ m n)
    (hT₁ : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      T₁.image R = {g ∈ T.image R | ∀ l : Fin 1, aeval (entry g) (T.ξ (Fin.castAdd n l)) = 0})
    (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacteristic c) (ih : trivialSplitting p T₁ c) : trivialSplitting p T c := by
  obtain ⟨r, e', T₁', d, α, hdim, han, hch, hIm⟩ := ih
  have hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
      g ∈ T₁'.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0 := by
    intro R _ _ g
    rw [(hIm R).1, hT₁ R]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 0⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun l => by rw [Subsingleton.elim l 0]; exact h2⟩
  have hch' : ∀ l, T₁'.IsCharacteristic (T₁'.ξ (Fin.castAdd e' l)) := fun l =>
    charpoly_of_range T₁ (fun R _ _ => (hIm R).1) (hch l)
  have hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁'.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T₁'.ξ (Fin.castAdd e' l)) :=
    fun R _ _ g hg => (hIm R).2 g (by rw [← (hIm R).1]; exact hg)
  obtain ⟨e, he0, he⟩ := firstCoord_pow_charP T T₁' hsub hch' c hc d α hc1 hp hCL han
  have hV := charP_eq T T₁' hsub c hc d α hc1 hp hPA han e he
  obtain ⟨T₀, hξ0, hIm0⟩ := exists_term_zero T T₁' hsub e he0 hV
  have hch0 : ∀ i, T₀.IsCharacteristic (T₀.ξ (Fin.castAdd e' i)) := fun i => by
    rw [hξ0, quotientGenerator, Fin.append_left]; exact charpoly_of_range T (fun R _ _ => hIm0 R) (hV i)
  by_cases hnz : ∃ l i, i ≤ quotientDifferential T c d α (p := p) e l ∧ quotientLeadingCoeff T c d α (p := p) e l i ≠ 0
  swap
  · apply splits_trivial
    intro R _ _ g hg
    rw [map_sigma T T₁' hsub c hc d α hc1 hp hPA han e he hg]
    push_neg at hnz
    simp only [addOne]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
    rw [hnz l i (by simp at hi; omega), map_zero, zero_mul]
  obtain ⟨r₂, e₂, ψ, ψ', d', α', -, hrs, han', h1, h2, hR⟩ := hNF κ (r + 1) _ _ hnz
  obtain ⟨T', hIm', hξ'⟩ := firstCoord_change T₀ hch0 ψ ψ' h1 h2 (fun R _ _ y y' i => (hR R y y').1 i)
  obtain ⟨T'', hIm'', hξ''⟩ := cast_eq (show r₂ + e₂ + e' = r₂ + (e₂ + e') by omega) T'
  have hev : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r₂),
      aeval (entry g) (T''.ξ (Fin.castAdd (e₂ + e') l)) =
        aeval (fun k => aeval (entry g) (quotientSubspace T T₁' e k)) (ψ (Fin.castAdd e₂ l)) := by
    intro R _ _ g l
    rw [hξ'', hξ']
    have : Fin.cast (show r₂ + e₂ + e' = r₂ + (e₂ + e') by omega).symm (Fin.castAdd (e₂ + e') l) =
        Fin.castAdd e' (Fin.castAdd e₂ l) := Fin.ext rfl
    rw [this, eval_xi_C_left]
    simp only [hξ0, quotientGenerator, Fin.append_left]
  refine ⟨r₂, e₂ + e', T'', d', α', by omega, han', fun l => ?_, fun R _ _ => ⟨?_, fun g hg => ?_⟩⟩
  · intro R _ _ g hg g' hg'
    have hs : (fun k => aeval (entry (g * g')) (quotientSubspace T T₁' e k)) =
        (fun k => aeval (entry g) (quotientSubspace T T₁' e k)) + (fun k => aeval (entry g') (quotientSubspace T T₁' e k)) :=
      funext fun k => hV k R g hg g' hg'
    rw [hev, hev, hev, hs, (hR R _ _).1]
  · rw [hIm'' R, hIm' R, hIm0 R]
  · rw [map_sigma T T₁' hsub c hc d α hc1 hp hPA han e he hg, (hR R _ 0).2]
    simp only [hev]

theorem splits_all (hp : p.Prime) [CharP κ p] (hPA : IsAnisotropicPolynomial.{u} p) (hNF : additiveNormalForm.{u} p)
    (hCL : lowerCocycle.{u} p) (hBasicTower : basicTower.{u}) :
    ∀ (n : ℕ) (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ), T.IsCharacteristic c → trivialSplitting p T c := by
  intro n
  induction n with
  | zero =>
    intro T c hc
    apply splits_trivial
    intro R _ _ g hg
    obtain ⟨x, rfl⟩ := hg
    have hx : x = 0 := funext fun i => i.elim0
    subst hx
    show aeval (entry (T.S.map (aeval (0 : Fin 0 → R)))) c = 0
    rw [set_zero T R]
    exact charpoly_one T hc R
  | succ n ih =>
    intro T c hc
    obtain ⟨T₂, hIm2, -⟩ := cast_eq (show n + 1 = 1 + n by omega) T
    obtain ⟨T₁, hT₁⟩ := hBasicTower.2.2.1 κ m 1 n T₂
    have hc2 : T₂.IsCharacteristic c := charpoly_of_range T (fun R _ _ => hIm2 R) hc
    have hc1 : T₁.IsCharacteristic c := charpoly_of_sub T₂ (fun R _ _ g hg => by rw [hT₁ R] at hg; exact hg.1) hc2
    exact splits_of_mem_range (show 1 + n = n + 1 by omega) (fun R _ _ => (hIm2 R).symm)
      (splits_succ hp hPA hNF hCL T₂ T₁ hT₁ c hc2 (ih T₁ c hc1))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
