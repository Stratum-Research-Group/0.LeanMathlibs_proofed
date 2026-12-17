import Desingularization.SemistableReduction.AdditivePolynomials.CoordinateChange
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting

def SplitsAsAdditive (p : ℕ) {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) :
    Prop :=
  ∃ (r e : ℕ) (T' : UnipotentTower κ m (r + e)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), r + e = n ∧
    IsAnisotropic p d α ∧ (∀ l, T.IsCharacter (T'.ξ (Fin.castAdd e l))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T.points R ∧ ∀ g ∈ T.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T'.ξ (Fin.castAdd e l))

section
variable {p : ℕ} {κ : Type u} [Field κ] {m : ℕ}

theorem splitsAsAdditive_of_aeval_eq_zero {n : ℕ} (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ)
    (h : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, aeval (entries g) c = 0) :
    SplitsAsAdditive p T c := by
  obtain ⟨T', hIm, -⟩ := exists_unipotentTower_of_eq_dim (show n = 0 + n by omega) T
  refine ⟨0, n, T', fun l => l.elim0, fun l => l.elim0, by omega, isAnisotropic_fin_zero _ _,
    fun l => l.elim0, fun R _ _ => ⟨hIm R, fun g hg => ?_⟩⟩
  rw [h R g hg, additivePolyEval_fin_zero]

theorem splitsAsAdditive_of_points_eq {a b : ℕ} (hab : a = b) {T : UnipotentTower κ m a} {T₂ : UnipotentTower κ m b}
    (h : ∀ (R : Type u) [CommRing R] [Algebra κ R], T₂.points R = T.points R)
    {c : MvPolynomial (Fin m × Fin m) κ} (hs : SplitsAsAdditive p T c) : SplitsAsAdditive p T₂ c := by
  obtain ⟨r, e, T', d, α, hdim, han, hch, hIm⟩ := hs
  refine ⟨r, e, T', d, α, by omega, han, fun l => isCharacter_of_points_eq T (fun R _ _ => h R) (hch l),
    fun R _ _ => ⟨(hIm R).1.trans (h R).symm, fun g hg => (hIm R).2 g (by rw [← h R]; exact hg)⟩⟩

end

section
variable {p : ℕ} {κ : Type u} [Field κ] {m : ℕ}

theorem splitsAsAdditive_of_subTower (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (hNF : AdditivePolyNormalForm.{u} p)
    (hCL : CocycleIsCoboundaryOfAnisotropic.{u} p) {n : ℕ} (T : UnipotentTower κ m (1 + n)) (T₁ : UnipotentTower κ m n)
    (hT₁ : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      T₁.points R = {g ∈ T.points R | ∀ l : Fin 1, aeval (entries g) (T.ξ (Fin.castAdd n l)) = 0})
    (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (ih : SplitsAsAdditive p T₁ c) : SplitsAsAdditive p T c := by
  obtain ⟨r, e', T₁', d, α, hdim, han, hch, hIm⟩ := ih
  have hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
      g ∈ T₁'.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0 := by
    intro R _ _ g
    rw [(hIm R).1, hT₁ R]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 0⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun l => by rw [Subsingleton.elim l 0]; exact h2⟩
  have hch' : ∀ l, T₁'.IsCharacter (T₁'.ξ (Fin.castAdd e' l)) := fun l =>
    isCharacter_of_points_eq T₁ (fun R _ _ => (hIm R).1) (hch l)
  have hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁'.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T₁'.ξ (Fin.castAdd e' l)) :=
    fun R _ _ g hg => (hIm R).2 g (by rw [← (hIm R).1]; exact hg)
  obtain ⟨e, he0, he⟩ := exists_mulDefect_sectionMatrix_eq_coboundary T T₁' hsub hch' c hc d α hc1 hp hCL han
  have hV := isCharacter_combinedCharacters T T₁' hsub c hc d α hc1 hp hPA han e he
  obtain ⟨T₀, hξ0, hIm0⟩ := exists_tower_combinedCoord T T₁' hsub e he0 hV
  have hch0 : ∀ i, T₀.IsCharacter (T₀.ξ (Fin.castAdd e' i)) := fun i => by
    rw [hξ0, combinedCoord, Fin.append_left]; exact isCharacter_of_points_eq T (fun R _ _ => hIm0 R) (hV i)
  by_cases hnz : ∃ l i, i ≤ combinedAdditiveDegree T c d α (p := p) e l ∧ combinedAdditiveCoeff T c d α (p := p) e l i ≠ 0
  swap
  · apply splitsAsAdditive_of_aeval_eq_zero
    intro R _ _ g hg
    rw [aeval_eq_additivePolyEval_combinedCharacters T T₁' hsub c hc d α hc1 hp hPA han e he hg]
    push_neg at hnz
    simp only [additivePolyEval]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
    rw [hnz l i (by simp at hi; omega), map_zero, zero_mul]
  obtain ⟨r₂, e₂, ψ, ψ', d', α', -, hrs, han', h1, h2, hR⟩ := hNF κ (r + 1) _ _ hnz
  obtain ⟨T', hIm', hξ'⟩ := exists_tower_changedCoord T₀ hch0 ψ ψ' h1 h2 (fun R _ _ y y' i => (hR R y y').1 i)
  obtain ⟨T'', hIm'', hξ''⟩ := exists_unipotentTower_of_eq_dim (show r₂ + e₂ + e' = r₂ + (e₂ + e') by omega) T'
  have hev : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r₂),
      aeval (entries g) (T''.ξ (Fin.castAdd (e₂ + e') l)) =
        aeval (fun k => aeval (entries g) (combinedCharacters T T₁' e k)) (ψ (Fin.castAdd e₂ l)) := by
    intro R _ _ g l
    rw [hξ'', hξ']
    have : Fin.cast (show r₂ + e₂ + e' = r₂ + (e₂ + e') by omega).symm (Fin.castAdd (e₂ + e') l) =
        Fin.castAdd e' (Fin.castAdd e₂ l) := Fin.ext rfl
    rw [this, aeval_changedCoord_castAdd]
    simp only [hξ0, combinedCoord, Fin.append_left]
  refine ⟨r₂, e₂ + e', T'', d', α', by omega, han', fun l => ?_, fun R _ _ => ⟨?_, fun g hg => ?_⟩⟩
  · intro R _ _ g hg g' hg'
    have hs : (fun k => aeval (entries (g * g')) (combinedCharacters T T₁' e k)) =
        (fun k => aeval (entries g) (combinedCharacters T T₁' e k)) + (fun k => aeval (entries g') (combinedCharacters T T₁' e k)) :=
      funext fun k => hV k R g hg g' hg'
    rw [hev, hev, hev, hs, (hR R _ _).1]
  · rw [hIm'' R, hIm' R, hIm0 R]
  · rw [aeval_eq_additivePolyEval_combinedCharacters T T₁' hsub c hc d α hc1 hp hPA han e he hg, (hR R _ 0).2]
    simp only [hev]

theorem splitsAsAdditive_of_isCharacter (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (hNF : AdditivePolyNormalForm.{u} p)
    (hCL : CocycleIsCoboundaryOfAnisotropic.{u} p) (hUnitriangularTowers : UnitriangularTowersAndMonicTriangularBases.{u}) :
    ∀ (n : ℕ) (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ), T.IsCharacter c → SplitsAsAdditive p T c := by
  intro n
  induction n with
  | zero =>
    intro T c hc
    apply splitsAsAdditive_of_aeval_eq_zero
    intro R _ _ g hg
    obtain ⟨x, rfl⟩ := hg
    have hx : x = 0 := funext fun i => i.elim0
    subst hx
    show aeval (entries (T.S.map (aeval (0 : Fin 0 → R)))) c = 0
    rw [matrix_map_aeval_zero T R]
    exact aeval_entries_one_eq_zero_of_isCharacter T hc R
  | succ n ih =>
    intro T c hc
    obtain ⟨T₂, hIm2, -⟩ := exists_unipotentTower_of_eq_dim (show n + 1 = 1 + n by omega) T
    obtain ⟨T₁, hT₁⟩ := hUnitriangularTowers.2.2.1 κ m 1 n T₂
    have hc2 : T₂.IsCharacter c := isCharacter_of_points_eq T (fun R _ _ => hIm2 R) hc
    have hc1 : T₁.IsCharacter c := isCharacter_of_points_subset T₂ (fun R _ _ g hg => by rw [hT₁ R] at hg; exact hg.1) hc2
    exact splitsAsAdditive_of_points_eq (show 1 + n = n + 1 by omega) (fun R _ _ => (hIm2 R).symm)
      (splitsAsAdditive_of_subTower hp hPA hNF hCL T₂ T₁ hT₁ c hc2 (ih T₁ c hc1))

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
