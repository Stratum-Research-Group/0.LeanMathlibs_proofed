import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem aeval_entries_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (M : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (M.map φ)) P = φ (aeval (entries M) P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl

theorem isLowerUnitriangular_mul {R : Type u} [CommRing R] {g h : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) := by
  constructor
  · intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h1 | h1
      · rw [hh.2 b a h1, mul_zero]
      · rw [hg.2 a b h1, zero_mul]
    · simp
  · intro a l hal
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases lt_or_ge a b with h1 | h1
    · rw [hg.2 a b h1, zero_mul]
    · rw [hh.2 b l (lt_of_le_of_lt h1 hal), mul_zero]

theorem det_eq_one_of_isLowerUnitriangular {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g (fun i j hij => hg.2 i j hij)]
  simp [hg.1]

theorem isLowerUnitriangular_map {B R : Type u} [CommRing B] [CommRing R] (φ : B →+* R)
    {g : Matrix (Fin m) (Fin m) B} (hg : IsLowerUnitriangular g) : IsLowerUnitriangular (g.map φ) :=
  ⟨fun a => by simp [hg.1 a], fun a l h => by simp [hg.2 a l h]⟩

theorem aeval_zero_eq_algebraMap_aeval_zero {σ : Type} {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial σ κ) :
    aeval (0 : σ → R) P = algebraMap κ R (aeval (0 : σ → κ) P) := by
  have : (aeval (0 : σ → R) : MvPolynomial σ κ →ₐ[κ] R) =
      (Algebra.ofId κ R).comp (aeval (0 : σ → κ)) := by
    rw [comp_aeval]; congr 1; funext i; simp
  rw [this]; rfl

theorem map_aeval_zero_eq_one_of_eq_one {N : ℕ} (S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) κ))
    (h : S.map (aeval (0 : Fin N → κ)) = 1) (R : Type u) [CommRing R] [Algebra κ R] :
    S.map (aeval (0 : Fin N → R)) = 1 := by
  ext a b
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.map_apply] at hab ⊢
  rw [aeval_zero_eq_algebraMap_aeval_zero, hab, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem add_pow_prime_pow {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    (a b : R) (i : ℕ) : (a + b) ^ p ^ i = a ^ p ^ i + b ^ p ^ i := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · haveI : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
    haveI : Fact p.Prime := ⟨hp⟩
    exact add_pow_char_pow a b p i

theorem evalAdditivePolynomial_add {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    evalAdditivePolynomial p d α (y + y') = evalAdditivePolynomial p d α y + evalAdditivePolynomial p d α y' := by
  simp only [evalAdditivePolynomial, Pi.add_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_prime_pow (κ := κ) hp, mul_add]

theorem evalAdditivePolynomial_sub {p : ℕ} (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    evalAdditivePolynomial p d α (y - y') = evalAdditivePolynomial p d α y - evalAdditivePolynomial p d α y' := by
  have := evalAdditivePolynomial_add hp d α (y - y') y'
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem evalAdditivePolynomial_of_fin_zero {p : ℕ} {R : Type u} [CommRing R] [Algebra κ R]
    (d : Fin 0 → ℕ) (α : Fin 0 → ℕ → κ) (y : Fin 0 → R) : evalAdditivePolynomial p d α y = 0 := by
  simp [evalAdditivePolynomial]

theorem isAnisotropicPrincipalPart_of_fin_zero {p : ℕ} (d : Fin 0 → ℕ) (α : Fin 0 → ℕ → κ) : IsAnisotropicPrincipalPart p d α :=
  fun x _ => funext fun l => l.elim0

end

section
variable {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentCoordinateTower κ m n)

theorem aeval_entries_matrix_map_aeval_coord {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) (i : Fin n) :
    aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  rw [aeval_entries_map, T.retr, aeval_X]

theorem matrix_map_aeval_zero (R : Type u) [CommRing R] [Algebra κ R] : T.S.map (aeval (0 : Fin n → R)) = 1 :=
  map_aeval_zero_eq_one_of_eq_one T.S T.zero R

theorem one_mem (R : Type u) [CommRing R] [Algebra κ R] : (1 : Matrix (Fin m) (Fin m) R) ∈ T.points R :=
  ⟨0, matrix_map_aeval_zero T R⟩

theorem matrix_map_aeval_mem_points {R : Type u} [CommRing R] [Algebra κ R] (x : Fin n → R) : T.S.map (aeval x) ∈ T.points R :=
  ⟨x, rfl⟩

theorem eq_matrix_map_aeval_coord_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : g = T.S.map (aeval fun i => aeval (entries g) (T.ξ i)) := by
  obtain ⟨x, rfl⟩ := hg
  simp only [aeval_entries_matrix_map_aeval_coord]

theorem mul_mem {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) : g * g' ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, -⟩ := T.mul R x x'
  exact ⟨x'', h.symm⟩

theorem exists_inverse_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : ∃ h ∈ T.points R, g * h = 1 ∧ h * g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', h, -⟩ := T.inv R x
  exact ⟨_, ⟨x', rfl⟩, h, mul_eq_one_comm.mp h⟩

theorem isLowerUnitriangular_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : IsLowerUnitriangular g := by
  obtain ⟨x, rfl⟩ := hg
  exact isLowerUnitriangular_map (aeval x).toRingHom T.ut

theorem coord_mul_eq_add_of_forall_lt_eq_zero {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) (i : Fin n)
    (hpre : ∀ l, l < i → aeval (entries g) (T.ξ l) = 0 ∧ aeval (entries g') (T.ξ l) = 0) :
    (∀ l, l < i → aeval (entries (g * g')) (T.ξ l) = 0) ∧
      aeval (entries (g * g')) (T.ξ i) = aeval (entries g) (T.ξ i) + aeval (entries g') (T.ξ i) := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, hx⟩ := T.mul R x x'
  rw [h]
  simp only [aeval_entries_matrix_map_aeval_coord] at hpre ⊢
  exact hx i hpre

theorem aeval_entries_one_eq_zero_of_isCharacter {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) (R : Type u) [CommRing R]
    [Algebra κ R] : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) c = 0 := by
  have h := hc R 1 (one_mem T R) 1 (one_mem T R)
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem isCharacter_of_points_eq {n' : ℕ} {T' : UnipotentCoordinateTower κ m n'} (h : ∀ (R : Type u) [CommRing R] [Algebra κ R],
    T'.points R = T.points R) {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) : T'.IsCharacter c := by
  intro R _ _ g hg g' hg'
  rw [h] at hg hg'
  exact hc R g hg g' hg'

theorem isCharacter_of_points_subset {n' : ℕ} {T' : UnipotentCoordinateTower κ m n'} (h : ∀ (R : Type u) [CommRing R] [Algebra κ R],
    T'.points R ⊆ T.points R) {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) : T'.IsCharacter c :=
  fun R _ _ g hg g' hg' => hc R g (h R hg) g' (h R hg')

end

section
variable {κ : Type u} [Field κ] {m : ℕ}

theorem exists_unipotentCoordinateTower_cast {a b : ℕ} (h : a = b) (T : UnipotentCoordinateTower κ m a) : ∃ T' : UnipotentCoordinateTower κ m b,
    (∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T.points R) ∧
      ∀ i, T'.ξ i = T.ξ (Fin.cast h.symm i) := by
  subst h
  exact ⟨T, fun _ _ _ => rfl, fun _ => rfl⟩

theorem exists_unipotentCoordinateTower {N : ℕ} (S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) κ))
    (ξ : Fin N → MvPolynomial (Fin m × Fin m) κ)
    (U : ∀ (R : Type u) [CommRing R] [Algebra κ R], Set (Matrix (Fin m) (Fin m) R))
    (hut : IsLowerUnitriangular S) (hzero : S.map (aeval (0 : Fin N → κ)) = 1)
    (hretr : ∀ i, aeval (entries S) (ξ i) = X i)
    (hS : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin N → R), S.map (aeval x) ∈ U R)
    (hU : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R,
      g = S.map (aeval fun i => aeval (entries g) (ξ i)))
    (hmul : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∀ g' ∈ U R, g * g' ∈ U R)
    (hinv : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∃ h ∈ U R, g * h = 1)
    (hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ U R, ∀ g' ∈ U R, ∀ i : Fin N,
      (∀ l, l < i → aeval (entries g) (ξ l) = 0 ∧ aeval (entries g') (ξ l) = 0) →
      (∀ l, l < i → aeval (entries (g * g')) (ξ l) = 0) ∧
        aeval (entries (g * g')) (ξ i) = aeval (entries g) (ξ i) + aeval (entries g') (ξ i)) :
    ∃ T : UnipotentCoordinateTower κ m N, T.S = S ∧ T.ξ = ξ ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R], T.points R = U R := by
  have coordS : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin N → R) i,
      aeval (entries (S.map (aeval x))) (ξ i) = x i := fun R _ _ x i => by
    rw [aeval_entries_map, hretr, aeval_X]
  refine ⟨⟨S, ξ, hut, hzero, hretr, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro R _ _ x x'
    have hm := hmul R _ (hS R x) _ (hS R x')
    refine ⟨fun i => aeval (entries (S.map (aeval x) * S.map (aeval x'))) (ξ i), hU R _ hm,
      fun i hi => ?_⟩
    have := hpre R _ (hS R x) _ (hS R x') i (fun l hl => by rw [coordS, coordS]; exact hi l hl)
    rw [coordS, coordS] at this
    exact this
  · intro R _ _ x
    obtain ⟨h, hh, hgh⟩ := hinv R _ (hS R x)
    refine ⟨fun i => aeval (entries h) (ξ i), by rw [← hU R h hh]; exact hgh, fun i hi => ?_⟩
    have key : ∀ k : ℕ, ∀ l : Fin N, l.val < k → l < i → aeval (entries h) (ξ l) = 0 := by
      intro k
      induction k with
      | zero => intro l hl; exact absurd hl (Nat.not_lt_zero _)
      | succ k ih =>
        intro l hl hli
        have := hpre R _ (hS R x) _ hh l (fun l' hl' => ⟨by rw [coordS]; exact hi l' (lt_trans hl' hli),
          ih l' (by have := Fin.lt_def.mp hl'; omega) (lt_trans hl' hli)⟩)
        have e1 := this.2
        rw [hgh, ← map_aeval_zero_eq_one_of_eq_one S hzero R, coordS, coordS, hi l hli] at e1
        simpa using e1.symm
    exact fun l hl => key (l.val + 1) l (Nat.lt_succ_self _) hl
  · intro R _ _
    ext g
    constructor
    · rintro ⟨x, rfl⟩; exact hS R x
    · intro hg; exact ⟨_, (hU R g hg).symm⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
