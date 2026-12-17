import Desingularization.LogResolution.FFiniteResolution.PBasis.ReducedPolynomial
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness MvPolynomial

universe u

section
variable (p : ℕ) [hpF : Fact p.Prime]

noncomputable def frobeniusEvalHom {A : Type u} [CommRing A] [CharP A p] {ι : Type} (τ : ι → A) : MvPolynomial ι A →+* A :=
  eval₂Hom (frobenius A p) τ

theorem mem_frobeniusEvalHom_range_iff {A : Type u} [CommRing A] [CharP A p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : ι → A) (x : A) : x ∈ (frobeniusEvalHom p τ).range ↔ ∃ b : (ι → Fin p) → A, x = ∑ I, pMonomial p τ I * b I ^ p := by
  have hp0 : 0 < p := hpF.out.pos
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨a, ha⟩ := exists_sub_reducedPoly_mem_pthPowerRelationsIdeal p hp0 τ P
    have hJ : pthPowerRelationsIdeal p τ ≤ RingHom.ker (frobeniusEvalHom p τ) := by
      rw [pthPowerRelationsIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      simp [frobeniusEvalHom, frobenius_def, RingHom.mem_ker]
    have := hJ ha
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    refine ⟨a, ?_⟩
    rw [this, frobeniusEvalHom, eval₂Hom_reducedPoly]; simp [pMonomial, frobenius_def]
  · rintro ⟨b, rfl⟩
    refine ⟨reducedPoly p b, ?_⟩
    rw [frobeniusEvalHom, eval₂Hom_reducedPoly]; simp [pMonomial, frobenius_def]

theorem exists_ne_zero_pow_mul_mem_range_frobeniusEvalHom (k A : Type u) [Field k] [CharP k p] [CommRing A] [IsDomain A] [CharP A p] [Algebra k A]
    [hft : Algebra.FiniteType k A] (hk : IsFrobeniusFinite p k) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → A)
    (hτ : IsPBasis p (algebraMap A (FractionRing A) ∘ τ)) :
    ∃ j : A, j ≠ 0 ∧ ∀ a : A, j ^ p * a ∈ (frobeniusEvalHom p τ).range := by
  classical
  set B := (frobeniusEvalHom p τ).range with hB
  have hpowB : ∀ y : A, y ^ p ∈ B := fun y => ⟨MvPolynomial.C y, by simp [frobeniusEvalHom, frobenius_def]⟩
  have den : ∀ a : A, ∃ v : A, v ≠ 0 ∧ v ^ p * a ∈ B := by
    intro a
    obtain ⟨c, hc, -⟩ := hτ (algebraMap A (FractionRing A) a)
    obtain ⟨⟨v, hv⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) Finset.univ c
    choose w hw using fun I => RingHom.mem_rangeS.1 (hint I (Finset.mem_univ I))
    refine ⟨v, nonZeroDivisors.ne_zero hv, ?_⟩
    rw [hB, mem_frobeniusEvalHom_range_iff]
    refine ⟨w, IsFractionRing.injective A (FractionRing A) ?_⟩
    rw [map_mul, map_pow, hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, hw, Algebra.smul_def]
    simp only [pMonomial, map_prod, map_pow, Function.comp_apply]
    ring
  have denS : ∀ S : Finset A, ∃ d : A, d ≠ 0 ∧ ∀ z ∈ S, d ^ p * z ∈ B := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert z S hz ih =>
      obtain ⟨d, hd, hdS⟩ := ih
      obtain ⟨v, hv, hvz⟩ := den z
      refine ⟨d * v, mul_ne_zero hd hv, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [mul_pow, mul_assoc]; exact B.mul_mem (hpowB d) hvz
      · rw [mul_pow, mul_comm (d ^ p), mul_assoc]; exact B.mul_mem (hpowB v) (hdS x hx)
  have kfin : ∃ T : Finset k, ∀ κ : k, ∃ f : k → k, κ = ∑ t ∈ T, f t ^ p * t := by
    let alg : Algebra k k := (frobenius k p).toAlgebra
    let mod : Module k k := alg.toModule
    have hfin : Module.Finite k k := hk
    obtain ⟨T, hT⟩ := hfin.fg_top
    refine ⟨T, fun κ => ?_⟩
    have hκ : κ ∈ Submodule.span k (T : Set k) := by rw [hT]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hκ
    refine ⟨f, ?_⟩
    rw [← hf]; refine Finset.sum_congr rfl fun t _ => ?_
    show frobenius k p (f t) * t = _
    rw [frobenius_def]
  obtain ⟨T, hT⟩ := kfin
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let x : Fin n → A := fun l => φ (X l)
  obtain ⟨d, hd, hdS⟩ := denS (Finset.univ.image x ∪ T.image (algebraMap k A))
  let G : ℕ → A → Prop := fun m a => (d ^ m) ^ p * a ∈ B
  have G_add : ∀ m a b, G m a → G m b → G m (a + b) := fun m a b ha hb => by
    simp only [G, mul_add]; exact B.add_mem ha hb
  have G_zero : ∀ m, G m 0 := fun m => by simp only [G, mul_zero]; exact B.zero_mem
  have G_mul : ∀ m m' a b, G m a → G m' b → G (m + m') (a * b) := fun m m' a b ha hb => by
    simp only [G]
    rw [show (d ^ (m + m')) ^ p * (a * b) = ((d ^ m) ^ p * a) * ((d ^ m') ^ p * b) by ring]
    exact B.mul_mem ha hb
  have G_mono : ∀ m m' a, m ≤ m' → G m a → G m' a := fun m m' a h ha => by
    simp only [G]
    rw [show (d ^ m') ^ p * a = (d ^ (m' - m)) ^ p * ((d ^ m) ^ p * a) by
      rw [← mul_assoc, ← mul_pow, ← pow_add, Nat.sub_add_cancel h]]
    exact B.mul_mem (hpowB _) ha
  have G_p : ∀ y : A, G 0 (y ^ p) := fun y => by simp only [G, pow_zero, one_pow, one_mul]; exact hpowB y
  have G_pow : ∀ m a e, G m a → G (m * e) (a ^ e) := fun m a e ha => by
    simp only [G]
    rw [show (d ^ (m * e)) ^ p * a ^ e = ((d ^ m) ^ p * a) ^ e by ring]
    exact B.pow_mem ha e
  have G_prod : ∀ (m : ℕ) (s : Finset (Fin n)) (f : Fin n → A), (∀ l, G m (f l)) → G (m * s.card) (∏ l ∈ s, f l) := by
    intro m s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.card_empty, mul_zero, Finset.prod_empty]; simpa [G] using B.one_mem
    | insert z s hz ih =>
      rw [Finset.prod_insert hz, Finset.card_insert_of_notMem hz,
        show m * (s.card + 1) = m + m * s.card by ring]
      exact G_mul _ _ _ _ (hf z) ih
  have gx : ∀ l, G 1 (x l) := fun l => by
    simp only [G, pow_one]
    exact hdS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have gk : ∀ κ : k, G 1 (algebraMap k A κ) := by
    intro κ
    obtain ⟨f, hf⟩ := hT κ
    rw [hf, map_sum]
    refine Finset.sum_induction _ (G 1) (G_add 1) (G_zero 1) fun t ht => ?_
    rw [map_mul, map_pow]
    have h1 : G 1 (algebraMap k A t) := by
      simp only [G, pow_one]
      exact hdS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    have := G_mul 0 1 _ _ (G_p (algebraMap k A (f t))) h1
    simpa using this
  set N := 1 + (p - 1) * n with hN
  have hmon : ∀ (u : Fin n →₀ ℕ) (κ : k), G N (φ (monomial u κ)) := by
    intro u κ
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod,
      ← MvPolynomial.algebraMap_eq, φ.commutes]
    have hfac : ∀ l, G (p - 1) (φ (X l ^ u l)) := by
      intro l
      rw [map_pow, show u l = u l % p + p * (u l / p) from (Nat.mod_add_div _ _).symm, pow_add, pow_mul,
        ← pow_mul, mul_comm p, pow_mul]
      have h1 : G (1 * (u l % p)) (x l ^ (u l % p)) := G_pow 1 _ _ (gx l)
      have h2 := G_mul _ 0 _ _ h1 (G_p (x l ^ (u l / p)))
      refine G_mono _ _ _ ?_ h2
      have := Nat.mod_lt (u l) hpF.out.pos
      omega
    have hprod := G_prod (p - 1) Finset.univ _ hfac
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    have := G_mul 1 ((p - 1) * n) _ _ (gk κ) hprod
    exact this
  have hall : ∀ P : MvPolynomial (Fin n) k, G N (φ P) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial u κ => exact hmon u κ
    | add P Q hP hQ => rw [map_add]; exact G_add _ _ _ hP hQ
  refine ⟨d ^ N, pow_ne_zero _ hd, fun a => ?_⟩
  obtain ⟨P, rfl⟩ := hφ a
  exact hall P

end

section
variable (p : ℕ) [hpF : Fact p.Prime]

theorem existsConductorPBasisLocalization : ExistsConductorPBasisLocalization.{u} p := by
  intro k A _ _ _ _ _ _ _ hk ι _ _ τ hτ
  obtain ⟨j, hj0, hjB⟩ := exists_ne_zero_pow_mul_mem_range_frobeniusEvalHom p k A hk τ hτ
  refine ⟨j, hj0, fun a => (mem_frobeniusEvalHom_range_iff p τ _).1 (hjB a), ?_⟩
  set L := Localization.Away j
  set K := FractionRing A
  set ρ := algebraMap A L with hρ
  have hpw : Submonoid.powers j ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hj0
  have hg : ∀ y : Submonoid.powers j, IsUnit (algebraMap A K y) := fun y =>
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (nonZeroDivisors.ne_zero (hpw y.2)))
  let σ : L →+* K := IsLocalization.lift (M := Submonoid.powers j) hg
  have hσρ : ∀ a, σ (ρ a) = algebraMap A K a := fun a => IsLocalization.lift_eq hg a
  have hσinj : Function.Injective σ := by
    refine (IsLocalization.lift_injective_iff hg).2 fun x y => ?_
    constructor
    · intro h; rw [IsLocalization.injective L hpw h]
    · intro h; rw [IsFractionRing.injective A K h]
  obtain ⟨w, hw⟩ := IsLocalization.Away.algebraMap_isUnit (S := L) j
  have hWW : (w : L) * ↑w⁻¹ = 1 := w.mul_inv
  intro x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers j) x
  obtain ⟨n, hn⟩ := s.2
  have hxa : ρ a = x * (w : L) ^ n := by
    have := IsLocalization.mk'_spec L a s
    simp only at hx
    rw [hx, ← hn] at this
    rw [← this, map_pow, ← hw]
  have hp : 2 ≤ p := hpF.out.two_le
  set e := p * (n + 1) - n - p with he
  have hen : p + n + e = p * (n + 1) := by
    have : n ≤ p * n := Nat.le_mul_of_pos_left n (by omega)
    have h2 : p * (n + 1) = p * n + p := by ring
    omega
  obtain ⟨b, hb⟩ := (mem_frobeniusEvalHom_range_iff p τ _).1 (hjB (a * j ^ e))
  have key : ρ (j ^ p * (a * j ^ e)) = x * (w : L) ^ (p * (n + 1)) := by
    rw [map_mul, map_mul, map_pow, map_pow, hxa, ← hw, ← hen]; ring
  let c : (ι → Fin p) → L := fun I => ρ (b I) * (↑w⁻¹ : L) ^ (n + 1)
  have hexist : x = ∑ I, pMonomial p (ρ ∘ τ) I * c I ^ p := by
    have hs : ∑ I, pMonomial p (ρ ∘ τ) I * c I ^ p =
        (↑w⁻¹ : L) ^ (p * (n + 1)) * ρ (∑ I, pMonomial p τ I * b I ^ p) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [c, pMonomial, map_mul, map_pow, map_prod, Function.comp_apply]
      ring
    rw [hs, ← hb, key]
    calc x = x * ((w : L) * ↑w⁻¹) ^ (p * (n + 1)) := by rw [hWW, one_pow, mul_one]
      _ = _ := by ring
  have hσsum : ∀ c' : (ι → Fin p) → L, σ (∑ I, pMonomial p (ρ ∘ τ) I * c' I ^ p) =
      ∑ I, pMonomial p (algebraMap A K ∘ τ) I * σ (c' I) ^ p := by
    intro c'
    rw [map_sum]; refine Finset.sum_congr rfl fun I _ => ?_
    simp only [pMonomial, map_mul, map_pow, map_prod, Function.comp_apply, hσρ]
  refine ⟨c, hexist, fun c' hc' => ?_⟩
  have h1 : σ x = ∑ I, pMonomial p (algebraMap A K ∘ τ) I * (fun I => σ (c' I)) I ^ p := by
    rw [hc', hσsum]
  have h2 : σ x = ∑ I, pMonomial p (algebraMap A K ∘ τ) I * (fun I => σ (c I)) I ^ p := by
    conv_lhs => rw [hexist]
    rw [hσsum]
  have := (hτ (σ x)).unique h1 h2
  funext I
  exact hσinj (congrFun this I)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
