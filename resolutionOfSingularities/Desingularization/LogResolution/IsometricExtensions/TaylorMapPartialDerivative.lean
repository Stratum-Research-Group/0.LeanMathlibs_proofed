import Desingularization.LogResolution.IsometricExtensions.FormalPartialDerivative
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin m) P)} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m' : ℕ} {T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E}

lemma not_pow_dvd_self {p n : ℕ} (hp : 2 ≤ p) (hn : n ≠ 0) : ¬ p ^ n ∣ n := by
  intro hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have h2 : n < p ^ n := Nat.lt_pow_self (by omega)
  omega

lemma isTaylorMap_apply_algebraMap (p : ℕ) [Fact p.Prime] [CharP E p] [IsAlgClosed P] (ψ : O →+* E) {u : Fin m ⊕ Fin m' → E}
    (hT : IsTaylorMap u T) (c : P) : T (ψ (algebraMap P O c)) = C (ψ (algebraMap P O c)) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar E p := ExpChar.prime hp
  ext K
  by_cases hK : K = 0
  · subst hK
    rw [coeff_zero_eq_constantCoeff_apply, hT.const, coeff_zero_C]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact hK (Finsupp.ext h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos (K i))
    have h1 : algebraMap P O c = (algebraMap P O r) ^ p ^ (K i) := by rw [← map_pow, hr]
    rw [coeff_C, if_neg hK, h1, map_pow, map_pow,
      coeff_pow_expChar_pow_eq_zero_of_not_dvd p _ (K i) (i := i) (not_pow_dvd_self hp.two_le hi)]

lemma varsSubset_range_inl_isTaylorMap (p : ℕ) [Fact p.Prime] [CharP P p] [CharP E p] [IsAlgClosed P]
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hX : ∀ l, X l ∈ O) (ψ : O →+* E) (z' : Fin m' → E)
    (hT : IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T) (f : O) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range Sum.inl) (T (ψ f)) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar E p := ExpChar.prime hp
  have : ExpChar P p := ExpChar.prime hp
  refine varsSubset_of_forall_eq_sum_mul_pow p hp.two_le _ fun N => ?_
  obtain ⟨c, hc, hfc⟩ := exists_sum_monomial_mul_pow_expChar_pow p N ((hO f).1 f.2)
  refine ⟨Fin m → Fin (p ^ N), Finset.univ,
    fun I => T (ψ (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ))),
    fun I => T (ψ ⟨c I, (hO _).2 (hc I)⟩), fun I => ?_, ?_⟩
  · dsimp only
    rw [map_prod, map_prod]
    refine varsSubset_prod _ _ fun l _ => ?_
    rw [map_pow, map_pow]
    refine varsSubset_pow ?_ _
    have := hT.gen (Sum.inl l)
    simp only [Sum.elim_inl] at this
    rw [this]
    exact varsSubset_add (varsSubset_C _) (varsSubset_X ⟨l, rfl⟩)
  · have hf' : f = ∑ I, (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ)) * ⟨c I, (hO _).2 (hc I)⟩ ^ p ^ N := by
      apply Subtype.ext
      rw [hfc]
      push_cast
      rfl
    conv_lhs => rw [hf']
    simp only [map_sum, map_mul, map_pow]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin m) P)} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m' : ℕ} {T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E}

noncomputable def pderivAddHom (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin m) : O →+ O where
  toFun f := ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : MvPowerSeries (Fin m) P), (hO _).2 (hasBoundedCoeffs_formalPartialDeriv b ((hO f).1 f.2))⟩
  map_zero' := Subtype.ext (by
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (0 : MvPowerSeries (Fin m) P) = 0
    ext I; rw [coeff_formalPartialDeriv]; simp)
  map_add' f g := Subtype.ext (formalPartialDeriv_add b (f : MvPowerSeries (Fin m) P) g)

lemma coe_pderivAddHom (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin m) (f : O) :
    (pderivAddHom hO b f : MvPowerSeries (Fin m) P) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : MvPowerSeries (Fin m) P) := rfl

lemma eq_pow_of_leibniz (ψ : O →+* E) {Δ₁ Δ₂ : O → E}
    (h₁ : ∀ f g, Δ₁ (f * g) = Δ₁ f * ψ g + ψ f * Δ₁ g)
    (h₂ : ∀ f g, Δ₂ (f * g) = Δ₂ f * ψ g + ψ f * Δ₂ g) (h1 : Δ₁ 1 = Δ₂ 1) {y : O}
    (hy : Δ₁ y = Δ₂ y) (n : ℕ) : Δ₁ (y ^ n) = Δ₂ (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, h1]
  | succ n ih => rw [pow_succ, h₁, h₂, ih, hy]

lemma eq_prod_pow_of_leibniz (ψ : O →+* E) {Δ₁ Δ₂ : O → E}
    (h₁ : ∀ f g, Δ₁ (f * g) = Δ₁ f * ψ g + ψ f * Δ₁ g)
    (h₂ : ∀ f g, Δ₂ (f * g) = Δ₂ f * ψ g + ψ f * Δ₂ g) (h1 : Δ₁ 1 = Δ₂ 1) {x : Fin m → O}
    (hx : ∀ l, Δ₁ (x l) = Δ₂ (x l)) (n : Fin m → ℕ) (s : Finset (Fin m)) :
    Δ₁ (∏ l ∈ s, x l ^ n l) = Δ₂ (∏ l ∈ s, x l ^ n l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h₁, h₂, ih, eq_pow_of_leibniz ψ h₁ h₂ h1 (hx a)]

theorem coeff_single_inl_isTaylorMap_eq_pderivAddHom (p : ℕ) [Fact p.Prime] [CharP P p] [CharP E p] [IsAlgClosed P]
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hX : ∀ l, X l ∈ O) (ψ : O →+* E) (z' : Fin m' → E)
    (hT : IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T) (b : Fin m) (f : O) :
    coeff (Finsupp.single (Sum.inl b) 1) (T (ψ f)) = ψ (pderivAddHom hO b f) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar P p := ExpChar.prime hp
  let D : O →+ E := ((coeff (Finsupp.single (Sum.inl b) 1) : MvPowerSeries (Fin m ⊕ Fin m') E →ₗ[E] E).toAddMonoidHom.comp
    T.toAddMonoidHom).comp ψ.toAddMonoidHom
  let D₂ : O →+ E := ψ.toAddMonoidHom.comp (pderivAddHom hO b)
  have hD : ∀ f, D f = coeff (Finsupp.single (Sum.inl b) 1) (T (ψ f)) := fun f => rfl
  have hD₂ : ∀ f, D₂ f = ψ (pderivAddHom hO b f) := fun f => rfl
  have hL1 : ∀ f g, D (f * g) = D f * ψ g + ψ f * D g := by
    intro f g; simp only [hD, map_mul]; rw [coeff_single_one_mul, hT.const, hT.const]
  have hL2 : ∀ f g, D₂ (f * g) = D₂ f * ψ g + ψ f * D₂ g := by
    intro f g
    simp only [hD₂]
    have : pderivAddHom hO b (f * g) = pderivAddHom hO b f * g + f * pderivAddHom hO b g :=
      Subtype.ext (formalPartialDeriv_mul b (f : MvPowerSeries (Fin m) P) g)
    rw [this, map_add, map_mul, map_mul]
  have h1 : D 1 = D₂ 1 := by
    rw [hD, hD₂, map_one, map_one]
    have : pderivAddHom hO b 1 = 0 := Subtype.ext (formalPartialDeriv_one b)
    rw [this, map_zero, coeff_one, if_neg]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hx : ∀ l, D ⟨X l, hX l⟩ = D₂ ⟨X l, hX l⟩ := by
    intro l
    rw [hD, hD₂]
    have hg := hT.gen (Sum.inl l)
    simp only [Sum.elim_inl] at hg
    rw [hg, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_X]
    have : pderivAddHom hO b ⟨X l, hX l⟩ = if l = b then 1 else 0 := by
      apply Subtype.ext
      rw [coe_pderivAddHom, formalPartialDeriv_X]
      split_ifs <;> rfl
    rw [this]
    by_cases hlb : l = b
    · subst hlb; simp
    · rw [if_neg hlb, if_neg, map_zero]
      intro h
      exact hlb (Sum.inl_injective (Finsupp.single_left_injective one_ne_zero h)).symm
  have hpow1 : ∀ g : O, D (g ^ p) = 0 := by
    intro g; rw [hD, map_pow, map_pow]; exact coeff_single_one_pow_char_eq_zero p _ _
  have hpow2 : ∀ g : O, D₂ (g ^ p) = 0 := by
    intro g; rw [hD₂]
    have : pderivAddHom hO b (g ^ p) = 0 := Subtype.ext (by
      rw [coe_pderivAddHom]; push_cast; exact formalPartialDeriv_pow_char p b _)
    rw [this, map_zero]
  obtain ⟨c, hc, hfc⟩ := exists_sum_monomial_mul_pow_expChar_pow p 1 ((hO f).1 f.2)
  simp only [pow_one] at hfc
  have hf' : f = ∑ I, (∏ l, (⟨X l, hX l⟩ : O) ^ (I l : ℕ)) * ⟨c I, (hO _).2 (hc I)⟩ ^ p := by
    apply Subtype.ext
    rw [hfc]
    push_cast
    rfl
  rw [← hD, ← hD₂, hf', map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hL1, hL2, hpow1, hpow2, eq_prod_pow_of_leibniz ψ hL1 hL2 h1 hx]

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
