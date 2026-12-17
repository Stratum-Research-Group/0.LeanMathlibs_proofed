import Foliation.AllRanks.Global.Stages.PresentationDatum
import Foliation.AllRanks.Resolution.PolynomialRestriction

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section tools

theorem derivation_mvPolynomial_ext_along {A S : Type v} [CommRing A] [CommRing S] {m : ℕ}
    (ψ : MvPolynomial (Fin m) A →+* S) (E : IntDerivation S) (E' : IntDerivation (MvPolynomial (Fin m) A))
    (hC : ∀ a, E (ψ (C a)) = ψ (E' (C a))) (hX : ∀ j, E (ψ (X j)) = ψ (E' (X j)))
    (p : MvPolynomial (Fin m) A) : E (ψ p) = ψ (E' p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

theorem derivation_polynomial_ext_along {R S : Type v} [CommRing R] [CommRing S]
    (φ : Polynomial R →+* S) (E : IntDerivation S) (E' : IntDerivation (Polynomial R))
    (hC : ∀ a, E (φ (Polynomial.C a)) = φ (E' (Polynomial.C a)))
    (hX : E (φ Polynomial.X) = φ (E' Polynomial.X)) (p : Polynomial R) : E (φ p) = φ (E' p) := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ n = p at ih ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ih, hX]

end tools

section pres

variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ : ℕ}

theorem isPresentationAction_unique {n : ℕ} {δ : Fin ρ → IntDerivation A}
    {D D' : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)}
    (h : IsPresentationAction δ D) (h' : IsPresentationAction δ D') : D = D' := by
  funext i
  refine Derivation.ext (fun p => ?_)
  have key := Presentation.mvPolynomial_derivation_eq_zero (D i - D' i) ?_ ?_ p
  · simpa [sub_eq_zero] using key
  · intro a
    induction i using Fin.addCases with
    | left a' => simp [h.1, h'.1]
    | right j => simp [h.2.2.1, h'.2.2.1]
  · intro j
    induction i using Fin.addCases with
    | left a' => simp [h.2.1, h'.2.1]
    | right j' => simp [h.2.2.2, h'.2.2.2]

abbrev canonicalPresentationAction {n : ℕ} (δ : Fin ρ → IntDerivation A) : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A) :=
  Presentation.presentationAction δ

theorem isPresentationAction_canonicalPresentationAction {n : ℕ} (δ : Fin ρ → IntDerivation A) : IsPresentationAction δ (canonicalPresentationAction (n := n) δ) :=
  Presentation.presentationAction_isPresentationAction δ

variable {T : Type w} [CommRing T]

theorem presentationPointedDatum_ok {n : ℕ} {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A} {pi : Ideal A}
    {b : Fin n → B} (hP : IsLogDerivationPair δ cT pi b) {D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)}
    (hD : IsPresentationAction δ D0) (τ : B →+* T) : (presentationPointedDatum cT D0 b τ).IsDatumWithIdealInKer := by
  refine ⟨presentationDatum_isLieDatum hP hD, ?_⟩
  intro f hf
  have hf' : MvPolynomial.aeval b f = 0 := hf
  show τ ((MvPolynomial.aeval b) f) = 0
  rw [hf', map_zero]

end pres

section zig

variable {T : Type u} [CommRing T]

theorem isMove_symm {D D' : PointedDatum.{u, v} T} (h : IsMove D D') : IsMove D' D := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem zigzag_ok_left {D D' : PointedDatum.{u, v} T} (hz : MoveZigzag D D') : D.IsDatumWithIdealInKer := by
  cases hz with
  | refl _ h => exact h
  | head h _ _ => exact h

theorem zigzag_ok_right {D D' : PointedDatum.{u, v} T} (hz : MoveZigzag D D') : D'.IsDatumWithIdealInKer := by
  induction hz with
  | refl _ h => exact h
  | head _ _ _ ih => exact ih

theorem zigzag_trans {D D' D'' : PointedDatum.{u, v} T} (h : MoveZigzag D D') (h' : MoveZigzag D' D'') :
    MoveZigzag D D'' := by
  induction h with
  | refl _ _ => exact h'
  | head hD hm _ ih => exact MoveZigzag.head hD hm (ih h')

theorem zigzag_symm {D D' : PointedDatum.{u, v} T} (h : MoveZigzag D D') : MoveZigzag D' D := by
  induction h with
  | refl D hD => exact MoveZigzag.refl D hD
  | @head D1 D2 D3 hD hm hz ih =>
    exact zigzag_trans ih (MoveZigzag.head (zigzag_ok_left hz) (isMove_symm hm) (MoveZigzag.refl D1 hD))

theorem zigzag_of_isMove {D D' : PointedDatum.{u, v} T} (hD : D.IsDatumWithIdealInKer) (hD' : D'.IsDatumWithIdealInKer) (hm : IsMove D D') :
    MoveZigzag D D' := MoveZigzag.head hD hm (MoveZigzag.refl D' hD')

end zig

section snoc

variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ m : ℕ}

def adjoinLastVar (A : Type v) [CommRing A] (m : ℕ) :
    Polynomial (MvPolynomial (Fin m) A) →+* MvPolynomial (Fin (m + 1)) A :=
  Polynomial.eval₂RingHom (rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom (X (Fin.last m))

@[simp] theorem adjoinLastVar_C (q : MvPolynomial (Fin m) A) :
    adjoinLastVar A m (Polynomial.C q) = rename Fin.castSucc q := by
  simp [adjoinLastVar]

@[simp] theorem adjoinLastVar_X : adjoinLastVar A m Polynomial.X = X (Fin.last m) := by
  simp [adjoinLastVar]

theorem adjoinLastVar_surjective : Function.Surjective (adjoinLastVar A m) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C (C a), by simp⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq; exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨p', rfl⟩ := hp
    induction i using Fin.lastCases with
    | last => exact ⟨p' * Polynomial.X, by rw [map_mul, adjoinLastVar_X]⟩
    | cast j => exact ⟨p' * Polynomial.C (X j), by rw [map_mul, adjoinLastVar_C, rename_X]⟩

theorem aeval_snoc_adjoinLastVar (b : Fin m → B) (G : MvPolynomial (Fin m) A) (p : Polynomial (MvPolynomial (Fin m) A)) :
    MvPolynomial.aeval (Fin.snoc b (MvPolynomial.aeval b G) : Fin (m + 1) → B) (adjoinLastVar A m p) =
      MvPolynomial.aeval b (p.eval G) := by
  induction p using Polynomial.induction_on with
  | C a => simp [aeval_rename, Fin.snoc_comp_castSucc]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ n = p at ih ⊢
    rw [map_mul, map_mul, ih, Polynomial.eval_mul, map_mul, adjoinLastVar_X,
      Polynomial.eval_X, aeval_X, Fin.snoc_last]

end snoc

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section moves

variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ m : ℕ}
  {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A} {pi : Ideal A}
  {T : Type u} [CommRing T]

theorem isLogDerivationPair_snoc {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b) (c : B) :
    IsLogDerivationPair δ cT pi (Fin.snoc b c : Fin (m + 1) → B) :=
  { hP with
    adjoin_eq_top := by
      rw [eq_top_iff, ← hP.adjoin_eq_top]
      apply Algebra.adjoin_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, by simp⟩ }

theorem isLogDerivationPair_append {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b) {k : ℕ} (u : Fin k → B) :
    IsLogDerivationPair δ cT pi (Fin.append b u) :=
  { hP with
    adjoin_eq_top := by
      rw [eq_top_iff, ← hP.adjoin_eq_top]
      apply Algebra.adjoin_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castAdd k j, by simp⟩ }

def graphPointedDatum (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A))
    (b : Fin m → B) (G : MvPolynomial (Fin m) A) (τ : B →+* T) : PointedDatum.{u, v} T :=
  ⟨Polynomial (MvPolynomial (Fin m) A), polynomialDatum (presentationDatum cT D0 b) G, m + 1,
    (τ.comp (MvPolynomial.aeval (R := A) b).toRingHom).comp (Polynomial.evalRingHom G)⟩

theorem graphPointedDatum_ok {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b)
    {D0 : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)} (hD : IsPresentationAction δ D0)
    (G : MvPolynomial (Fin m) A) (τ : B →+* T) : (graphPointedDatum cT D0 b G τ).IsDatumWithIdealInKer := by
  refine ⟨polynomialDatum_isLieDatum _ G (presentationDatum_isLieDatum hP hD), ?_⟩
  show (presentationDatum cT D0 b).ideal.map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C G} ≤ RingHom.ker _
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : MvPolynomial.aeval b x = 0 := hx
    show τ (MvPolynomial.aeval b ((Polynomial.C x).eval G)) = 0
    rw [Polynomial.eval_C, hx', map_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show τ (MvPolynomial.aeval b ((Polynomial.X - Polynomial.C G).eval G)) = 0
    simp

theorem isRestrictionMove_graphPointedDatum (D0 : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)) (b : Fin m → B)
    (G : MvPolynomial (Fin m) A) (τ : B →+* T) :
    IsRestrictionMove (graphPointedDatum cT D0 b G τ) (presentationPointedDatum cT D0 b τ) :=
  ⟨Polynomial.X - Polynomial.C G, Pi.single (Fin.last (presentationDatum cT D0 b).rank) 1,
    Polynomial.evalRingHom G, polynomialDatumRestrict _ G, polynomialDatum_isRestriction _ G, rfl, rfl⟩

theorem p0_snoc (b : Fin m → B) (G : MvPolynomial (Fin m) A) :
    presentationKer (A := A) (Fin.snoc b (MvPolynomial.aeval b G) : Fin (m + 1) → B) =
                   (((presentationKer (A := A) b).map Polynomial.C) ⊔ Ideal.span {Polynomial.X - Polynomial.C G}).map (adjoinLastVar A m) := by
  have key : ∀ p, adjoinLastVar A m p ∈ presentationKer (A := A) (Fin.snoc b (MvPolynomial.aeval b G) : Fin (m + 1) → B) ↔
      p.eval G ∈ presentationKer (A := A) b := by
    intro p
    simp only [presentationKer, RingHom.mem_ker]
    rw [aeval_snoc_adjoinLastVar]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, rfl⟩ := adjoinLastVar_surjective f
    have hp : p.eval G ∈ presentationKer (A := A) b := (key p).1 hf
    have hsplit : p = (p - Polynomial.C (p.eval G)) + Polynomial.C (p.eval G) := by ring
    rw [hsplit]
    apply Ideal.mem_map_of_mem
    apply Ideal.add_mem
    · apply Ideal.mem_sup_right
      rw [Ideal.mem_span_singleton]
      exact Polynomial.X_sub_C_dvd_sub_C_eval
    · apply Ideal.mem_sup_left
      exact Ideal.mem_map_of_mem _ hp
  · rw [Ideal.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, key, Polynomial.eval_C]
      exact hx
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, key]
      simp

theorem derivation_adjoinLastVar {D0 : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)}
    {D1 : Fin (ρ + (m + 1)) → IntDerivation (MvPolynomial (Fin (m + 1)) A)}
    (hD0 : IsPresentationAction δ D0) (hD1 : IsPresentationAction δ D1) (b : Fin m → B) (G : MvPolynomial (Fin m) A)
    (h : ρ + m + 1 = ρ + (m + 1)) (i : Fin (ρ + m + 1)) (f : Polynomial (MvPolynomial (Fin m) A)) :
    D1 (Fin.cast h i) (adjoinLastVar A m f) = adjoinLastVar A m ((polynomialDatum (presentationDatum cT D0 b) G).derivation i f) := by
  have hl : ∀ p, (polynomialDatum (presentationDatum cT D0 b) G).derivation (Fin.last (ρ + m)) p = Polynomial.derivative p :=
    polynomialDatum_derivation_last (presentationDatum cT D0 b) G
  have hcs : ∀ (k : Fin (ρ + m)) p, (polynomialDatum (presentationDatum cT D0 b) G).derivation k.castSucc p = derivationCoeffwise (D0 k) p :=
    fun k p => polynomialDatum_derivation_castSucc (presentationDatum cT D0 b) G k p
  induction i using Fin.lastCases with
  | last =>
    have hidx : Fin.cast h (Fin.last (ρ + m)) = Fin.natAdd ρ (Fin.last m) := Fin.ext (by simp)
    refine derivation_polynomial_ext_along (adjoinLastVar A m) _ _ ?_ ?_ f
    · intro q
      rw [hl, Polynomial.derivative_C, map_zero, adjoinLastVar_C, hidx]
      have := derivation_mvPolynomial_ext_along (rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
        (D1 (Fin.natAdd ρ (Fin.last m))) 0 ?_ ?_ q
      · simpa using this
      · intro a
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, Derivation.zero_apply, map_zero]
        exact hD1.2.2.1 _ _
      · intro j
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, hD1.2.2.2,
          Derivation.zero_apply, map_zero]
        simp [(Fin.castSucc_ne_last j).symm]
    · rw [hl, Polynomial.derivative_X, map_one, adjoinLastVar_X, hidx, hD1.2.2.2]
      simp
  | cast k =>
    refine derivation_polynomial_ext_along (adjoinLastVar A m) _ _ ?_ ?_ f
    · intro q
      rw [hcs, derivationCoeffwise_constant, adjoinLastVar_C, adjoinLastVar_C]
      show D1 (Fin.cast h k.castSucc) (rename Fin.castSucc q) = rename Fin.castSucc (D0 k q)
      induction k using Fin.addCases with
      | left a =>
        have hidx : Fin.cast h (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
        rw [hidx]
        have := derivation_mvPolynomial_ext_along (rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
          (D1 (Fin.castAdd (m + 1) a)) (D0 (Fin.castAdd m a)) ?_ ?_ q
        · simpa using this
        · intro x; simp [hD1.1, hD0.1]
        · intro j; simp [hD1.2.1, hD0.2.1]
      | right j =>
        have hidx : Fin.cast h (Fin.natAdd ρ j).castSucc = Fin.natAdd ρ j.castSucc := Fin.ext rfl
        rw [hidx]
        have := derivation_mvPolynomial_ext_along (rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
          (D1 (Fin.natAdd ρ j.castSucc)) (D0 (Fin.natAdd ρ j)) ?_ ?_ q
        · simpa using this
        · intro x; simp [hD1.2.2.1, hD0.2.2.1]
        · intro j'
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, hD1.2.2.2, hD0.2.2.2,
            Fin.castSucc_inj]
          split_ifs <;> simp
    · rw [hcs, derivationCoeffwise_X, map_zero, adjoinLastVar_X]
      induction k using Fin.addCases with
      | left a =>
        have hidx : Fin.cast h (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
        rw [hidx, hD1.2.1]
      | right j =>
        have hidx : Fin.cast h (Fin.natAdd ρ j).castSucc = Fin.natAdd ρ j.castSucc := Fin.ext rfl
        rw [hidx, hD1.2.2.2]
        simp [Fin.castSucc_ne_last j]

theorem isBaseChangeMove_graphPointedDatum {D0 : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)}
    {D1 : Fin (ρ + (m + 1)) → IntDerivation (MvPolynomial (Fin (m + 1)) A)}
    (hD0 : IsPresentationAction δ D0) (hD1 : IsPresentationAction δ D1) (b : Fin m → B) (G : MvPolynomial (Fin m) A)
    (τ : B →+* T) :
    IsBaseChangeMove (graphPointedDatum cT D0 b G τ)
      (presentationPointedDatum cT D1 (Fin.snoc b (MvPolynomial.aeval b G) : Fin (m + 1) → B) τ) := by
  refine ⟨adjoinLastVar A m, rfl, 1, by simp, ?_, p0_snoc b G, ?_, rfl⟩
  · intro i f
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact derivation_adjoinLastVar hD0 hD1 b G _ i f
  · apply RingHom.ext
    intro (p : Polynomial (MvPolynomial (Fin m) A))
    show τ (MvPolynomial.aeval _ (adjoinLastVar A m p)) = τ (MvPolynomial.aeval b (p.eval G))
    rw [aeval_snoc_adjoinLastVar]

theorem zigzag_presentationPointedDatum_snoc {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b) (c : B) (τ : B →+* T) :
    MoveZigzag (presentationPointedDatum cT (canonicalPresentationAction δ) (Fin.snoc b c : Fin (m + 1) → B) τ) (presentationPointedDatum cT (canonicalPresentationAction δ) b τ) := by
  have hc : c ∈ (⊤ : Subalgebra A B) := Algebra.mem_top
  rw [← hP.adjoin_eq_top, Algebra.adjoin_range_eq_range_aeval] at hc
  obtain ⟨G, hG⟩ := hc
  have hG' : MvPolynomial.aeval b G = c := hG
  subst hG'
  exact MoveZigzag.head (presentationPointedDatum_ok (isLogDerivationPair_snoc hP _) (isPresentationAction_canonicalPresentationAction δ) τ)
    (Or.inr (Or.inl (isBaseChangeMove_graphPointedDatum (isPresentationAction_canonicalPresentationAction δ) (isPresentationAction_canonicalPresentationAction δ) b G τ)))
    (zigzag_of_isMove (graphPointedDatum_ok hP (isPresentationAction_canonicalPresentationAction δ) G τ) (presentationPointedDatum_ok hP (isPresentationAction_canonicalPresentationAction δ) τ)
      (Or.inr (Or.inr (Or.inl (isRestrictionMove_graphPointedDatum _ b G τ)))))

theorem zigzag_presentationPointedDatum_append {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b) (τ : B →+* T) :
    ∀ (k : ℕ) (u : Fin k → B),
      MoveZigzag (presentationPointedDatum cT (canonicalPresentationAction δ) b τ) (presentationPointedDatum cT (canonicalPresentationAction δ) (Fin.append b u) τ) := by
  intro k
  induction k with
  | zero =>
    intro u
    have e : Fin.append b u = b := by
      funext i
      have := Fin.append_left b u i
      simpa using this
    rw [e]
    exact MoveZigzag.refl _ (presentationPointedDatum_ok hP (isPresentationAction_canonicalPresentationAction δ) τ)
  | succ k ih =>
    intro u
    rw [← Fin.snoc_init_self u, Fin.append_snoc]
    exact zigzag_trans (ih (Fin.init u)) (zigzag_symm (zigzag_presentationPointedDatum_snoc (isLogDerivationPair_append hP (Fin.init u)) _ τ))

end moves

end Foliation.AllRanks.Global.Stages

end
