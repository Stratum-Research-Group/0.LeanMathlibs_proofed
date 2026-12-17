import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Global.Stages.StageDataStep

noncomputable section

universe u v

namespace Foliation.AllRanks.Global.Stages.Presentation

open Resolution MvPolynomial

section general

variable {M : Type v} [CommRing M]

def derivationOfLeibniz (δ : M → M) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : IntDerivation M where
  toFun := δ
  map_add' := hadd
  map_smul' z a := by
    have := map_zsmul (AddMonoidHom.mk' δ hadd) z a
    simpa using this
  map_one_eq_zero' := by
    have := hmul 1 1
    simp only [mul_one] at this
    linear_combination -this
  leibniz' a b := by
    show δ (a * b) = a • δ b + b • δ a
    simp only [smul_eq_mul]; exact hmul a b

lemma derivationOfLeibniz_apply (δ : M → M) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) (a : M) : derivationOfLeibniz δ hadd hmul a = δ a := rfl

theorem anchor_of_commutator (Δ : DerivationDatum M)
    (h : ∀ i j f, Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f) = ∑ k, Δ.structConst i j k * Δ.derivation k f)
    (a b : Fin Δ.rank → M) (f : M) :
    Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f) := by
  have e1 : ∀ a b : Fin Δ.rank → M, Δ.action a (Δ.action b f) =
      (∑ i, ∑ j, a i * b j * Δ.derivation i (Δ.derivation j f)) + ∑ j, Δ.action a (b j) * Δ.derivation j f := by
    intro a b
    simp only [DerivationDatum.action, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have e2 : Δ.action (Δ.bracket a b) f = (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f) +
      (∑ k, Δ.action a (b k) * Δ.derivation k f) - ∑ k, Δ.action b (a k) * Δ.derivation k f := by
    show ∑ k, Δ.bracket a b k * Δ.derivation k f = _
    simp only [DerivationDatum.bracket, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have key : (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f) =
      (∑ i, ∑ j, a i * b j * Δ.derivation i (Δ.derivation j f)) - ∑ i, ∑ j, b i * a j * Δ.derivation i (Δ.derivation j f) := by
    calc (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f)
        = ∑ k, ∑ i, ∑ j, a i * b j * (Δ.structConst i j k * Δ.derivation k f) := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
            (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)))
      _ = ∑ i, ∑ j, ∑ k, a i * b j * (Δ.structConst i j k * Δ.derivation k f) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, a i * b j * (Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f)) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [h, Finset.mul_sum]
      _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [e2, key, e1, e1]
  ring

theorem derivation_mapsTo_map_ideal {N : Type v} [CommRing N] (σ : N →+* M) (I : Ideal N) (D : IntDerivation M)
    (h : ∀ x ∈ I, D (σ x) ∈ I.map σ) : ∀ f ∈ I.map σ, D f ∈ I.map σ := by
  intro f hf
  rw [Ideal.map, Ideal.span] at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Ideal.add_mem _ hy hz
  | smul c y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ ?_)
    rw [Ideal.map, Ideal.span]; exact hy'

end general

section mv

variable {A : Type v} [CommRing A] {n : ℕ}

theorem mvPolynomial_derivation_eq_zero (E : IntDerivation (MvPolynomial (Fin n) A)) (hC : ∀ a, E (C a) = 0)
    (hX : ∀ j, E (X j) = 0) (p : MvPolynomial (Fin n) A) : E p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, hp, hq, add_zero]
  | mul_X p j hp => rw [Derivation.leibniz, hp, hX]; simp

def coeffwiseMap (d : IntDerivation A) (p : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  ∑ u ∈ p.support, monomial u (d (p.coeff u))

lemma coeffwiseMap_coeff (d : IntDerivation A) (p : MvPolynomial (Fin n) A) (u : Fin n →₀ ℕ) :
    (coeffwiseMap d p).coeff u = d (p.coeff u) := by
  classical
  simp only [coeffwiseMap, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

lemma coeffwiseMap_add (d : IntDerivation A) (p q : MvPolynomial (Fin n) A) : coeffwiseMap d (p + q) = coeffwiseMap d p + coeffwiseMap d q := by
  ext u; simp only [coeffwiseMap_coeff, MvPolynomial.coeff_add_apply, map_add]

lemma coeffwiseMap_monomial (d : IntDerivation A) (u : Fin n →₀ ℕ) (a : A) :
    coeffwiseMap d (monomial u a) = monomial u (d a) := by
  classical
  ext v; simp only [coeffwiseMap_coeff, coeff_monomial]
  split_ifs <;> simp

lemma coeffwiseMap_mul (d : IntDerivation A) (p q : MvPolynomial (Fin n) A) :
    coeffwiseMap d (p * q) = p * coeffwiseMap d q + q * coeffwiseMap d p := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, coeffwiseMap_add, hp, hp', coeffwiseMap_add]; ring
  | monomial u a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, coeffwiseMap_add, hq, hq', coeffwiseMap_add]; ring
    | monomial u' b =>
      rw [monomial_mul, coeffwiseMap_monomial, coeffwiseMap_monomial, coeffwiseMap_monomial, monomial_mul, monomial_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, add_comm u' u]

def coeffwiseDerivation (d : IntDerivation A) : IntDerivation (MvPolynomial (Fin n) A) :=
  derivationOfLeibniz (coeffwiseMap d) (coeffwiseMap_add d) (coeffwiseMap_mul d)

lemma coeffwiseDerivation_C (d : IntDerivation A) (x : A) : coeffwiseDerivation (n := n) d (C x) = C (d x) := by
  show coeffwiseMap d (C x) = _
  rw [← monomial_zero', coeffwiseMap_monomial, monomial_zero']

lemma coeffwiseDerivation_X (d : IntDerivation A) (j : Fin n) : coeffwiseDerivation (n := n) d (X j) = 0 := by
  show coeffwiseMap d (X j) = _
  rw [X, coeffwiseMap_monomial, Derivation.map_one_eq_zero, monomial_zero]

def presentationAction {ρ : ℕ} (δ : Fin ρ → IntDerivation A) : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A) :=
  Fin.addCases (fun a => coeffwiseDerivation (δ a)) (fun j => (pderiv j).restrictScalars ℤ)

theorem presentationAction_isPresentationAction {ρ : ℕ} (δ : Fin ρ → IntDerivation A) : IsPresentationAction δ (presentationAction (n := n) δ) := by
  refine ⟨fun a x => ?_, fun a j => ?_, fun j x => ?_, fun j j' => ?_⟩
  · simp only [presentationAction, Fin.addCases_left]; exact coeffwiseDerivation_C _ _
  · simp only [presentationAction, Fin.addCases_left]; exact coeffwiseDerivation_X _ _
  · simp only [presentationAction, Fin.addCases_right, Derivation.coe_restrictScalars]; exact pderiv_C
  · simp only [presentationAction, Fin.addCases_right, Derivation.coe_restrictScalars]
    rw [pderiv_X, Pi.single_apply]
    by_cases h : j = j'
    · subst h; simp
    · simp [h, Ne.symm h]

lemma derivation_ite_one_zero {R : Type v} [CommRing R] (D : IntDerivation R) (P : Prop) [Decidable P] :
    D (if P then (1 : R) else 0) = 0 := by
  split_ifs <;> simp

section comm

variable {ρ : ℕ} {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A}
  {D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)}

lemma presentationStructureConst_castAdd_castAdd_castAdd (a a' c : Fin ρ) :
    presentationStructureConst (n := n) cT (Fin.castAdd n a) (Fin.castAdd n a') (Fin.castAdd n c) = C (cT a a' c) := by
  simp [presentationStructureConst]

lemma presentationStructureConst_castAdd_castAdd_natAdd (a a' : Fin ρ) (j : Fin n) :
    presentationStructureConst (n := n) cT (Fin.castAdd n a) (Fin.castAdd n a') (Fin.natAdd ρ j) = 0 := by
  simp [presentationStructureConst]

lemma presentationStructureConst_natAdd_left (j : Fin n) (i l : Fin (ρ + n)) : presentationStructureConst (n := n) cT (Fin.natAdd ρ j) i l = 0 := by
  simp [presentationStructureConst]

lemma presentationStructureConst_castAdd_natAdd (a : Fin ρ) (j : Fin n) (l : Fin (ρ + n)) :
    presentationStructureConst (n := n) cT (Fin.castAdd n a) (Fin.natAdd ρ j) l = 0 := by
  simp [presentationStructureConst]

theorem presentationAction_commutator (hb : ∀ a a' x, δ a (δ a' x) - δ a' (δ a x) = ∑ c, cT a a' c * δ c x)
    (hD : IsPresentationAction δ D0) (i j : Fin (ρ + n)) (f : MvPolynomial (Fin n) A) :
    D0 i (D0 j f) - D0 j (D0 i f) = ∑ k, presentationStructureConst cT i j k * D0 k f := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  let E : IntDerivation (MvPolynomial (Fin n) A) := derivationOfLeibniz
    (fun g => D0 i (D0 j g) - D0 j (D0 i g) - ∑ k, presentationStructureConst cT i j k * D0 k g)
    (fun a b => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun a b => by
      simp only [Derivation.leibniz, map_add, smul_eq_mul]
      have : ∑ k, presentationStructureConst cT i j k * (a * D0 k b + b * D0 k a) =
          a * ∑ k, presentationStructureConst cT i j k * D0 k b + b * ∑ k, presentationStructureConst cT i j k * D0 k a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]; ring)
  have hE : ∀ g, E g = 0 := by
    apply mvPolynomial_derivation_eq_zero
    · intro x
      show D0 i (D0 j (C x)) - D0 j (D0 i (C x)) - ∑ k, presentationStructureConst cT i j k * D0 k (C x) = 0
      rw [Fin.sum_univ_add]
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left a' =>
          simp only [h1, presentationStructureConst_castAdd_castAdd_castAdd, presentationStructureConst_castAdd_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero]
          rw [← map_sub, hb, map_sum]
          simp only [map_mul, sub_self]
        | right j =>
          simp only [h1, h3, presentationStructureConst_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero, map_zero]
          simp
      | right j' =>
        simp only [presentationStructureConst_natAdd_left, zero_mul, Finset.sum_const_zero, add_zero]
        induction j using Fin.addCases with
        | left a' => simp [h1, h3]
        | right j => simp [h3]
    · intro l
      show D0 i (D0 j (X l)) - D0 j (D0 i (X l)) - ∑ k, presentationStructureConst cT i j k * D0 k (X l) = 0
      rw [Fin.sum_univ_add]
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left a' =>
          simp only [h2, presentationStructureConst_castAdd_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero, map_zero, mul_zero,
            sub_zero]
        | right j =>
          simp only [h2, h4, presentationStructureConst_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero, map_zero,
            derivation_ite_one_zero, mul_zero, sub_zero]
      | right j' =>
        simp only [presentationStructureConst_natAdd_left, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
        induction j using Fin.addCases with
        | left a' => simp only [h2, h4, map_zero, derivation_ite_one_zero, sub_zero]
        | right j => simp only [h4, derivation_ite_one_zero, sub_zero]
  have := hE f
  simp only [E, derivationOfLeibniz_apply] at this
  exact sub_eq_zero.mp this

end comm

end mv

end Foliation.AllRanks.Global.Stages.Presentation

namespace Foliation.AllRanks.Global.Stages

open Resolution MvPolynomial Presentation

theorem presentationDatum_isLieDatum {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A} {pi : Ideal A} {b : Fin n → B}
    (hP : IsLogDerivationPair δ cT pi b) {D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)}
    (hD : IsPresentationAction δ D0) : (presentationDatum cT D0 b).IsLieDatum := by
  have := hP.isNoetherianRing_source
  refine ⟨inferInstance, ?_, anchor_of_commutator _ (presentationAction_commutator hP.lie_eq_sum hD)⟩
  intro m hm
  have := (hP.natCast_isUnit m hm).map (C : A →+* MvPolynomial (Fin n) A)
  simpa using this

theorem presentationAction_mapsTo_map_pi {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A} {pi : Ideal A} {b : Fin n → B}
    (hP : IsLogDerivationPair δ cT pi b) {D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)}
    (hD : IsPresentationAction δ D0) (i : Fin (ρ + n)) :
    ∀ f ∈ pi.map (C : A →+* MvPolynomial (Fin n) A),
      D0 i f ∈ pi.map (C : A →+* MvPolynomial (Fin n) A) := by
  apply derivation_mapsTo_map_ideal
  intro x hx
  induction i using Fin.addCases with
  | left a => rw [hD.1]; exact Ideal.mem_map_of_mem _ (hP.logarithmic a x hx)
  | right j => rw [hD.2.2.1]; exact Ideal.zero_mem _

theorem presentationIsDatum : PresentationIsDatum.{v} := by
  intro A B _ _ _ ρ n δ cT pi b hP
  exact ⟨⟨presentationAction δ, presentationAction_isPresentationAction δ⟩, fun D0 hD =>
    ⟨presentationDatum_isLieDatum hP hD, fun i => presentationAction_mapsTo_map_pi hP hD i⟩⟩

end Foliation.AllRanks.Global.Stages

end
