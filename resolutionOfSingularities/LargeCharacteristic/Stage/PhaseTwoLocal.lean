import LargeCharacteristic.Stage.GeneralStepPoints
import LargeCharacteristic.BlowUp.FlatLocal
import LargeCharacteristic.Stage.RegularLocalCriteria
import LargeCharacteristic.Stage.PlusGenerators
import LargeCharacteristic.Stage.PlusDimension
import LargeCharacteristic.Stage.HomogeneousRegularSystem
import LargeCharacteristic.Stage.LatticeIndexDrop
import LargeCharacteristic.Stage.MonomialPresentation
import LargeCharacteristic.Stage.LaurentAdjoinQuotient
import LargeCharacteristic.Stage.PlusQuotient
import LargeCharacteristic.Stage.PlusTLocal

noncomputable section

open IsLocalRing

namespace LargeCharacteristic

namespace PhaseTwoLocal

theorem isRegularLocalRing_of_span_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {e : ℕ} (z : Fin e → O) (hz : Ideal.span (Set.range z) = maximalIdeal O)
    (hdim : ((e : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O) :
    IsRegularLocalRing O ∧
      ∀ a : Fin e → O, ∑ i, a i * z i ∈ maximalIdeal O ^ 2 → ∀ i, a i ∈ maximalIdeal O :=
  regularLocalCriteria_of_span_eq z hz hdim

theorem isRegularLocalRing_of_quotient {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (S : O) (hS : S ∈ maximalIdeal O) (hSnz : S ∈ nonZeroDivisors O)
    [IsRegularLocalRing (O ⧸ Ideal.span {S})] {s : ℕ} (z : Fin s → O)
    (hzm : ∀ i, z i ∈ maximalIdeal O)
    (hz : ∀ a : Fin s → O ⧸ Ideal.span {S},
      ∑ i, a i * Ideal.Quotient.mk (Ideal.span {S}) (z i) ∈ maximalIdeal (O ⧸ Ideal.span {S}) ^ 2 →
        ∀ i, a i ∈ maximalIdeal (O ⧸ Ideal.span {S})) :
    IsRegularLocalRing O ∧
      ∀ (a₀ : O) (a : Fin s → O), a₀ * S + ∑ i, a i * z i ∈ maximalIdeal O ^ 2 →
        a₀ ∈ maximalIdeal O ∧ ∀ i, a i ∈ maximalIdeal O :=
  regularLocalCriteria_of_quotient S hS hSnz z hzm hz

open Classical in

theorem isRegularLocalRing_localization_mvPolynomial {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {a : ℕ} (t : Fin a → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hdim : ((a : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A) {s : ℕ}
    (Q : Ideal (MvPolynomial (Fin s) A)) [Q.IsPrime]
    (hQ : Q.comap MvPolynomial.C = maximalIdeal A) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      ∀ (α : Fin a → Localization.AtPrime Q) (β : Fin s → Localization.AtPrime Q),
        ∑ i, α i * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.C (t i)) +
            ∑ k ∈ Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q),
              β k * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.X k) ∈
          maximalIdeal (Localization.AtPrime Q) ^ 2 →
        (∀ i, α i ∈ maximalIdeal (Localization.AtPrime Q)) ∧
          ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal (Localization.AtPrime Q) :=
  regularLocalCriteria_localization_mvPolynomial t ht hdim Q hQ

variable {R : Type*} [CommRing R] {r : ℕ}

open Classical in

theorem exists_homogeneous_regular_system (st : AffineStage R r) [IsNoetherianRing st.algebra]
    (q : Ideal st.algebra) [q.IsPrime] (hq : IsHomogeneousIdealOf q)
    (hreg : IsRegularLocalRing (Localization.AtPrime q))
    (hind : ∀ a : Fin r → Localization.AtPrime q,
      (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
          a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2 →
      ∀ j, st.tauElem j ∈ q → a j ∈ maximalIdeal (Localization.AtPrime q)) :
    ∃ (e : ℕ) (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ) (ι : ∀ j, st.tauElem j ∈ q → Fin e),
      (∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i) ∧ t i ∈ q) ∧
      Ideal.span (Set.range fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) =
        maximalIdeal (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) = ((e : ℕ∞) : WithBot ℕ∞) ∧
      (∀ j (hj : st.tauElem j ∈ q), t (ι j hj) = st.tauElem j) ∧
      ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ q) (h₂ : st.tauElem j₂ ∈ q), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂ :=
  HomogeneousRegularSystem.exists_system st q hq hreg hind

theorem ringKrullDim_le_of_plusT_notMem {st : AffineStage R r} (D : st.StageFiltration)
    (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime] (hT : D.plusT ∉ qp) :
    ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) ≤
      ringKrullDim (Localization.AtPrime (qp.comap (D.toPlus M j hM))) := by
  exact D.plusDimension_ringKrullDim_le M j hM qp hT

theorem span_eq_maximalIdeal_of_plusT_notMem {st : AffineStage R r} (D : st.StageFiltration)
    [IsNoetherianRing st.algebra] (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hqp : IsHomogeneousIdealOf qp) (hT : D.plusT ∉ qp)
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i))
    (htq : ∀ i, t i ∈ qp.comap D.includeBase)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (t' : Fin e → (D.next M j hM).algebra) (c : Fin e → ℤ)
    (ht' : ∀ i, ((D.toPlus M j hM (t' i) : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree (t i : Laurent R r) *
        Laurent.monomial (Pi.single (Fin.last r) (c i)) 1) :
    Ideal.span (Set.range fun i => algebraMap (D.next M j hM).algebra
        (Localization.AtPrime (qp.comap (D.toPlus M j hM))) (t' i)) =
      maximalIdeal (Localization.AtPrime (qp.comap (D.toPlus M j hM))) :=
  PlusGenerators.span_eq_maximalIdeal D M j hM qp hqp hT t d ht htq hspan t' c ht'

def laurentAdjoin {O : Type*} [CommRing O] {e : ℕ} (t : Fin e → O) (a : Fin e → ℕ) :
    Subalgebra O (LaurentPolynomial O) :=
  Algebra.adjoin O (insert (LaurentPolynomial.T 1)
    (Set.range fun i => LaurentPolynomial.C (t i) * LaurentPolynomial.T (-(a i : ℤ))))

theorem laurentAdjoin_T_mem {O : Type*} [CommRing O] {e : ℕ} (t : Fin e → O) (a : Fin e → ℕ) :
    LaurentPolynomial.T 1 ∈ laurentAdjoin t a :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem laurentAdjoin_gen_mem {O : Type*} [CommRing O] {e : ℕ} (t : Fin e → O) (a : Fin e → ℕ)
    (i : Fin e) : LaurentPolynomial.C (t i) * LaurentPolynomial.T (-(a i : ℤ)) ∈ laurentAdjoin t a :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem exists_equiv_mvPolynomial_quotient_laurentAdjoin {k : Type*} [Field k] {p : ℕ}
    [Fact p.Prime] [CharP k p] {O : Type*} [CommRing O] [Algebra k O] [IsRegularLocalRing O] {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O)
    (hdim : ringKrullDim O = ((e : ℕ∞) : WithBot ℕ∞)) (a : Fin e → ℕ) :
    ∃ φ : MvPolynomial {i // 0 < a i} (O ⧸ Ideal.span (t '' {i | 0 < a i})) ≃+*
        (laurentAdjoin t a ⧸ Ideal.span {(⟨LaurentPolynomial.T 1, laurentAdjoin_T_mem t a⟩ :
          laurentAdjoin t a)}),
      (∀ x : O, φ (MvPolynomial.C (Ideal.Quotient.mk _ x)) =
        Ideal.Quotient.mk _ (algebraMap O (laurentAdjoin t a) x)) ∧
      ∀ i : {i // 0 < a i}, φ (MvPolynomial.X i) =
        Ideal.Quotient.mk _ (⟨_, laurentAdjoin_gen_mem t a i⟩ : laurentAdjoin t a) :=
  laurentAdjoinQuotient_equiv t a ht hdim (laurentAdjoin t a) rfl

theorem exists_quotientEquiv_of_plusT_mem {st : AffineStage R r} (D : st.StageFiltration)
    (hR1 : ∀ (x : st.algebra) (l : Fin r → ℤ) (i : ℤ), (x : Laurent R r).IsHomogeneousOfDegree l →
      x ∈ D.FF i → ∃ i' : ℤ, i ≤ i' ∧ i' < i + D.nu ∧
        (D.nu : ℤ) ∣ i' - ∑ k, (D.eps k : ℤ) * l k ∧ x ∈ D.FF i')
    (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime] (hqp : IsHomogeneousIdealOf qp)
    (hT : D.plusT ∈ qp) :
    ∃ φ : (Localization.AtPrime (qp.comap (D.toPlus M j hM)) ⧸
        Ideal.span {(algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
          ((D.next M j hM).tauElem (Fin.last r)))}) ≃+*
      (Localization.AtPrime qp ⧸ Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}),
      ∀ x : (D.next M j hM).algebra,
        φ (Ideal.Quotient.mk _ (algebraMap (D.next M j hM).algebra
            (Localization.AtPrime (qp.comap (D.toPlus M j hM))) x)) =
          Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp) (D.toPlus M j hM x)) := by
  exact D.plusQuotient_exists_quotientEquiv hR1 M j hM qp hT

open Classical in

theorem isRegularLocalRing_quotient_plusT {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] [Algebra k R]
    {st : AffineStage R r} (D : st.StageFiltration) (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hqp : IsHomogeneousIdealOf qp) (hT : D.plusT ∈ qp)
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap D.includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ) (a : Fin e → ℕ)
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i) ∧ t i ∈ qp.comap D.includeBase)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) = ((e : ℕ∞) : WithBot ℕ∞))
    (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (ι : ∀ j', st.tauElem j' ∈ qp.comap D.includeBase → Fin e)
    (hι : ∀ j' (hj' : st.tauElem j' ∈ qp.comap D.includeBase),
      t (ι j' hj') = st.tauElem j' ∧ a (ι j' hj') = D.eps j')
    (hιinj : ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ qp.comap D.includeBase)
      (h₂ : st.tauElem j₂ ∈ qp.comap D.includeBase), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂) :
    IsRegularLocalRing (Localization.AtPrime qp ⧸
        Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}) ∧
      ∀ α : Fin r → Localization.AtPrime qp ⧸
          Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT},
        (∑ j' ∈ Finset.univ.filter
            (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp),
          α j' * Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp)
            (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))))) ∈
          ((maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}))) ^ 2 →
        ∀ j', D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp →
          α j' ∈ (maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT})) :=
  D.plusTLocal_main M j hM qp hT hreg t a hspan hdim hFF ι hι hιinj
    (fun O i1 i2 i3 _ t ht hdim a =>
      @exists_equiv_mvPolynomial_quotient_laurentAdjoin k _ p _ _ O i1 i2 i3 _ t ht hdim a)
    (fun A i1 i2 i3 _ t ht hdim _ Q i4 hQ =>
      @isRegularLocalRing_localization_mvPolynomial A i1 i2 i3 _ t ht hdim _ Q i4 hQ)

theorem index_lt_of_mem (M : AddSubgroup (Fin r → ℤ)) (M' : AddSubgroup (Fin (r + 1) → ℤ))
    (n : ℕ) (hn : 1 ≤ n) (ε : Fin r → ℕ) (hε : ∀ l ∈ M, (n : ℤ) ∣ ∑ i, (ε i : ℤ) * l i)
    (hbase : ∀ l ∈ M, (Fin.snoc l ((∑ i, (ε i : ℤ) * l i) / n) : Fin (r + 1) → ℤ) ∈ M')
    (d₀ : Fin r → ℤ) (K₀ : ℤ) (a₀ : ℕ) (ha₀ : 1 ≤ a₀) (ha₀n : a₀ < n)
    (hK₀ : (n : ℤ) * K₀ - ∑ i, (ε i : ℤ) * d₀ i = -(a₀ : ℤ))
    (hw₀ : (Fin.snoc d₀ K₀ : Fin (r + 1) → ℤ) ∈ M') (hfin : M.index ≠ 0) :
    0 < M'.index ∧ M'.index < M.index := by
  exact LatticeIndexDrop.index_lt_of_mem M M' n hn ε hε hbase d₀ K₀ a₀ ha₀ ha₀n hK₀ hw₀ hfin

theorem exists_notMem_of_monomial_presentation {st : AffineStage R r} (D : st.StageFiltration)
    (qp : Ideal D.plus) [qp.IsPrime] {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
    (htF : ∀ k, t k ∈ D.FF (a k))
    (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (y : D.plus) (v : Fin (r + 1) → ℤ) (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v)
    (hv : v (Fin.last r) < 0) (hyq : y ∉ qp) :
    ∃ k, 0 < a k ∧ ∀ z : D.plus, (z : Laurent R (r + 1)) =
        AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree (t k : Laurent R r) *
          Laurent.monomial (Pi.single (Fin.last r) (-(a k : ℤ))) 1 → z ∉ qp := by
  exact MonomialPresentation.exists_notMem D qp t a hFF y v hy hv hyq

end PhaseTwoLocal

end LargeCharacteristic

end
