import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.NoetherNormalization.IntegralElements
open Polynomial

universe u

namespace Desingularization.LogResolution.DeckTransformations.IntegralAdjoin

theorem isIntegral_adjoin_of_relation_algebraicClosure {k₀ κ : Type u} [Field k₀] [Field κ] [Algebra k₀ κ] {m : ℕ}
    (w : Fin m → MvPolynomial (Fin m) κ) (f : MvPolynomial (Fin m) κ) (n : ℕ)
    (c : Fin n → MvPolynomial (Fin m) (algebraicClosure k₀ κ))
    (h : f ^ n + ∑ i, MvPolynomial.aeval w (c i) * f ^ (i : ℕ) = 0) :
    IsIntegral (Algebra.adjoin k₀ (Set.range w)) f := by
  let K := algebraicClosure k₀ κ
  let U : Subalgebra k₀ (MvPolynomial (Fin m) κ) :=
    Algebra.adjoin k₀ (Set.range w ∪ Set.range (algebraMap K (MvPolynomial (Fin m) κ)))
  have hUmem : ∀ p : MvPolynomial (Fin m) K, MvPolynomial.aeval w p ∈ U := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
  have hfU : IsIntegral U f := Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_of_monic_eq_zero U f n _ (fun i => hUmem _) h
  refine Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_trans _ U ?_ hfU
  intro u hu
  have hle : U ≤ (integralClosure (Algebra.adjoin k₀ (Set.range w)) _).restrictScalars k₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
    · exact isIntegral_algebraMap
        (x := (⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k₀ (Set.range w)))
    · have h1 : IsIntegral k₀ (x : κ) := (mem_algebraicClosure_iff.1 x.2).isIntegral
      have h2 := h1.map (IsScalarTower.toAlgHom k₀ κ (MvPolynomial (Fin m) κ))
      have e : algebraMap K (MvPolynomial (Fin m) κ) x = algebraMap κ (MvPolynomial (Fin m) κ) x := rfl
      show IsIntegral _ (algebraMap K (MvPolynomial (Fin m) κ) x)
      rw [e]
      exact h2.tower_top
  exact hle hu

set_option maxHeartbeats 800000 in
theorem isIntegral_adjoin_of_isIntegral_of_isAlgebraic {k₀ κ : Type u} [Field k₀] [Field κ] [IsAlgClosed κ] [Algebra k₀ κ] {m : ℕ}
    (hF : Desingularization.LogResolution.DeckTransformations.LinearDisjointOfFreeOverAlgClosed.{u}) (w : Fin m → MvPolynomial (Fin m) κ) (hw : AlgebraicIndependent κ w)
    (f : MvPolynomial (Fin m) κ) (hint : IsIntegral (Algebra.adjoin κ (Set.range w)) f)
    (halg : IsAlgebraic (Algebra.adjoin k₀ (Set.range w)) f) :
    IsIntegral (Algebra.adjoin k₀ (Set.range w)) f := by
  classical
  let K := algebraicClosure k₀ κ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k₀
  let ι := algebraMap (MvPolynomial (Fin m) κ) (FractionRing (MvPolynomial (Fin m) κ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let w' : Fin m → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (w i)
  obtain ⟨n, a, ha, heq⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_monic_eq_zero_of_isIntegral _ f hint
  have hc : ∀ i, ∃ c : MvPolynomial (Fin m) κ, MvPolynomial.aeval w c = a i := by
    intro i
    have := ha i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose c hc using hc
  let L0 : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    IntermediateField.adjoin K (Set.range w')
  let A : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    (algebraicClosure L0 (FractionRing (MvPolynomial (Fin m) κ))).restrictScalars K
  let B : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    (IsScalarTower.toAlgHom K κ (FractionRing (MvPolynomial (Fin m) κ))).fieldRange
  have hmemA : ∀ z, IsAlgebraic L0 z → z ∈ A := fun z hz =>
    (IntermediateField.mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 hz)
  have hwA : ∀ i, w' i ∈ A := fun i => hmemA _ (by
    have : w' i = algebraMap L0 _ ⟨w' i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ := rfl
    rw [this]; exact isAlgebraic_algebraMap _)
  have hT0L0 : ∀ r ∈ Algebra.adjoin k₀ (Set.range w), ι r ∈ L0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap x =>
      rw [show ι (algebraMap k₀ _ x) = algebraMap K _ (algebraMap k₀ K x) from
        (IsScalarTower.algebraMap_apply k₀ _ _ x).symm.trans
          (IsScalarTower.algebraMap_apply k₀ K _ x)]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hfA : ι f ∈ A := by
    apply hmemA
    let φ : Algebra.adjoin k₀ (Set.range w) →+* L0 :=
      { toFun := fun r => ⟨ι r, hT0L0 r r.2⟩, map_one' := by ext; simp,
        map_mul' := fun x y => by ext; simp, map_zero' := by ext; simp,
        map_add' := fun x y => by ext; simp }
    exact Desingularization.FiniteGeneration.NoetherNormalization.isAlgebraic_map_of_injective φ (fun x y h => Subtype.ext (hι (congrArg Subtype.val h))) ι
      (fun _ => rfl) halg
  have hB : AlgebraicIndependent B w' := by
    have hw' : AlgebraicIndependent κ w' :=
      hw.map' (f := IsScalarTower.toAlgHom κ _ (FractionRing (MvPolynomial (Fin m) κ))) hι
    let e := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K κ (FractionRing (MvPolynomial (Fin m) κ)))
    exact (algebraicIndependent_ringHom_iff_of_comp_eq e (RingHom.id _) Function.injective_id
      (RingHom.ext fun _ => rfl)).2 hw'
  have hLD : A.LinearDisjoint B := hF K _ A B m w' hwA hB (fun z hz =>
    mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hz))
  obtain ⟨π, hπ⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_linearMap_apply_eq_one (K := K) (1 : B) one_ne_zero
  let mon : (Fin m →₀ ℕ) → FractionRing (MvPolynomial (Fin m) κ) := fun d => d.prod (fun j e => w' j ^ e)
  have hmon : ∀ d, mon d ∈ A := fun d => by
    unfold mon Finsupp.prod; exact prod_mem fun j _ => pow_mem (hwA j) _
  let bb : Fin n → (Fin m →₀ ℕ) → B := fun i d =>
    ⟨algebraMap κ _ ((c i).coeff d), ⟨(c i).coeff d, rfl⟩⟩
  let aa : Fin n → (Fin m →₀ ℕ) → A := fun i d =>
    ⟨mon d * ι f ^ (i : ℕ), mul_mem (hmon d) (pow_mem hfA _)⟩
  have hexp : ∀ p : MvPolynomial (Fin m) κ,
      ι (MvPolynomial.aeval w p) = ∑ d ∈ p.support, algebraMap κ _ (p.coeff d) * mon d := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    simp [MvPolynomial.aeval_monomial, mon, w', ι]
  have h0 : ((⟨ι f ^ n, pow_mem hfA n⟩ : A) : FractionRing (MvPolynomial (Fin m) κ)) *
      ((1 : B) : FractionRing (MvPolynomial (Fin m) κ)) + ∑ i ∈ Finset.univ, ∑ d ∈ (c i).support,
      (aa i d : FractionRing (MvPolynomial (Fin m) κ)) * (bb i d : FractionRing (MvPolynomial (Fin m) κ)) = 0 := by
    have := congrArg ι heq
    rw [map_add, map_sum, map_zero, map_pow] at this
    rw [← this]
    simp only [map_mul, ← hc, hexp, Finset.sum_mul, aa, bb, mul_one, map_pow, IntermediateField.coe_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring
  have h1 := Desingularization.FiniteGeneration.NoetherNormalization.sum_smul_eq_zero_of_linearDisjoint A B hLD π _ 1 Finset.univ (fun i => (c i).support) aa bb h0
  let c' : Fin n → MvPolynomial (Fin m) K := fun i =>
    ∑ d ∈ (c i).support, MvPolynomial.monomial d (π (bb i d))
  have heq' : f ^ n + ∑ i, MvPolynomial.aeval w (c' i) * f ^ (i : ℕ) = 0 := by
    apply hι
    rw [map_zero, ← h1]
    simp only [map_add, map_sum, map_mul, map_pow, c', hπ, Algebra.smul_def,
      MvPolynomial.aeval_monomial, Finset.sum_mul, aa]
    simp only [map_one, one_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_)
    have e1 : ι (algebraMap K (MvPolynomial (Fin m) κ) (π (bb i d))) =
        algebraMap K (FractionRing (MvPolynomial (Fin m) κ)) (π (bb i d)) :=
      (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) κ) _ _).symm
    have e2 : ι (d.prod fun j e => w j ^ e) = mon d := by
      simp only [mon, Finsupp.prod, map_prod, map_pow, w']
    rw [e1, e2, mul_assoc]
  exact isIntegral_adjoin_of_relation_algebraicClosure w f n c' heq'

end Desingularization.LogResolution.DeckTransformations.IntegralAdjoin
