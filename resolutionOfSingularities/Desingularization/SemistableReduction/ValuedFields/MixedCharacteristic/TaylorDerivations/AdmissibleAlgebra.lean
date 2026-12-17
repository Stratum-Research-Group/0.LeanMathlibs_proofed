import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.DerivationsOfAlgebraicExtensions
open scoped NNReal
open KaehlerDifferential

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

structure AdmissibleAlgebraData {C L : Type*} [Field C] [Field L] [Algebra C L] (v : Valuation L ℝ≥0) {n : ℕ}
    (t : Fin n → L) (E : ℝ≥0) (d : Fin n → Derivation C L L) : Prop where
  one_le : 1 ≤ E
  indep : AlgebraicIndependent C t
  alg : ∀ h : L, IsAlgebraic (Algebra.adjoin C (Set.range t)) h
  le_one : ∀ i, v (t i) ≤ 1
  ge : ∀ i, 1 ≤ E * v (t i)
  dual : ∀ i j, d i (t j) = if i = j then t j else 0
  bound : ∀ i h, v (d i h) ≤ E * v h

theorem derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
    [Algebra R A] [Module A M] [Module R M] (s : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

variable {C L O V : Type*} [Field C] [Field L] [Algebra C L] [CommRing O] [CommRing V]
  [Algebra O C] [Algebra V L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem isFractionRing_of_integers (hV : v.Integers V) : IsFractionRing V L := by
  have : FaithfulSMul V L := (faithfulSMul_iff_algebraMap_injective V L).2 hV.hom_inj
  refine IsFractionRing.of_field V L (fun z => ?_)
  rcases le_total (v z) 1 with hz | hz
  · obtain ⟨y, hy⟩ := hV.exists_of_le_one hz
    exact ⟨y, 1, by rw [hy, map_one, div_one]⟩
  · have hz' : v z⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hz
    obtain ⟨y, hy⟩ := hV.exists_of_le_one hz'
    exact ⟨1, y, by rw [hy, map_one, one_div, inv_inv]⟩

theorem exists_eq_div_of_integers (hO : vC.Integers O) (c : C) :
    ∃ a b : O, algebraMap O C b ≠ 0 ∧ algebraMap O C b * c = algebraMap O C a := by
  rcases le_total (vC c) 1 with hz | hz
  · obtain ⟨y, hy⟩ := hO.exists_of_le_one hz
    exact ⟨y, 1, by simp, by rw [hy, map_one, one_mul]⟩
  · have hc : c ≠ 0 := fun h => by simp [h] at hz
    have hz' : vC c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hz
    obtain ⟨y, hy⟩ := hO.exists_of_le_one hz'
    exact ⟨1, y, by rw [hy]; exact inv_ne_zero hc, by rw [hy, map_one, inv_mul_cancel₀ hc]⟩

variable {n : ℕ} {t : Fin n → L} {E : ℝ≥0} {d : Fin n → Derivation C L L}

theorem AdmissibleAlgebraData.ne_zero (G : AdmissibleAlgebraData v t E d) (i : Fin n) : t i ≠ 0 := fun h => by
  have := G.ge i
  simp [h] at this

variable [CharZero L] [Algebra O L] [IsScalarTower O C L]

theorem AdmissibleAlgebraData.derivation_eq (G : AdmissibleAlgebraData v t E d) (hO : vC.Integers O) (h : L) :
    D O L h = ∑ i, (d i h / t i) • D O L (t i) := by
  let δ₀ : Derivation O L Ω[L⁄O] := D O L - ∑ i,
    (LinearMap.toSpanSingleton L Ω[L⁄O] ((t i)⁻¹ • D O L (t i))).compDer ((d i).restrictScalars O)
  have hδ : ∀ x, δ₀ x = D O L x - ∑ i, (d i x / t i) • D O L (t i) := fun x => by
    simp only [δ₀, Derivation.sub_apply, derivation_sum_apply]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (d i x) • ((t i)⁻¹ • D O L (t i)) = _
    rw [smul_smul, div_eq_mul_inv]
  have h0 := derivation_eq_zero t G.alg (derivationToField (exists_eq_div_of_integers hO) δ₀) (fun j => by
    change δ₀ (t j) = 0
    rw [hδ, Finset.sum_eq_single j (fun i _ hij => by rw [G.dual i j, if_neg hij, zero_div, zero_smul])
      (fun hj => absurd (Finset.mem_univ j) hj), G.dual j j, if_pos rfl, div_self (G.ne_zero j),
      one_smul, sub_self]) h
  change δ₀ h = 0 at h0
  rw [hδ] at h0
  exact sub_eq_zero.1 h0

variable [Algebra O V] [IsScalarTower O V L]

theorem AdmissibleAlgebraData.derivation_apply_eq_zero (G : AdmissibleAlgebraData v t E d) (hO : vC.Integers O) (hV : v.Integers V)
    (hext : ∀ a : C, v (algebraMap C L a) = vC a) (τ : Fin n → V)
    (hτ : ∀ i, algebraMap V L (τ i) = t i) (hTf : Submodule.torsion V Ω[V⁄O] = ⊥) (ϖ : O)
    (hϖ : E ^ 2 * vC (algebraMap O C ϖ) ≤ 1) (x : Ω[V⁄Algebra.adjoin O (Set.range τ)]) :
    algebraMap O V ϖ • x = 0 := by
  have hfr : IsFractionRing V L := isFractionRing_of_integers hV
  have hvϖ : v (algebraMap O L ϖ) = vC (algebraMap O C ϖ) := by
    rw [IsScalarTower.algebraMap_apply O C L, hext]
  have key : ∀ h : V, algebraMap O V ϖ • D (Algebra.adjoin O (Set.range τ)) V h = 0 := fun h => by
    have ha : ∀ i, ∃ a : V, algebraMap V L a =
        algebraMap O L ϖ * (d i (algebraMap V L h) / t i) := fun i => by
      refine hV.exists_of_le_one ?_
      have h1 : v (d i (algebraMap V L h)) ≤ E :=
        (G.bound i _).trans (mul_le_of_le_one_right' (hV.map_le_one h))
      have h2 : 0 < v (t i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 (G.ne_zero i))
      rw [map_mul, map_div₀, hvϖ, mul_div_assoc', div_le_one h2]
      calc vC (algebraMap O C ϖ) * v (d i (algebraMap V L h))
          ≤ vC (algebraMap O C ϖ) * E := by gcongr
        _ ≤ vC (algebraMap O C ϖ) * E * (E * v (t i)) := le_mul_of_one_le_right' (G.ge i)
        _ = (E ^ 2 * vC (algebraMap O C ϖ)) * v (t i) := by ring
        _ ≤ v (t i) := mul_le_of_le_one_left' hϖ
    choose a ha using ha
    have hω : algebraMap O V ϖ • D O V h - ∑ i, a i • D O V (τ i) = 0 := by
      have hmap : KaehlerDifferential.map O O V L
          (algebraMap O V ϖ • D O V h - ∑ i, a i • D O V (τ i)) = 0 := by
        rw [map_sub, map_smul, map_sum, KaehlerDifferential.map_D, G.derivation_eq hO, Finset.smul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [map_smul, KaehlerDifferential.map_D, hτ, ← algebraMap_smul L (a i), ha,
          ← algebraMap_smul L (algebraMap O V ϖ), ← IsScalarTower.algebraMap_apply, smul_smul,
          sub_self]
      obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V)
        (KaehlerDifferential.map O O V L)).1 hmap
      have : algebraMap O V ϖ • D O V h - ∑ i, a i • D O V (τ i) ∈ Submodule.torsion V Ω[V⁄O] :=
        (Submodule.mem_torsion_iff _).2 ⟨c, hc⟩
      rwa [hTf, Submodule.mem_bot] at this
    have h3 := congrArg (KaehlerDifferential.map O (Algebra.adjoin O (Set.range τ)) V V) hω
    rw [map_sub, map_smul, map_sum, KaehlerDifferential.map_D, map_zero, Algebra.algebraMap_self,
      RingHom.id_apply, Finset.sum_eq_zero, sub_zero] at h3
    · exact h3
    · intro i _
      have h4 : D (Algebra.adjoin O (Set.range τ)) V (τ i) = 0 :=
        (D (Algebra.adjoin O (Set.range τ)) V).map_algebraMap
          ⟨τ i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
      rw [map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply, h4,
        smul_zero]
  have hx : x ∈ Submodule.span V (Set.range (D (Algebra.adjoin O (Set.range τ)) V)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨h, rfl⟩ := hy; exact key h
  | zero => exact smul_zero _
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_comm, hy, smul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
