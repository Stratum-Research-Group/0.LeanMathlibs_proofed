import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproximatingSubalgebra
import Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem sum_mul_pow_eq_of_eq_sum_mul_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] (u : ι → Ω) (v : ι' → Ω) (E : Matrix ι' ι Ω)
    (hv : ∀ I, v I = ∑ J, u J * E I J ^ p) (c : ι' → Ω) :
    ∑ I, v I * c I ^ p = ∑ J, u J * (∑ I, E I J * c I) ^ p := by
  simp_rw [hv, Finset.sum_mul, sum_pow_char, mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring

theorem mul_eq_smul_one_of_sum_mul_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] (F : Subring Ω) (u : ι → Ω)
    (v : ι' → Ω) (huniq : ∀ a : ι → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0)
    (C : Matrix ι ι' Ω) (E : Matrix ι' ι Ω) (hC : ∀ J I, C J I ∈ F) (hE : ∀ I J, E I J ∈ F) (β : Ω) (hβ : β ∈ F)
    (h1 : ∀ J, β ^ p * u J = ∑ I, v I * C J I ^ p) (h2 : ∀ I, v I = ∑ J, u J * E I J ^ p) :
    C * E = β • (1 : Matrix ι ι Ω) := by
  ext J J'
  have hmem : ∀ J', (C * E) J J' - (if J = J' then β else 0) ∈ F := by
    intro J'
    refine F.sub_mem ?_ ?_
    · rw [Matrix.mul_apply]; exact F.sum_mem fun I _ => F.mul_mem (hC _ _) (hE _ _)
    · split_ifs; exacts [hβ, F.zero_mem]
  have hsum : ∑ J', u J' * ((C * E) J J' - (if J = J' then β else 0)) ^ p = 0 := by
    have e1 := sum_mul_pow_eq_of_eq_sum_mul_pow u v E h2 (fun I => C J I)
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    have e2 : ∑ J', u J' * (if J = J' then β else 0) ^ p = β ^ p * u J := by
      rw [Finset.sum_eq_single J]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb, zero_pow (Fact.out : p.Prime).ne_zero]
      · simp
    rw [e2, h1 J, e1]
    simp_rw [Matrix.mul_apply, mul_comm (C J _)]
    ring
  have := huniq _ hmem hsum J'
  rw [sub_eq_zero] at this
  rw [this, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem card_le_card_of_mul_eq_smul_one {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] (C : Matrix ι ι' Ω)
    (E : Matrix ι' ι Ω) (β : Ω) (hβ : β ≠ 0) (h : C * E = β • (1 : Matrix ι ι Ω)) :
    Fintype.card ι ≤ Fintype.card ι' := by
  have h1 : C * (β⁻¹ • E) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have := Matrix.rank_mul_le_left C (β⁻¹ • E)
  rw [h1, Matrix.rank_one] at this
  exact this.trans (Matrix.rank_le_card_width C)

theorem det_mem_and_adjugate_mem {R : Type*} [CommRing R] (F : Subring R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (h : ∀ i j, M i j ∈ F) : M.det ∈ F ∧ ∀ i j, M.adjugate i j ∈ F := by
  let M' : Matrix ι ι F := Matrix.of fun i j => ⟨M i j, h i j⟩
  have e : M = F.subtype.mapMatrix M' := by ext; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [e, ← RingHom.map_det]; exact SetLike.coe_mem _
  · rw [e, ← RingHom.map_adjugate]; exact SetLike.coe_mem _

theorem det_pow_mul_eq_sum_adjugate_pow {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (u : ι → Ω)
    (v : ι' → Ω) (C : Matrix ι ι' Ω) (e : ι' ≃ ι) (β : Ω) (h1 : ∀ J, β ^ p * u J = ∑ I, v I * C J I ^ p)
    (I' : ι') : (C.submatrix id e.symm).det ^ p * v I' =
      ∑ J, u J * ((C.submatrix id e.symm).adjugate (e I') J * β) ^ p := by
  set C' := C.submatrix id e.symm
  have h2 : ∀ J, u J * (C'.adjugate (e I') J * β) ^ p = ∑ I, v I * (C'.adjugate (e I') J * C J I) ^ p := by
    intro J
    rw [mul_pow, mul_comm, mul_assoc, h1 J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_pow]; ring
  rw [Finset.sum_congr rfl fun J _ => h2 J, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← sum_pow_char]
  have h3 : ∀ I, ∑ J, C'.adjugate (e I') J * C J I = if I' = I then C'.det else 0 := by
    intro I
    have := congrFun (congrFun (Matrix.adjugate_mul C') (e I')) (e I)
    rw [Matrix.mul_apply] at this
    simp only [C', Matrix.submatrix_apply, id, Equiv.symm_apply_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply]
    simp [e.injective.eq_iff, C']
  simp_rw [h3]
  rw [Finset.sum_eq_single I']
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField κ Ω}

def IsPBasisCombination (A : Subalgebra κ K) {n : ℕ} (t0 : Fin n → K) (f : Ω) : Prop :=
  ∃ b : (Fin n → Fin p) → K, (∀ I, b I ∈ A) ∧ f = ∑ I, (∏ i, (t0 i : Ω) ^ (I i : ℕ)) * (b I : Ω) ^ p

variable (A : Subalgebra κ K) {n : ℕ} (t0 : Fin n → K)

theorem isPBasisCombination_zero : IsPBasisCombination (p := p) A t0 0 :=
  ⟨0, fun _ => A.zero_mem, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem isPBasisCombination_add {f g : Ω} (hf : IsPBasisCombination (p := p) A t0 f) (hg : IsPBasisCombination (p := p) A t0 g) : IsPBasisCombination (p := p) A t0 (f + g) := by
  obtain ⟨b, hb, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := hg
  refine ⟨b + c, fun I => A.add_mem (hb I) (hc I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.add_apply, IntermediateField.coe_add, add_pow_char]; ring

theorem isPBasisCombination_pow_mul {f : Ω} (hf : IsPBasisCombination (p := p) A t0 f) {α : K} (hα : α ∈ A) : IsPBasisCombination (p := p) A t0 ((α : Ω) ^ p * f) := by
  obtain ⟨b, hb, rfl⟩ := hf
  refine ⟨fun I => α * b I, fun I => A.mul_mem hα (hb I), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [IntermediateField.coe_mul, mul_pow]; ring

theorem isPBasisCombination_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsPBasisCombination (p := p) A t0 (f i)) :
    IsPBasisCombination (p := p) A t0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPBasisCombination_zero A t0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPBasisCombination_add A t0 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField κ Ω}

theorem exists_pow_mul_mem_of_forall_eq_div_pow {A₀ A : Subalgebra κ K} {m : K} (hm0 : m ≠ 0) (hmA : m ∈ A₀)
    (hden : ∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k) {f : K} (hf : f ∈ A) :
    ∃ k : ℕ, ∀ k', k ≤ k' → m ^ k' * f ∈ A₀ := by
  obtain ⟨k, a, ha, rfl⟩ := hden f hf
  refine ⟨k, fun k' hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : m ^ (k + j) * (a / m ^ k) = m ^ j * a := by
    rw [pow_add]; field_simp
  rw [this]; exact A₀.mul_mem (A₀.pow_mem hmA _) ha

theorem exists_pPowerExpansion_of_pow_mul_mem {A₀ : Subalgebra κ K} {N : ℕ} {τ : Fin N → K} {b₀ m f : K}
    (hB1 : ∀ a ∈ A₀, ∃ c : (Fin N → Fin p) → K, (∀ I, c I ∈ A₀) ∧
      b₀ ^ p * a = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p) {k : ℕ} (hk : m ^ k * f ∈ A₀) (hmA : m ∈ A₀) :
    ∃ c : (Fin N → Fin p) → K, (∀ I, c I ∈ A₀) ∧
      ((b₀ * m ^ k : K) : Ω) ^ p * (f : Ω) = ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * (c I : Ω) ^ p := by
  obtain ⟨c, hc, e⟩ := hB1 _ (A₀.mul_mem (A₀.pow_mem hmA ((p - 1) * k)) hk)
  refine ⟨c, hc, ?_⟩
  have e2 : (b₀ * m ^ k) ^ p * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p := by
    rw [← e]
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hexp : k * p = (p - 1) * k + k := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    have : (m ^ k) ^ p = m ^ ((p - 1) * k) * m ^ k := by
      rw [← pow_mul, ← pow_add, hexp]
    rw [mul_pow, this]; ring
  have := congrArg (fun z : K => (z : Ω)) e2
  push_cast at this
  exact this

theorem mem_closureSubfield_of_mem (w : Valuation Ω ℝ≥0) {y : Ω} (hy : y ∈ (K : Set Ω)) : y ∈ closureSubfield w (K : Set Ω) :=
  Subfield.subset_closure fun ε hε => ⟨y, hy, by simpa using hε⟩

theorem eq_of_sum_mul_pow_eq (F : Subring Ω) {ι : Type*} [Fintype ι] (u : ι → Ω)
    (huniq : ∀ a : ι → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0) (a b : ι → Ω)
    (ha : ∀ J, a J ∈ F) (hb : ∀ J, b J ∈ F) (h : ∑ J, u J * a J ^ p = ∑ J, u J * b J ^ p) : ∀ J, a J = b J := by
  intro J
  have := huniq (fun J => a J - b J) (fun J => F.sub_mem (ha J) (hb J)) (by
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib, h, sub_self]) J
  exact sub_eq_zero.1 this

theorem eq_zero_of_sum_monomial_mul_pow_eq_zero {N : ℕ} {τ : Fin N → K} (hpb : ThickLocalUniformization.IsPBasis p τ) (a : (Fin N → Fin p) → Ω)
    (ha : ∀ I, a I ∈ K.toSubfield.toSubring) (h0 : ∑ I, (∏ i, (τ i : Ω) ^ (I i : ℕ)) * a I ^ p = 0) :
    ∀ I, a I = 0 := by
  let a' : (Fin N → Fin p) → K := fun I => ⟨a I, ha I⟩
  have e : (0 : K) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a' I ^ p := by
    apply Subtype.ext
    push_cast
    exact h0.symm
  have e0 : (0 : K) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * (0 : (Fin N → Fin p) → K) I ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨z, -, hz⟩ := hpb 0
  have h1 := hz a' e
  have h2 := hz 0 e0
  intro I
  have := congrFun (h1.trans h2.symm) I
  exact congrArg (fun z : K => (z : Ω)) this

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem exists_denominator_dvd_pow_card {ι0 ιτ : Type} [Fintype ι0] [Fintype ιτ] [DecidableEq ι0] [DecidableEq ιτ]
    (u : ι0 → Ω) (v : ιτ → Ω) (F : Subring Ω) (Kr : Subfield Ω) (Sr Ar : Subring Ω)
    (hKF : ∀ x ∈ Kr, x ∈ F) (hAK : ∀ x ∈ Ar, x ∈ Kr)
    (huF : ∀ a : ι0 → Ω, (∀ J, a J ∈ F) → ∑ J, u J * a J ^ p = 0 → ∀ J, a J = 0)
    (hvK : ∀ a : ιτ → Ω, (∀ I, a I ∈ Kr.toSubring) → ∑ I, v I * a I ^ p = 0 → ∀ I, a I = 0)
    (β : Ω) (hβ0 : β ≠ 0) (hβA : β ∈ Ar)
    (Em : Matrix ι0 ιτ Ω) (hEA : ∀ J I, Em J I ∈ Ar) (hE : ∀ J, β ^ p * u J = ∑ I, v I * Em J I ^ p)
    (Cm : Matrix ιτ ι0 Ω) (hCK : ∀ I J, Cm I J ∈ Kr) (hCS : ∀ I J, Cm I J ∈ Sr)
    (hC : ∀ I, v I = ∑ J, u J * Cm I J ^ p) :
    ∃ ε ∈ Ar, ε ≠ 0 ∧ (∃ δ ∈ Sr, ε * δ = β ^ Fintype.card ι0) ∧
      ∀ I, ∃ a : ι0 → Ω, (∀ J, a J ∈ Ar) ∧ ε ^ p * v I = ∑ J, u J * a J ^ p := by
  have hEC := mul_eq_smul_one_of_sum_mul_pow F u v huF Em Cm (fun J I => hKF _ (hAK _ (hEA J I))) (fun I J => hKF _ (hCK I J))
    β (hKF _ (hAK _ hβA)) hE hC
  have hβK : β⁻¹ ∈ Kr := Kr.inv_mem (hAK _ hβA)
  have hCE := mul_eq_smul_one_of_sum_mul_pow Kr.toSubring v u hvK Cm (β⁻¹ • Em) (fun I J => hCK I J)
    (fun J I => by rw [Matrix.smul_apply, smul_eq_mul]; exact Kr.mul_mem hβK (hAK _ (hEA J I))) 1 Kr.one_mem
    (fun I => by rw [one_pow, one_mul]; exact hC I)
    (fun J => by
      simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_assoc, mul_comm _ (β⁻¹ ^ p), mul_assoc,
        ← Finset.mul_sum, ← hE J, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hβ0), one_mul])
  have c1 := card_le_card_of_mul_eq_smul_one Em Cm β hβ0 hEC
  have c2 := card_le_card_of_mul_eq_smul_one Cm (β⁻¹ • Em) 1 one_ne_zero hCE
  let e : ιτ ≃ ι0 := Fintype.equivOfCardEq (le_antisymm c2 c1)
  let Em' := Em.submatrix id e.symm
  let Cm' := Cm.submatrix e.symm id
  have key : ∀ J J', (Em' * Cm') J J' = (Em * Cm) J J' := fun J J' => by
    simp only [Matrix.mul_apply, Em', Cm', Matrix.submatrix_apply, id]
    exact Equiv.sum_comp e.symm (fun I => Em J I * Cm I J')
  have hEC' : Em' * Cm' = β • (1 : Matrix ι0 ι0 Ω) := by
    ext J J'; rw [key, hEC]
  have hdet : Em'.det * Cm'.det = β ^ Fintype.card ι0 := by
    rw [← Matrix.det_mul, hEC', Matrix.det_smul, Matrix.det_one, mul_one]
  have hEm'A : ∀ J L, Em' J L ∈ Ar := fun J L => hEA J (e.symm L)
  obtain ⟨hdA, hadjA⟩ := det_mem_and_adjugate_mem Ar Em' hEm'A
  refine ⟨Em'.det, hdA, ?_, ⟨Cm'.det, (det_mem_and_adjugate_mem Sr Cm' (fun L J => hCS _ _)).1, hdet⟩, fun I => ?_⟩
  · intro h0
    rw [h0, zero_mul] at hdet
    exact pow_ne_zero _ hβ0 hdet.symm
  · refine ⟨fun J => Em'.adjugate (e I) J * β, fun J => Ar.mul_mem (hadjA _ _) hβA, ?_⟩
    exact det_pow_mul_eq_sum_adjugate_pow u v Em e β hE I

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem isMonomialInCompletion_pow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    {m : Ω} (hm : IsMonomialInCompletion w R x m) (n : ℕ) : IsMonomialInCompletion w R x (m ^ n) := by
  induction n with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ n ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

theorem isMonomialInCompletion_of_mul_eq_pow {κ : Subfield Ω} (K : IntermediateField κ Ω) {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) {β ε δ : Ω}
    (hβ : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β) (hβ0 : β ≠ 0)
    (hε : ε ∈ adicCompletion w d.R.toSubring) (hδ : δ ∈ adicCompletion w d.R.toSubring) (c : ℕ) (h : ε * δ = β ^ c) :
    IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ε := by
  obtain ⟨kβ, hq⟩ := exists_pow_prod_div_mem_adicCompletion w d.R.toSubring (regularLocalChartData_valuation_le_one d) (fun i => ((d.x i : d.R) : Ω)) (regularLocalChartData_boundaryCoord_ne_zero d)
    (fun i => (d.x i).2) hβ
  have hdvd : (⟨ε, hε⟩ : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∣ (∏ i, boundaryCoordInCompletion p w d i) ^ (kβ * c) := by
    refine ⟨⟨δ, hδ⟩ * ⟨_, hq⟩ ^ c, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, SubmonoidClass.coe_finsetProd, boundaryCoordInCompletion]
    rw [← mul_assoc, h, ← mul_pow, mul_div_cancel₀ _ hβ0, pow_mul]
  exact isMonomialInCompletion_of_dvd_prod_boundaryCoord_pow p w K d hF ⟨ε, hε⟩ _ hdvd

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PBasisCombination

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem existsMonomialPPowerDenominator : ExistsMonomialPPowerDenominator p Ω w := by
  classical
  intro κ K hFFin _ _ A₀ _ _ _ N τ d hτA hpb hA₀S _ _ _ hHF hb A m t0 hAfg hA₀A hmA₀ hmm hden hAS ht0A _ hSpS hPIndep hSpK
  obtain ⟨b₀, ⟨hb₀A, _, hB1⟩, hb₀m⟩ := hb
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hm0Ω : (m : Ω) ≠ 0 := ne_zero_of_isMonomialInCompletion w d.R.toSubring _ hx0 hmm
  have hm0 : m ≠ 0 := fun h => hm0Ω (by rw [h]; rfl)
  have hPA : ∀ J : Fin (d.r + d.c + d.s) → Fin p, (∏ i, t0 i ^ (J i : ℕ)) ∈ A :=
    fun J => A.prod_mem fun i _ => A.pow_mem (ht0A i) _
  choose kJ hkJ using fun J => exists_pow_mul_mem_of_forall_eq_div_pow hm0 hmA₀ hden (hPA J)
  have hk : ∀ J : Fin (d.r + d.c + d.s) → Fin p, m ^ (∑ J', kJ J') * (∏ i, t0 i ^ (J i : ℕ)) ∈ A₀ := fun J =>
    hkJ J _ (Finset.single_le_sum (f := kJ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J))
  set k := ∑ J', kJ J'
  choose Ê hÊA hÊ using fun J => exists_pPowerExpansion_of_pow_mul_mem hB1 (hk J) hmA₀
  have hvK : ∀ I : Fin N → Fin p, (∏ i, (τ i : Ω) ^ (I i : ℕ)) ∈ (K : Set Ω) := fun I => by
    have := (∏ i, τ i ^ (I i : ℕ) : K).2
    push_cast at this; exact this
  have hvS : ∀ I : Fin N → Fin p, (∏ i, (τ i : Ω) ^ (I i : ℕ)) ∈ adicCompletion w d.R.toSubring := fun I => by
    have := hA₀S (∏ i, τ i ^ (I i : ℕ)) (A₀.prod_mem fun i _ => A₀.pow_mem (hτA i) _)
    push_cast at this; exact this
  choose CK hCK hCKe using fun I => hSpK _ (hvK I)
  choose CS hCS hCSe using fun I => hSpS _ (hvS I)
  have hHF' := hHF
  obtain ⟨_, -, -, -, -, -, -, hSF⟩ := hHF'
  let F := (closureSubfield w (K : Set Ω)).toSubring
  have huF : ∀ a : (Fin (d.r + d.c + d.s) → Fin p) → Ω, (∀ J, a J ∈ F) →
      ∑ J, (∏ i, (t0 i : Ω) ^ (J i : ℕ)) * a J ^ p = 0 → ∀ J, a J = 0 := fun a ha => hPIndep a ha
  have hCeq : ∀ I J, CK I J = CS I J := fun I => eq_of_sum_mul_pow_eq F _ huF (CK I) (CS I)
    (fun J => mem_closureSubfield_of_mem w (hCK I J)) (fun J => hSF (hCS I J)) (by
      have e1 := hCKe I; have e2 := hCSe I
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at e1 e2
      rw [← e1, ← e2])
  let Ar : Subring Ω := (A₀.map K.val).toSubring
  have hAr : ∀ a : K, a ∈ A₀ → (a : Ω) ∈ Ar := fun a ha => Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
  have hArK : ∀ x ∈ Ar, x ∈ K.toSubfield := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx; exact y.2
  have hβA : (((b₀ * m ^ k : K)) : Ω) ∈ Ar := hAr _ (A₀.mul_mem hb₀A (A₀.pow_mem hmA₀ _))
  have hβm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (((b₀ * m ^ k : K)) : Ω) := by
    push_cast
    exact isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hb₀m (isMonomialInCompletion_pow w _ (regularLocalChartData_valuation_le_one d) _ hx0 hmm k)
  have hβ0 : (((b₀ * m ^ k : K)) : Ω) ≠ 0 := ne_zero_of_isMonomialInCompletion w d.R.toSubring _ hx0 hβm
  obtain ⟨ε, hεA, hε0, ⟨δ, hδS, hεδ⟩, hadj⟩ := exists_denominator_dvd_pow_card (p := p)
    (fun J : Fin (d.r + d.c + d.s) → Fin p => ∏ i, (t0 i : Ω) ^ (J i : ℕ))
    (fun I : Fin N → Fin p => ∏ i, (τ i : Ω) ^ (I i : ℕ)) F K.toSubfield (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) Ar
    (fun x hx => mem_closureSubfield_of_mem w hx) hArK huF (fun a ha h0 => eq_zero_of_sum_monomial_mul_pow_eq_zero hpb a ha h0) _ hβ0 hβA
    (Matrix.of fun J I => (Ê J I : Ω)) (fun J I => hAr _ (hÊA J I))
    (fun J => by
      have := hÊ J; push_cast at this; simp only [Matrix.of_apply]; exact this)
    (Matrix.of fun I J => CK I J) (fun I J => hCK I J) (fun I J => by
      simp only [Matrix.of_apply]; rw [hCeq]; exact hCS I J)
    (fun I => by
      have e1 := hCKe I; simp only [PBasisAndFrobeniusFiniteness.pMonomial] at e1; simp only [Matrix.of_apply]; exact e1)
  have hεS : ε ∈ adicCompletion w d.R.toSubring := by
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hεA; exact hA₀S y hy
  have hεm := isMonomialInCompletion_of_mul_eq_pow w K d hHF hβm hβ0 hεS hδS _ hεδ
  obtain ⟨εK, hεK, hεKe⟩ := Subalgebra.mem_map.1 hεA
  change (εK : Ω) = ε at hεKe
  have hadjMS : ∀ I : Fin N → Fin p, IsPBasisCombination (p := p) A t0 ((εK : Ω) ^ p * ∏ i, (τ i : Ω) ^ (I i : ℕ)) := fun I => by
    obtain ⟨a, ha, he⟩ := hadj I
    choose aK haK haKe using fun J => Subalgebra.mem_map.1 (ha J)
    refine ⟨aK, fun J => hA₀A (haK J), ?_⟩
    rw [hεKe, he]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← haKe J]; rfl
  have hPBasisCombinationOfLargePow : ∀ f ∈ A, ∃ kf : ℕ, ∀ k', kf ≤ k' →
      IsPBasisCombination (p := p) A t0 ((((εK * (b₀ * m ^ k')) : K) : Ω) ^ p * (f : Ω)) := by
    intro f hf
    obtain ⟨kf, hkf⟩ := exists_pow_mul_mem_of_forall_eq_div_pow hm0 hmA₀ hden hf
    refine ⟨kf, fun k' hk' => ?_⟩
    obtain ⟨γ, hγ, hγe⟩ := exists_pPowerExpansion_of_pow_mul_mem hB1 (hkf k' hk') hmA₀
    have e : (((εK * (b₀ * m ^ k')) : K) : Ω) ^ p * (f : Ω) =
        ∑ I, (γ I : Ω) ^ p * ((εK : Ω) ^ p * ∏ i, (τ i : Ω) ^ (I i : ℕ)) := by
      rw [IntermediateField.coe_mul, mul_pow, mul_assoc, hγe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [e]
    exact isPBasisCombination_sum A t0 _ _ fun I _ => isPBasisCombination_pow_mul A t0 (hadjMS I) (hA₀A (hγ I))
  have hκ' : PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p κ := hFFin
  obtain ⟨n', g, hgA, hall⟩ := Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators.exists_fin_hasPBasisComponentsIn_of_fg (p := p) hκ' A hAfg
  have hQA : ∀ J : Fin n' → Fin p, PBasisAndFrobeniusFiniteness.pMonomial p g J ∈ A :=
    fun J => A.prod_mem fun i _ => A.pow_mem (hgA i) _
  choose kQ hkQ using fun J => hPBasisCombinationOfLargePow _ (hQA J)
  set kk := ∑ J, kQ J
  have hkk : ∀ J, kQ J ≤ kk := fun J =>
    Finset.single_le_sum (f := kQ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)
  refine ⟨εK * (b₀ * m ^ kk), A.mul_mem (hA₀A hεK) (A.mul_mem (hA₀A hb₀A) (A.pow_mem (hA₀A hmA₀) _)), ?_, ?_,
    fun a ha => ?_⟩
  · refine mul_ne_zero (fun h => hε0 ?_) (mul_ne_zero ‹b₀ ≠ 0› (pow_ne_zero _ hm0))
    rw [← hεKe, h]; rfl
  · push_cast
    rw [hεKe]
    exact isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hεm (isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ hx0 hb₀m (isMonomialInCompletion_pow w _ (regularLocalChartData_valuation_le_one d) _ hx0 hmm kk))
  · obtain ⟨y, hy, rfl⟩ := hall a ha
    have e : (((εK * (b₀ * m ^ kk)) : K) : Ω) ^ p * ((∑ J, (PBasisAndFrobeniusFiniteness.pMonomial p g J : K) * y J ^ p : K) : Ω) =
        ∑ J, (y J : Ω) ^ p * ((((εK * (b₀ * m ^ kk)) : K) : Ω) ^ p * ((PBasisAndFrobeniusFiniteness.pMonomial p g J : K) : Ω)) := by
      rw [IntermediateField.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      push_cast; ring
    rw [e]
    exact isPBasisCombination_sum A t0 _ _ fun J _ => isPBasisCombination_pow_mul A t0 (hkQ J kk (hkk J)) (hy J)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
