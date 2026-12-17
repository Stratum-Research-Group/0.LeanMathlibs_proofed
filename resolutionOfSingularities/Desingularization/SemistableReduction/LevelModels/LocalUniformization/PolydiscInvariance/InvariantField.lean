import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExpansionsOfLists
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def invariantField (P : List (LocalPresentation vk K)) : IntermediateField k K where
  carrier := invariantSet P
  mul_mem' := by intro a b ha hb p hp; simp [map_mul, ha p hp, hb p hp]
  one_mem' := by intro p hp; simp
  add_mem' := by intro a b ha hb p hp; simp [map_add, ha p hp, hb p hp]
  zero_mem' := by intro p hp; simp
  algebraMap_mem' := by intro c p hp; rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  inv_mem' := by
    intro a ha p hp
    by_cases h0 : a = 0
    · simp [h0]
    · have h1 : p.τ a⁻¹ * p.τ a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      rw [ha p hp] at h1
      calc p.τ a⁻¹ = p.τ a⁻¹ * (C a * C a⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ h0, map_one, mul_one]
        _ = C a⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem coeff_smul_pow_expChar {σ : Type} (p : ℕ) [ExpChar K p] (hp : p ≠ 0) (F : MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff (p • d) (F ^ p) = (coeff d F) ^ p := by
  rw [← MvPowerSeries.map_frobenius_expand p hp (f := F), coeff_map, coeff_expand_smul,
    frobenius_def]

def wordsIn (P : List (LocalPresentation vk K)) : Set (List (LocalPresentation vk K)) := {l | ∀ q ∈ l, q ∈ P}

theorem cons_mem_wordsIn (P : List (LocalPresentation vk K)) : ∀ p ∈ P, ∀ l ∈ wordsIn P, p :: l ∈ wordsIn P := by
  intro q hq l hl r hr
  rcases List.mem_cons.1 hr with rfl | h
  · exact hq
  · exact hl r h

theorem nil_mem_wordsIn (P : List (LocalPresentation vk K)) : ([] : List (LocalPresentation vk K)) ∈ wordsIn P := by
  intro q hq
  simp at hq

theorem linearIndepOn_pow_of_linearIndepOn (hA : CoeffSpanProperties vk) (P : List (LocalPresentation vk K)) (p : ℕ) [CharP K p] (hp : p.Prime)
    (s : Finset K) (hs : LinearIndepOn (invariantField P) id (s : Set K)) :
    LinearIndepOn (invariantField P) (· ^ p) (s : Set K) := by
  classical
  have : ExpChar K p := ExpChar.prime hp
  have : Fact p.Prime := ⟨hp⟩
  rw [LinearIndepOn, Fintype.linearIndependent_iff] at hs ⊢
  intro g hg
  let x : ↥(s : Set K) → K := fun i => i
  have hV := eq_zero_of_sum_mul_coeffVectors_eq_zero (ι := ↥(s : Set K)) P (wordsIn P) (cons_mem_wordsIn P) (nil_mem_wordsIn P) x (by
    intro c hc h0
    funext i
    have := hs (fun i => ⟨c i, hc i⟩) (by
      simpa [Algebra.smul_def, x] using h0) i
    exact congrArg Subtype.val this)
  let c : ↥(s : Set K) → K := fun i => (g i : K)
  have hrel : ∑ i, c i * x i ^ p = 0 := by simpa [Algebra.smul_def, x, c] using hg
  let Tp : Submodule K (↥(s : Set K) → K) :=
    { carrier := {u | ∑ i, c i * u i ^ p = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
        simp only [add_pow_char, mul_add, Finset.sum_add_distrib]
        rw [ha, hb, add_zero]
      zero_mem' := by simp [hp.ne_zero]
      smul_mem' := by
        intro a b hb
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow] at *
        simp only [mul_left_comm _ (a ^ p), ← Finset.mul_sum, hb, mul_zero] }
  have hle : Submodule.span K (coeffVectors (wordsIn P) x ∪ {u | ∃ i, ¬ True ∧ u = Pi.single i 1}) ≤ Tp := by
    rw [Submodule.span_le]
    rintro u (hu | ⟨i, hi, rfl⟩)
    · obtain ⟨l, hl, d, rfl⟩ := hu
      obtain ⟨τ', hτ', -⟩ := hA.word_hom l
      have e : ∀ i, C (c i) * ((expansionOfList l).τ (x i)) ^ p = τ' (c i * x i ^ p) := by
        intro i
        rw [map_mul, map_pow, hτ', hτ', expansionOfList_apply_of_mem_invariantSet P l hl _ (g i).2]
      have h0 : ∑ i, C (c i) * ((expansionOfList l).τ (x i)) ^ p = 0 := by
        simp_rw [e]
        rw [← map_sum, hrel, map_zero]
      have := congrArg (coeff (p • d)) h0
      simp only [map_sum, coeff_C_mul, coeff_smul_pow_expChar p hp.ne_zero, map_zero] at this
      exact this
    · exact absurd trivial hi
  intro j
  have hj := hle (single_one_mem_span_union (coeffVectors (wordsIn P) x) (fun _ => True) (fun c _ hc => hV c hc) j)
  have hj' : ∑ i, c i * (Pi.single j 1 : ↥(s : Set K) → K) i ^ p = 0 := hj
  rw [Finset.sum_eq_single j] at hj'
  · apply Subtype.ext
    simpa [c] using hj'
  · intro b _ hb
    simp [hb, hp.ne_zero]
  · simp

theorem exists_separating_transcendenceBasis_invariantField (hA : CoeffSpanProperties vk) (P : List (LocalPresentation vk K)) (p : ℕ) [CharP k p] (hp : p.Prime)
    [Algebra.EssFiniteType k K] :
    ∃ s : Finset K, IsTranscendenceBasis (invariantField P) ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (invariantField P) (s : Set K)) K := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (invariantField P) p :=
    charP_of_injective_algebraMap (algebraMap k (invariantField P)).injective p
  have : ExpChar (invariantField P) p := ExpChar.prime hp
  have : Algebra.EssFiniteType (invariantField P) K := Algebra.EssFiniteType.of_comp (R := k) _ _
  exact exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp
    (fun s hs => linearIndepOn_pow_of_linearIndepOn hA P p hp s hs)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
