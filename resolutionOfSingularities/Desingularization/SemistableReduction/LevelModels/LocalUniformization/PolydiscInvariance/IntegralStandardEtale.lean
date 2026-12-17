import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TranslationBallExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
noncomputable section
open scoped BigOperators
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eval_mem_subalgebra_of_coeff_mem (B : Subalgebra vk.integer K) (p : K[X]) (hp : ∀ i, p.coeff i ∈ B) {r : K} (hr : r ∈ B) :
    p.eval r ∈ B := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hp i) (Subalgebra.pow_mem _ hr _)

theorem eval_derivative_scaleRoots (p : K[X]) (s r : K) :
    (derivative (scaleRoots p s)).eval (s * r) = s ^ (p.natDegree - 1) * (derivative p).eval r := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [natDegree_eq_zero] at h0
    obtain ⟨a, rfl⟩ := h0
    simp [scaleRoots_C]
  have h1 : (derivative (scaleRoots p s)).natDegree < p.natDegree := by
    have := natDegree_derivative_lt (p := scaleRoots p s) (by rw [natDegree_scaleRoots]; omega)
    rwa [natDegree_scaleRoots] at this
  have h2 : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt (by omega)
  rw [eval_eq_sum_range' h1, eval_eq_sum_range' h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeff_derivative, coeff_derivative, coeff_scaleRoots, mul_pow]
  have : s ^ (p.natDegree - 1) = s ^ (p.natDegree - (i + 1)) * s ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

theorem exists_mul_eq_of_mem_adjoin {σ : Type} (x : σ → K) (_hx : AlgebraicIndependent k x)
    (y : IntermediateField.adjoin k (Set.range x)) :
    ∃ a ∈ Algebra.adjoin vk.integer (Set.range x), ∃ b ∈ Algebra.adjoin vk.integer (Set.range x), b ≠ 0 ∧ (y : K) * b = a := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ fractionIntermediateField (Algebra.adjoin vk.integer (Set.range x)) :=
    IntermediateField.adjoin_le_iff.2 (fun z hz =>
      ⟨z, Algebra.subset_adjoin hz, 1, Subalgebra.one_mem _, one_ne_zero, by simp⟩)
  obtain ⟨a, ha, b, hb, hb0, e⟩ := hle y.2
  exact ⟨a, ha, b, hb, hb0, by rw [e, div_mul_cancel₀ _ hb0]⟩

theorem exists_common_denominator {ι : Type*} (P B : Subalgebra vk.integer K) (hPB : P ≤ B) (t : Finset ι) (y : ι → K)
    (hy : ∀ i ∈ t, ∃ b ∈ P, b ≠ 0 ∧ b * y i ∈ B) : ∃ c ∈ P, c ≠ 0 ∧ ∀ i ∈ t, c * y i ∈ B := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert j t hj ih =>
    obtain ⟨c, hc, hc0, hct⟩ := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
    obtain ⟨b, hb, hb0, hbj⟩ := hy j (Finset.mem_insert_self _ _)
    refine ⟨c * b, Subalgebra.mul_mem _ hc hb, mul_ne_zero hc0 hb0, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_assoc]; exact Subalgebra.mul_mem _ (hPB hc) hbj
    · rw [mul_comm c b, mul_assoc]; exact Subalgebra.mul_mem _ (hPB hb) (hct i hi)

def awaySubalgebra (B : Subalgebra vk.integer K) (h : K) (hh : h ∈ B) : Subalgebra vk.integer K where
  carrier := {f | ∃ n : ℕ, h ^ n * f ∈ B}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : h ^ (m + n) * (a * b) = (h ^ m * a) * (h ^ n * b) := by ring
    rw [this]; exact Subalgebra.mul_mem _ hm hn
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : h ^ (m + n) * (a + b) = h ^ n * (h ^ m * a) + h ^ m * (h ^ n * b) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _) hm)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _) hn)
  algebraMap_mem' := fun r => ⟨0, by simpa using Subalgebra.algebraMap_mem B r⟩

theorem exists_integral_isStandardEtale_of_isSeparablyGenerated {σ : Type} [Fintype σ] (x : σ → K) (hs : IsSeparablyGenerated vk x)
    (ht : Algebra.trdeg k K = (Fintype.card σ : ℕ)) (A : Subalgebra vk.integer K) (hA : A.FG) (hAF : IsFractionSubalgebra A)
    (hxA : ∀ i, x i ∈ A) : ∃ (A' : Subalgebra vk.integer K) (h : K), A ≤ A' ∧ A'.FG ∧
      (∀ f ∈ A', IsIntegral A f) ∧ IsStandardEtale (Set.range x) x A' h := by
  classical
  have hx := algebraicIndependent_of_isSeparablyGenerated x hs ht
  set F := IntermediateField.adjoin k (Set.range x) with hFdef
  set P := Algebra.adjoin vk.integer (Set.range x) with hPdef
  have : Algebra.IsSeparable F K := ⟨hs⟩
  have hPA : P ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 hxA)
  obtain ⟨s, hsA⟩ := hA
  have htop : IntermediateField.adjoin F (s : Set K) = ⊤ := by
    rw [eq_top_iff]; intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAF f
    have hsub : A ≤ ((IntermediateField.adjoin F (s : Set K)).restrictScalars k).toSubalgebra.restrictScalars vk.integer := by
      rw [← hsA]
      exact Algebra.adjoin_le (fun z hz => IntermediateField.subset_adjoin F _ hz)
    exact div_mem (hsub ha) (hsub hb)
  have : FiniteDimensional F K := by
    have := IntermediateField.finiteDimensional_adjoin (K := F) (S := (s : Set K))
      (fun z _ => (Algebra.IsSeparable.isSeparable F z).isIntegral)
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hαi : IsIntegral F α := (Algebra.IsSeparable.isSeparable F α).isIntegral
  set μ := minpoly F α with hμ
  obtain ⟨c, hcP, hc0, hcμ⟩ := exists_common_denominator P P le_rfl (Finset.range (μ.natDegree + 1))
    (fun i => ((μ.coeff i : F) : K)) (by
      intro i _
      obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_mul_eq_of_mem_adjoin (vk := vk) x hx (μ.coeff i)
      exact ⟨b, hb, hb0, by rw [mul_comm, hab]; exact ha⟩)
  have hcμ' : ∀ i, c * ((μ.coeff i : F) : K) ∈ P := by
    intro i
    by_cases hi : i < μ.natDegree + 1
    · exact hcμ i (Finset.mem_range.2 hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  set μK := μ.map (algebraMap F K) with hμK
  have hμKdeg : μK.natDegree = μ.natDegree := natDegree_map _
  have hμKc : ∀ i, μK.coeff i = ((μ.coeff i : F) : K) := fun i => by rw [hμK, coeff_map]; rfl
  set θ := c * α with hθ
  set g := scaleRoots μK c with hg
  have hgm : g.Monic := (monic_scaleRoots_iff c).2 ((minpoly.monic hαi).map _)
  have hgc : ∀ i, g.coeff i ∈ P := by
    intro i
    rw [hg, coeff_scaleRoots, hμKdeg, hμKc]
    rcases lt_trichotomy i μ.natDegree with hi | rfl | hi
    · have : c ^ (μ.natDegree - i) = c * c ^ (μ.natDegree - i - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this, ← mul_assoc, mul_comm _ c]
      exact Subalgebra.mul_mem _ (hcμ' i) (Subalgebra.pow_mem _ hcP _)
    · have : μ.coeff μ.natDegree = 1 := minpoly.monic hαi
      simp [this]
    · rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  have hμα : μK.eval α = 0 := by rw [hμK, eval_map_algebraMap]; exact minpoly.aeval F α
  have hgθ : g.eval θ = 0 := by
    rw [hg, hθ, scaleRoots_eval_mul, hμα, mul_zero]
  have hg' : (derivative g).eval θ ≠ 0 := by
    rw [hg, hθ, eval_derivative_scaleRoots]
    refine mul_ne_zero (pow_ne_zero _ hc0) ?_
    rw [hμK, derivative_map, eval_map_algebraMap]
    exact (Algebra.IsSeparable.isSeparable F α).aeval_derivative_ne_zero (minpoly.aeval F α)
  set Bθ := Algebra.adjoin vk.integer (insert θ (Set.range x)) with hBθ
  have hPB : P ≤ Bθ := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hθB : θ ∈ Bθ := Algebra.subset_adjoin (Set.mem_insert _ _)
  let Dn : Subalgebra F K :=
    { carrier := {y | ∃ d ∈ P, d ≠ 0 ∧ d * y ∈ Bθ}
      mul_mem' := by
        rintro a b ⟨d, hd, hd0, ha⟩ ⟨e, he, he0, hb⟩
        refine ⟨d * e, Subalgebra.mul_mem _ hd he, mul_ne_zero hd0 he0, ?_⟩
        have : d * e * (a * b) = (d * a) * (e * b) := by ring
        rw [this]; exact Subalgebra.mul_mem _ ha hb
      add_mem' := by
        rintro a b ⟨d, hd, hd0, ha⟩ ⟨e, he, he0, hb⟩
        refine ⟨d * e, Subalgebra.mul_mem _ hd he, mul_ne_zero hd0 he0, ?_⟩
        have : d * e * (a + b) = e * (d * a) + d * (e * b) := by ring
        rw [this]
        exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hPB he) ha) (Subalgebra.mul_mem _ (hPB hd) hb)
      algebraMap_mem' := by
        intro a
        obtain ⟨a', ha', b, hb, hb0, hab⟩ := exists_mul_eq_of_mem_adjoin (vk := vk) x hx a
        exact ⟨b, hb, hb0, by rw [mul_comm]; exact hPB (hab ▸ ha')⟩ }
  have hαD : α ∈ Dn := ⟨c, hcP, hc0, hθB⟩
  have hDn : ∀ y : K, ∃ d ∈ P, d ≠ 0 ∧ d * y ∈ Bθ := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin F {α}).toSubalgebra := by rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic] at hy
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hαD) : Algebra.adjoin F {α} ≤ Dn) hy
  obtain ⟨D, hDP, hD0, hDs⟩ := exists_common_denominator P Bθ hPB s id (fun i _ => hDn i)
  have hg'B : (derivative g).eval θ ∈ Bθ := by
    apply eval_mem_subalgebra_of_coeff_mem Bθ _ _ hθB
    intro i
    rw [coeff_derivative]
    exact Subalgebra.mul_mem _ (hPB (hgc _)) (by exact_mod_cast Subalgebra.natCast_mem Bθ (i + 1))
  set h := D * (derivative g).eval θ with hhdef
  have hhB : h ∈ Bθ := Subalgebra.mul_mem _ (hPB hDP) hg'B
  set A' := Algebra.adjoin vk.integer (insert θ (s : Set K)) with hA'
  have hAA' : A ≤ A' := by rw [← hsA]; exact Algebra.adjoin_mono (Set.subset_insert _ _)
  have hθint : IsIntegral A θ := by
    have hl : g ∈ lifts (algebraMap A K) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨g.coeff n, hPA (hgc n)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hgm
    exact ⟨q, hqm, by rw [eval₂_eq_eval_map, hq]; exact hgθ⟩
  refine ⟨A', h, hAA', ⟨insert θ s, by rw [hA', Finset.coe_insert]⟩, ?_, ?_⟩
  · intro f hf
    have : A' ≤ (integralClosure A K).restrictScalars vk.integer := by
      apply Algebra.adjoin_le
      intro z hz
      rcases hz with rfl | hz
      · exact hθint
      · have : z ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hz
        exact isIntegral_algebraMap (x := (⟨z, this⟩ : A))
    exact this hf
  · refine ⟨θ, g, hgm, hgc, hgθ, Algebra.subset_adjoin (Set.mem_insert _ _), fun i => hAA' (hxA i),
      mul_ne_zero hD0 hg', ⟨D, hPB hDP, rfl⟩, ?_⟩
    intro f hf
    have : A' ≤ awaySubalgebra Bθ h hhB := by
      apply Algebra.adjoin_le
      intro z hz
      rcases hz with rfl | hz
      · exact ⟨0, by simpa using hθB⟩
      · refine ⟨1, ?_⟩
        have : h ^ 1 * z = (derivative g).eval θ * (D * z) := by rw [hhdef]; ring
        rw [this]; exact Subalgebra.mul_mem _ hg'B (hDs z hz)
    exact this hf

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
