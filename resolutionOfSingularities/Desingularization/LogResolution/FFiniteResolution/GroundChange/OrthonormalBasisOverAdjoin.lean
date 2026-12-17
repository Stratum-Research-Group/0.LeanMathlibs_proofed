import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.OrthonormalFrames.PBasisMonomialIndependence
import Desingularization.LogResolution.PurelyInseparableApproximation.CoefficientAutomorphism
import Desingularization.LogResolution.PurelyInseparableApproximation.LinearCombinationNorm
import Desingularization.LogResolution.OrthonormalFrames.AlgebraicAdjoinIndependence
import Desingularization.LogResolution.PurelyInseparableApproximation.MaximalFieldStability
import Desingularization.LogResolution.UniformizationStates.DenseOrthonormalFamily
import Desingularization.LogResolution.UniformizationStates.CoordinateDegreeBound
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
open Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

private lemma isClosed_span_singleton_sup (T : Subfield E) (hT : IsClosed (T : Set E)) (W : Submodule T E)
    (hW : IsClosed (W : Set E)) (v : E) :
    IsClosed ((Submodule.span T {v} ⊔ W : Submodule T E) : Set E) := by
  by_cases hv : v ∈ W
  · have : Submodule.span T {v} ⊔ W = W :=
      sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    rw [this]; exact hW
  · set d := Metric.infDist v (W : Set E)
    have hd : 0 < d := (hW.notMem_iff_infDist_pos ⟨0, W.zero_mem⟩).1 hv
    have key : ∀ (c : E), c ∈ T → ∀ x : E, x ∈ W → ‖c‖ * d ≤ ‖c * v + x‖ := by
      intro c hc x hx
      by_cases hc0 : c = 0
      · simp [hc0]
      · have h1 : c * v + x = c * (v - (-(c⁻¹ * x))) := by field_simp; ring
        have hm : -(c⁻¹ * x) ∈ W := by
          have := W.smul_mem (⟨-c⁻¹, T.neg_mem (T.inv_mem hc)⟩ : T) hx
          simpa [Subfield.smul_def, neg_mul] using this
        rw [h1, norm_mul]
        gcongr
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hm
    rw [← isSeqClosed_iff_isClosed]
    intro z y hz hlim
    have hdec : ∀ n, ∃ c : E, c ∈ T ∧ ∃ x : E, x ∈ W ∧ z n = c * v + x := by
      intro n
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hz n)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨c, c.2, b, hb, by rw [← hab, Subfield.smul_def]; rfl⟩
    choose c hcT x hxW hzx using hdec
    have hcau : CauchySeq c := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε * d) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := key (c m - c n) (T.sub_mem (hcT m) (hcT n)) (x m - x n) (W.sub_mem (hxW m) (hxW n))
      have h2 : (c m - c n) * v + (x m - x n) = z m - z n := by rw [hzx m, hzx n]; ring
      rw [h2, ← dist_eq_norm] at h1
      have h3 := hN m hm n hn
      rw [dist_eq_norm] at h3 ⊢
      rw [dist_eq_norm] at h1
      exact lt_of_mul_lt_mul_right (h1.trans_lt h3) hd.le
    obtain ⟨c0, hc0⟩ := cauchySeq_tendsto_of_complete hcau
    have hc0T : c0 ∈ T := hT.mem_of_tendsto hc0 (Eventually.of_forall hcT)
    have hxlim : Tendsto x atTop (𝓝 (y - c0 * v)) := by
      have : x = fun n => z n - c n * v := funext fun n => by rw [hzx n]; ring
      rw [this]; exact hlim.sub (hc0.mul_const v)
    have hyW : y - c0 * v ∈ W := hW.mem_of_tendsto hxlim (Eventually.of_forall hxW)
    refine Submodule.mem_sup.2 ⟨(⟨c0, hc0T⟩ : T) • v,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), _, hyW, ?_⟩
    rw [Subfield.smul_def]; simp

lemma isClosed_span_finset (T : Subfield E) (hT : IsClosed (T : Set E)) (s : Finset E) :
    IsClosed (Submodule.span T (s : Set E) : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    exact isClosed_span_singleton_sup T hT _ ih a

lemma isClosed_span_range (T : Subfield E) (hT : IsClosed (T : Set E)) {ι : Type*} [Fintype ι]
    (v : ι → E) : IsClosed (Submodule.span T (Set.range v) : Set E) := by
  classical
  have : Set.range v = ((Finset.univ.image v : Finset E) : Set E) := by simp
  rw [this]; exact isClosed_span_finset T hT _

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]
open Desingularization.LogResolution.DeckTransformations.PthPowers

lemma isClosed_pthPowers (L : Subfield E) (hL : IsClosed (L : Set E)) : IsClosed (pthPowers p L : Set E) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z y hz hlim
  choose a haL hae using fun n => (mem_pthPowers (p := p)).1 (hz n)
  have hnorm : ∀ m n, ‖a m - a n‖ ^ p = ‖z m - z n‖ := by
    intro m n; rw [← hae m, ← hae n, ← sub_pow_char, norm_pow]
  have hcau : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε ^ p) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h3 := hN m hm n hn
    rw [dist_eq_norm] at h3 ⊢
    rw [← hnorm] at h3
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hp.out.ne_zero).1 h3
  obtain ⟨a0, ha0⟩ := cauchySeq_tendsto_of_complete hcau
  have ha0L : a0 ∈ L := hL.mem_of_tendsto ha0 (Eventually.of_forall haL)
  have : Tendsto z atTop (𝓝 (a0 ^ p)) := by
    have : z = fun n => a n ^ p := funext fun n => (hae n).symm
    rw [this]; exact ha0.pow p
  rw [tendsto_nhds_unique hlim this]
  exact pow_mem_pthPowers ha0L

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_pow_sub_pow_le {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hab : ‖a - b‖ ≤ θ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ θ := by
  induction n with
  | zero => simpa using hθ
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans hab
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ih

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → E) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (hab : ∀ i, ‖a i - b i‖ ≤ θ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hθ
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have h : a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i =
        a k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a k - b k) * ∏ i ∈ s, b i := by ring
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans ih
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hab k)
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hb i

lemma isGaussVariables_of_norm_sub_le (K' : Subfield E) {m : ℕ} (w w' : Fin m → E) (hG : IsGaussVariables K' w)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hd : ∀ i, ‖w i - w' i‖ ≤ θ) :
    IsGaussVariables K' w' := by
  refine ⟨hw', fun G hGK I => ?_⟩
  have hcw := hG.2 G hGK
  have hmono : ∀ (d : Fin m →₀ ℕ) (s : Finset (Fin m)),
      ‖∏ i ∈ s, w i ^ d i - ∏ i ∈ s, w' i ^ d i‖ ≤ θ := fun d s =>
    norm_prod_sub_prod_le s _ _ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hG.1 i))
      (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw' i)) hθ0
      (fun i => norm_pow_sub_pow_le (hG.1 i) (hw' i) hθ0 (hd i) _)
  have hdiff : ‖MvPolynomial.eval w G - MvPolynomial.eval w' G‖ ≤ θ * ‖MvPolynomial.eval w G‖ := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_
    rw [← mul_sub, norm_mul, mul_comm θ]
    exact mul_le_mul (hcw d) (hmono d _) (norm_nonneg _) (norm_nonneg _)
  by_cases h0 : MvPolynomial.eval w G = 0
  · have := hcw I; rw [h0, norm_zero] at this
    exact this.trans (norm_nonneg _)
  · have hpos : 0 < ‖MvPolynomial.eval w G‖ := norm_pos_iff.2 h0
    have hlt : ‖MvPolynomial.eval w G - MvPolynomial.eval w' G‖ < ‖MvPolynomial.eval w G‖ :=
      hdiff.trans_lt (by nlinarith)
    have hge : ‖MvPolynomial.eval w G‖ ≤ ‖MvPolynomial.eval w' G‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max (MvPolynomial.eval w G - MvPolynomial.eval w' G)
        (MvPolynomial.eval w' G)
      rw [sub_add_cancel] at h1
      rcases le_max_iff.1 h1 with h2 | h2
      · exact absurd h2 (not_le.2 hlt)
      · exact h2
    exact (hcw I).trans hge

end

section
variable {E : Type u} [Field E]

lemma isIntegral_of_ringHom_algebraMap_comm {S T : Type*} [Field S] [Field T] [Algebra S E] [Algebra T E] (φ : S →+* T)
    (hφ : ∀ s, algebraMap T E (φ s) = algebraMap S E s) {a : E} (ha : IsIntegral S a) :
    IsIntegral T a :=
  IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun s => by simp [hφ]) ha

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [Field E] (K' : Subfield E) {m M e : ℕ} (y : Fin m → E) (h' : Fin M → E)
  (z' : Fin e → E)

abbrev adjoinSubfield : Subfield E := Subfield.closure ((K' : Set E) ∪ Set.range y)

abbrev adjoinHZSubfield : Subfield E := Subfield.closure ((adjoinSubfield K' y : Set E) ∪ Set.range h' ∪ Set.range z')

lemma mem_adjoin_of_mem_adjoinSubfield : ∀ x ∈ adjoinSubfield K' y, x ∈ IntermediateField.adjoin K' (Set.range y) := by
  intro x hx
  have : adjoinSubfield K' y ≤ (IntermediateField.adjoin K' (Set.range y)).toSubfield := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · intro c hc
      exact (IntermediateField.adjoin K' (Set.range y)).algebraMap_mem ⟨c, hc⟩
    · rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  exact this hx

lemma isAlgebraic_adjoin_of_mem_adjoinHZSubfield (hh : ∀ i, IsSeparable (adjoinSubfield K' y) (h' i)) (hz : ∀ i, IsSeparable (adjoinSubfield K' y) (z' i)) :
    ∀ t ∈ adjoinHZSubfield K' y h' z', IsAlgebraic (IntermediateField.adjoin K' (Set.range y)) t := by
  set Ty := IntermediateField.adjoin K' (Set.range y)
  have hint : ∀ g, IsSeparable (adjoinSubfield K' y) g → IsAlgebraic Ty g := fun g hg => by
    have := isIntegral_of_ringHom_algebraMap_comm (E := E) (S := adjoinSubfield K' y) (T := Ty)
      ((adjoinSubfield K' y).subtype.codRestrict Ty (fun s => mem_adjoin_of_mem_adjoinSubfield K' y s s.2)) (fun s => rfl) hg.isIntegral
    exact this.isAlgebraic
  have hle : adjoinHZSubfield K' y h' z' ≤ (algebraicClosure Ty E).toSubfield := by
    refine Subfield.closure_le.2 (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · intro x hx
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, mem_adjoin_of_mem_adjoinSubfield K' y x hx⟩ : Ty))
    · rintro _ ⟨i, rfl⟩; exact mem_algebraicClosure_iff.2 (hint _ (hh i))
    · rintro _ ⟨i, rfl⟩; exact mem_algebraicClosure_iff.2 (hint _ (hz i))
  exact fun t ht => mem_algebraicClosure_iff.1 (hle ht)

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma isAlgebraic_adjoin_of_algebraicIndependent (S : Set E) (hS : ∀ t ∈ S, IsAlgebraic (IntermediateField.adjoin K' (Set.range y)) t)
    (w' : Fin m → E) (hw'ind : AlgebraicIndependent K' w') (hw'S : ∀ i, w' i ∈ S) {t : E} (ht : t ∈ S) :
    IsAlgebraic (IntermediateField.adjoin K' (Set.range w')) t := by
  by_contra hna
  have htr : Transcendental (Algebra.adjoin K' (Set.range w')) t := fun h =>
    hna (IntermediateField.isAlgebraic_adjoin_iff.2 h)
  have hind : AlgebraicIndependent K' (fun o : Option (Fin m) => o.elim t w') :=
    AlgebraicIndependent.option_iff.2 ⟨hw'ind, htr⟩
  refine Desingularization.LogResolution.DeckTransformations.BallResidues.not_algebraicIndependent_of_isAlgebraic_adjoin K' y _ (fun o => ?_) hind
  cases o with
  | none => exact hS t ht
  | some i => exact hS _ (hw'S i)

lemma isIntegral_adjoinVariables_of_isAlgebraic (w' : Fin m → E) {t : E}
    (ht : IsAlgebraic (IntermediateField.adjoin K' (Set.range w')) t) : IsIntegral (adjoinVariables K' w') t := by
  set Tw := IntermediateField.adjoin K' (Set.range w')
  have hle : Tw.toSubfield ≤ adjoinVariables K' w' := IntermediateField.adjoin_le_subfield K' (Set.range w')
    (by rintro _ ⟨c, rfl⟩; exact (le_sup_left : K' ≤ adjoinVariables K' w') c.2)
    (by rintro _ ⟨i, rfl⟩; exact (le_sup_right : _ ≤ adjoinVariables K' w') (Subfield.subset_closure ⟨i, rfl⟩))
  exact isIntegral_of_ringHom_algebraMap_comm ((algebraMap Tw E).codRestrict (adjoinVariables K' w') (fun s => hle s.2))
    (fun s => rfl) ht.isIntegral

lemma exists_finite_span_adjoin_of_isIntegral (R : Subfield E) (S : Finset E) (hS : ∀ x ∈ S, IsIntegral R x) :
    ∃ (d : ℕ) (b : Fin d → E), (∀ i, b i ∈ IntermediateField.adjoin R (S : Set E)) ∧
      ∀ x ∈ IntermediateField.adjoin R (S : Set E), x ∈ Submodule.span R (Set.range b) := by
  set M := IntermediateField.adjoin R (S : Set E)
  have : FiniteDimensional R M := IntermediateField.finiteDimensional_adjoin (fun x hx => hS x hx)
  let B := Module.finBasis R M
  refine ⟨Module.finrank R M, fun i => (B i : E), fun i => (B i).2, fun x hx => ?_⟩
  have h1 := B.sum_repr ⟨x, hx⟩
  have h2 : x = ∑ i, (B.repr ⟨x, hx⟩ i) • (B i : E) := by
    have := congrArg (fun z : M => (z : E)) h1.symm
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
  rw [h2]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}
open Desingularization.LogResolution.DeckTransformations.TateSubring

lemma norm_basisVarMonomial_le_one (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ k, ‖w k‖ ≤ 1) (α : (Fin j → Fin p) × (Fin m → Fin p)) :
    ‖basisVarMonomial u w α‖ ≤ 1 := by
  unfold basisVarMonomial; rw [norm_mul]
  refine mul_le_one₀ (norm_basisMonomial_le_one u hO α.1) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw k)

lemma eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w)
    (ρ : (Fin j → Fin p) × (Fin m → Fin p) → E) (hρ : ∀ α, ρ α ∈ closure (adjoinVariables K' w : Set E))
    (h0 : ∑ α, basisVarMonomial u w α * ρ α ^ p = 0) (α : (Fin j → Fin p) × (Fin m → Fin p)) : ρ α = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have happ : ∀ β, ∃ r ∈ adjoinVariables K' w, ‖ρ β - r‖ < ε := fun β => by
    obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 (hρ β) ε hε
    exact ⟨r, hr, by rwa [dist_eq_norm] at hd⟩
  choose r hrR hrd using happ
  have hS : ‖∑ β, basisVarMonomial u w β * r β ^ p‖ ≤ ε ^ p := by
    have : ∑ β, basisVarMonomial u w β * r β ^ p = -∑ β, basisVarMonomial u w β * (ρ β - r β) ^ p := by
      have h1 : ∑ β, basisVarMonomial u w β * r β ^ p = ∑ β, basisVarMonomial u w β * r β ^ p - ∑ β, basisVarMonomial u w β * ρ β ^ p := by
        rw [h0, sub_zero]
      rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [sub_pow_char]; ring
    rw [this, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun β _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_basisVarMonomial_le_one hO hG.1 β)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hrd β).le p)
  have hr := norm_le_of_mem_closure_tateSubring_of_norm_sum_le hO hG (ρ := r) (fun β => adjoinVariables_le_closure_tateSubring hG.1 (hrR β)) hε.le hS α
  have := IsUltrametricDist.norm_add_le_max (ρ α - r α) (r α)
  rw [sub_add_cancel] at this
  exact this.trans (max_le (hrd α).le hr)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]
open Desingularization.LogResolution.DeckTransformations.PthPowers

variable (Fs : Subfield E) {j m : ℕ} (u : Fin j → E) (y : Fin m → E)

noncomputable def pBasisMonomial (γ : (Fin j → Fin p) × (Fin m → Fin p)) : E := evalMonomial u γ.1 * evalMonomial y γ.2

noncomputable abbrev monomialSpan : Submodule (pthPowers p Fs) E := Submodule.span (pthPowers p Fs) (Set.range (pBasisMonomial (p := p) u y))

variable {Fs u y}

lemma pthPowers_le : pthPowers p Fs ≤ Fs := fun x hx => by
  obtain ⟨l, hl, rfl⟩ := (mem_pthPowers (p := p)).1 hx; exact Fs.pow_mem hl p

lemma mem_of_mem_monomialSpan (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) : ∀ a ∈ monomialSpan (p := p) Fs u y, a ∈ Fs := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    exact Fs.mul_mem (Fs.prod_mem fun i _ => Fs.pow_mem (hu i) _)
      (Fs.prod_mem fun k _ => Fs.pow_mem (hy k) _)
  | zero => exact Fs.zero_mem
  | add x y' _ _ hx hy' => exact Fs.add_mem hx hy'
  | smul c x _ hx => rw [Subfield.smul_def]; exact Fs.mul_mem (pthPowers_le c.2) hx

lemma pow_eq_pow_mod_mul_pow_div_pow (a : E) (n : ℕ) : a ^ n = a ^ (n % p) * (a ^ (n / p)) ^ p := by
  rw [← pow_mul, ← pow_add, mul_comm (n / p) p, Nat.mod_add_div]

lemma prod_pow_mul_prod_pow_mem_monomialSpan (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) (n : Fin j → ℕ) (n' : Fin m → ℕ) :
    (∏ i, u i ^ n i) * (∏ k, y k ^ n' k) ∈ monomialSpan (p := p) Fs u y := by
  have hp0 : 0 < p := hp.out.pos
  set γ : (Fin j → Fin p) × (Fin m → Fin p) :=
    (fun i => ⟨n i % p, Nat.mod_lt _ hp0⟩, fun k => ⟨n' k % p, Nat.mod_lt _ hp0⟩)
  set c : E := (∏ i, u i ^ (n i / p)) * (∏ k, y k ^ (n' k / p))
  have hc : c ∈ Fs := Fs.mul_mem (Fs.prod_mem fun i _ => Fs.pow_mem (hu i) _)
      (Fs.prod_mem fun k _ => Fs.pow_mem (hy k) _)
  have heq : (∏ i, u i ^ n i) * (∏ k, y k ^ n' k) = (⟨c ^ p, pow_mem_pthPowers hc⟩ : pthPowers p Fs) • pBasisMonomial u y γ := by
    rw [Subfield.smul_def]
    simp only [pBasisMonomial, evalMonomial, γ, c]
    conv_lhs => rw [Finset.prod_congr rfl fun i _ => pow_eq_pow_mod_mul_pow_div_pow (p := p) (u i) (n i),
      Finset.prod_congr rfl fun k _ => pow_eq_pow_mod_mul_pow_div_pow (p := p) (y k) (n' k)]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_pow, Finset.prod_pow, Finset.prod_pow]
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)

lemma mul_mem_monomialSpan (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) {a b : E} (ha : a ∈ monomialSpan (p := p) Fs u y)
    (hb : b ∈ monomialSpan (p := p) Fs u y) : a * b ∈ monomialSpan (p := p) Fs u y := by
  have h1 := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h1
  refine (Submodule.span_le.2 ?_) h1
  intro x hx
  obtain ⟨_, ⟨γ, rfl⟩, _, ⟨γ', rfl⟩, rfl⟩ := Set.mem_mul.1 hx
  have := prod_pow_mul_prod_pow_mem_monomialSpan (p := p) hu hy (fun i => (γ.1 i : ℕ) + γ'.1 i) (fun k => (γ.2 k : ℕ) + γ'.2 k)
  have heq : pBasisMonomial u y γ * pBasisMonomial u y γ' =
      (∏ i, u i ^ ((γ.1 i : ℕ) + γ'.1 i)) * (∏ k, y k ^ ((γ.2 k : ℕ) + γ'.2 k)) := by
    simp only [pBasisMonomial, evalMonomial, pow_add, Finset.prod_mul_distrib]
    ring
  rw [SetLike.mem_coe, heq]; exact this

lemma one_mem_monomialSpan (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) : (1 : E) ∈ monomialSpan (p := p) Fs u y := by
  have := prod_pow_mul_prod_pow_mem_monomialSpan (p := p) hu hy (fun _ => 0) (fun _ => 0)
  simpa using this

lemma mem_monomialSpan_of_mem_pthPowers (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) {c : E} (hc : c ∈ pthPowers p Fs) :
    c ∈ monomialSpan (p := p) Fs u y := by
  have := Submodule.smul_mem (monomialSpan (p := p) Fs u y) (⟨c, hc⟩ : pthPowers p Fs) (one_mem_monomialSpan (p := p) hu hy)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

lemma pow_mem_monomialSpan (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) {a : E} (ha : a ∈ monomialSpan (p := p) Fs u y)
    (n : ℕ) : a ^ n ∈ monomialSpan (p := p) Fs u y := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomialSpan hu hy
  | succ n ih => rw [pow_succ]; exact mul_mem_monomialSpan hu hy ih ha

noncomputable def monomialSpanSubfield (hu : ∀ i, u i ∈ Fs) (hy : ∀ k, y k ∈ Fs) : Subfield E where
  carrier := (monomialSpan (p := p) Fs u y : Set E)
  mul_mem' := fun ha hb => mul_mem_monomialSpan hu hy ha hb
  one_mem' := one_mem_monomialSpan hu hy
  add_mem' := fun ha hb => (monomialSpan (p := p) Fs u y).add_mem ha hb
  zero_mem' := (monomialSpan (p := p) Fs u y).zero_mem
  neg_mem' := fun ha => (monomialSpan (p := p) Fs u y).neg_mem ha
  inv_mem' := fun a ha => by
    by_cases h : a = 0
    · rw [h, inv_zero]; exact (monomialSpan (p := p) Fs u y).zero_mem
    · have haF := mem_of_mem_monomialSpan (p := p) hu hy a ha
      have hinv : a⁻¹ = (a⁻¹) ^ p * a ^ (p - 1) := by
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
        rw [show p - 1 = q by omega, hq, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ h, one_pow,
          mul_one]
      show a⁻¹ ∈ (monomialSpan (p := p) Fs u y : Set E)
      rw [SetLike.mem_coe, hinv]
      exact mul_mem_monomialSpan hu hy (mem_monomialSpan_of_mem_pthPowers hu hy (pow_mem_pthPowers (Fs.inv_mem haF))) (pow_mem_monomialSpan hu hy ha _)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]
open Desingularization.LogResolution.DeckTransformations.PthPowers

lemma mem_of_isSeparable_of_pow_mem (A k : Subfield E) (hkA : k ≤ A) {g : E} (hg : IsSeparable k g) (hgp : g ^ p ∈ A) :
    g ∈ A := by
  have : CharP k p := (algebraMap k E).charP (algebraMap k E).injective p
  have : ExpChar k p := ExpChar.prime hp.out
  let Ai : IntermediateField k E := A.toIntermediateField (fun x => hkA x.2)
  have h1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable k E hg p 1
  have h2 : g ∈ IntermediateField.adjoin k {g} := IntermediateField.mem_adjoin_simple_self k g
  rw [h1, pow_one] at h2
  have h3 : IntermediateField.adjoin k {g ^ p} ≤ Ai := IntermediateField.adjoin_simple_le_iff.2 hgp
  exact h3 h2

theorem exists_pthPower_coeffs_of_dense (Fs : Subfield E) (hFc : IsClosed (Fs : Set E)) (K' : Subfield E) (hKF : K' ≤ Fs)
    {j m M e : ℕ} (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (y : Fin m → E) (hy : ∀ k, y k ∈ Fs)
    (h' : Fin M → E) (z' : Fin e → E) (hhF : ∀ i, h' i ∈ Fs) (hzF : ∀ i, z' i ∈ Fs)
    (hhs : ∀ i, IsSeparable (adjoinSubfield K' y) (h' i)) (hzs : ∀ i, IsSeparable (adjoinSubfield K' y) (z' i))
    (hdense : (Fs : Set E) ⊆ closure (adjoinHZSubfield K' y h' z' : Set E)) :
    ∀ a ∈ Fs, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, c I J ∈ Fs) ∧
      a = ∑ I, ∑ J, evalMonomial (fun i => (u i : E)) I * evalMonomial y J * c I J ^ p := by
  classical
  set ue : Fin j → E := fun i => (u i : E) with hue
  have hu : ∀ i, ue i ∈ Fs := fun i => hKF (u i).2
  set A := monomialSpanSubfield (p := p) (Fs := Fs) (u := ue) (y := y) hu hy with hA
  have hKA : K' ≤ A := by
    intro c hc
    obtain ⟨a, ha⟩ := hO.1 ⟨c, hc⟩
    have hc' : c = ∑ I, (∏ i, ue i ^ (I i : ℕ)) * ((a I : K') : E) ^ p := by
      have := congrArg Subtype.val ha
      simpa [ue] using this
    rw [hc']
    refine A.sum_mem fun I _ => ?_
    have hI : ∏ i, ue i ^ (I i : ℕ) = pBasisMonomial ue y (I, 0) := by simp [pBasisMonomial, evalMonomial]
    rw [hI, mul_comm]
    have := (monomialSpan (p := p) Fs ue y).smul_mem (⟨_, pow_mem_pthPowers (p := p) (hKF (a I).2)⟩ : pthPowers p Fs)
      (Submodule.subset_span (R := pthPowers p Fs) ⟨(I, 0), rfl⟩)
    rw [Subfield.smul_def, smul_eq_mul] at this
    exact this
  have hyA : ∀ k, y k ∈ A := fun k => by
    have := prod_pow_mul_prod_pow_mem_monomialSpan (p := p) hu hy (fun _ => 0) (fun k' => if k' = k then 1 else 0)
    have h2 : y k ∈ monomialSpan (p := p) Fs ue y := by simpa using this
    exact h2
  have hKyA : adjoinSubfield K' y ≤ A :=
    Subfield.closure_le.2 (Set.union_subset hKA (by rintro _ ⟨k, rfl⟩; exact hyA k))
  have hsep : ∀ g, g ∈ Fs → IsSeparable (adjoinSubfield K' y) g → g ∈ A := fun g hgF hg =>
    mem_of_isSeparable_of_pow_mem A (adjoinSubfield K' y) hKyA hg (mem_monomialSpan_of_mem_pthPowers hu hy (pow_mem_pthPowers hgF))
  have hLNA : adjoinHZSubfield K' y h' z' ≤ A := Subfield.closure_le.2 (Set.union_subset (Set.union_subset hKyA
    (by rintro _ ⟨i, rfl⟩; exact hsep _ (hhF i) (hhs i)))
    (by rintro _ ⟨i, rfl⟩; exact hsep _ (hzF i) (hzs i)))
  have hAc : IsClosed (A : Set E) := isClosed_span_range _ (isClosed_pthPowers Fs hFc) _
  intro a haF
  have haA : a ∈ monomialSpan (p := p) Fs ue y := (closure_minimal hLNA hAc) (hdense haF)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 haA
  choose l hlF hle using fun γ => (mem_pthPowers (p := p)).1 (c γ).2
  refine ⟨fun I J => l (I, J), fun I J => hlF _, ?_⟩
  rw [← hc, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Subfield.smul_def, smul_eq_mul, ← hle γ]
  simp only [pBasisMonomial, ue]
  ring

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]
open Desingularization.LogResolution.DeckTransformations.PthPowers

lemma eq_zero_of_sum_mul_pow_eq_zero_of_finite {α : Type} [Fintype α] [DecidableEq α] (A L0 : Subfield E) (hL0A : L0 ≤ A)
    (Mf My : α → E) (hMfL : ∀ a, Mf a ∈ L0)
    (hMi : ∀ ρ : α → E, (∀ a, ρ a ∈ L0) → ∑ a, Mf a * ρ a ^ p = 0 → ∀ a, ρ a = 0)
    {s : ℕ} (b : Fin s → E) (hbA : ∀ i, b i ∈ A)
    (hspan : ∀ z ∈ A, z ∈ Submodule.span L0 (Set.range b))
    (hgen : ∀ z ∈ A, ∃ d : α → E, (∀ γ, d γ ∈ A) ∧ z = ∑ γ, My γ * d γ ^ p)
    (cc : α → E) (hcA : ∀ γ, cc γ ∈ A) (hrel : ∑ γ, My γ * cc γ ^ p = 0) : cc = 0 := by
  classical
  by_contra hc0
  obtain ⟨α0, ha⟩ := Function.ne_iff.1 hc0
  obtain ⟨S, hSsub, hSspan, hSind⟩ := exists_linearIndependent L0 (Set.range b)
  haveI : Fintype S := ((Set.finite_range b).subset hSsub).fintype
  have hAspan : ∀ z ∈ A, z ∈ Submodule.span L0 (Set.range (Subtype.val : S → E)) := by
    intro z hz; rw [Subtype.range_coe, hSspan]; exact hspan z hz
  haveI hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hAspan 1 A.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hv := linearIndependent_pthPowers_mul_mul (p := p) (L := L0) Mf hMfL hMi (Subtype.val : S → E) hSind (cc α0 ^ p)
    (pow_ne_zero _ ha)
  let N : {β // β ≠ α0} × S → E := fun x => My x.1 * (x.2 : E) ^ p
  refine false_of_linearIndependent_prod_subset_span α0 _ hv N ?_
  rintro ⟨β, k⟩
  have hkA : (k : E) ∈ A := by
    obtain ⟨i, hi⟩ := hSsub k.2
    rw [← hi]; exact hbA i
  obtain ⟨d, hdA, hz⟩ := hgen (Mf β * k) (A.mul_mem (hL0A (hMfL β)) hkA)
  have e1 : ∀ γ, My γ * (cc α0 * d γ - cc γ * d α0) ^ p =
      cc α0 ^ p * (My γ * d γ ^ p) - d α0 ^ p * (My γ * cc γ ^ p) := by
    intro γ; rw [sub_pow_char, mul_pow, mul_pow]; ring
  have key : cc α0 ^ p * (Mf β * k) =
      ∑ γ ∈ Finset.univ.erase α0, My γ * (cc α0 * d γ - cc γ * d α0) ^ p := by
    rw [Finset.sum_erase _ (by rw [mul_comm (cc α0) (d α0), sub_self, zero_pow hp.out.ne_zero, mul_zero])]
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel, mul_zero, sub_zero, hz]
  show cc α0 ^ p * (Mf β * k) ∈ _
  rw [key]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : γ ≠ α0 := Finset.ne_of_mem_erase hγ
  have hg := hAspan _ (A.sub_mem (A.mul_mem (hcA α0) (hdA γ)) (A.mul_mem (hcA γ) (hdA α0)))
  have := mul_pow_mem_span_pthPowers (p := p) (Subtype.val : S → E) (My γ) hg
  exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨(⟨γ, hγ'⟩, k'), rfl⟩) this

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]
open Desingularization.LogResolution.DeckTransformations.PthPowers Desingularization.LogResolution.DeckTransformations.TateSubring

lemma basisVarMonomial_mem_adjoinVariables {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : basisVarMonomial u w α ∈ adjoinVariables K' w := by
  unfold basisVarMonomial basisMonomial
  refine (adjoinVariables K' w).mul_mem ((adjoinVariables K' w).prod_mem fun i _ => (adjoinVariables K' w).pow_mem
    ((le_sup_left : K' ≤ adjoinVariables K' w) (u i).2) _) ((adjoinVariables K' w).prod_mem fun k _ => (adjoinVariables K' w).pow_mem
    ((le_sup_right : _ ≤ adjoinVariables K' w) (Subfield.subset_closure ⟨k, rfl⟩)) _)

theorem exists_unique_pthPower_coeffs_of_dense (Fs : Subfield E) (hFc : IsClosed (Fs : Set E)) (K' : Subfield E) (hKF : K' ≤ Fs)
    {j m M e : ℕ} (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (y : Fin m → E) (hy : ∀ k, y k ∈ Fs)
    (h' : Fin M → E) (z' : Fin e → E) (hhF : ∀ i, h' i ∈ Fs) (hzF : ∀ i, z' i ∈ Fs)
    (hhs : ∀ i, IsSeparable (adjoinSubfield K' y) (h' i)) (hzs : ∀ i, IsSeparable (adjoinSubfield K' y) (z' i))
    (hLNF : adjoinHZSubfield K' y h' z' ≤ Fs) (hdense : (Fs : Set E) ⊆ closure (adjoinHZSubfield K' y h' z' : Set E))
    (w : Fin m → E) (hwF : ∀ i, w i ∈ Fs) (hG : IsGaussVariables K' w) :
    (∀ a ∈ Fs, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, c I J ∈ Fs) ∧
      a = ∑ I, ∑ J, evalMonomial (fun i => (u i : E)) I * evalMonomial y J * c I J ^ p) ∧
    ∀ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, c I J ∈ Fs) →
      ∑ I, ∑ J, evalMonomial (fun i => (u i : E)) I * evalMonomial y J * c I J ^ p = 0 → c = 0 := by
  classical
  have hex := exists_pthPower_coeffs_of_dense (p := p) Fs hFc K' hKF u hO y hy h' z' hhF hzF hhs hzs hdense
  refine ⟨hex, fun c hcF hrel => ?_⟩
  set LN := adjoinHZSubfield K' y h' z' with hLN
  have happ : ∀ i, ∃ t ∈ LN, ‖w i - t‖ < 1 / 2 := fun i => by
    obtain ⟨t, ht, hd⟩ := Metric.mem_closure_iff.1 (hdense (hwF i)) (1 / 2) (by norm_num)
    exact ⟨t, ht, by rwa [dist_eq_norm] at hd⟩
  choose w' hw'L hw'd using happ
  have hw'1 : ∀ i, ‖w' i‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (w i) (w' i - w i)
    rw [add_sub_cancel] at this
    refine this.trans (max_le (hG.1 i) ?_)
    rw [norm_sub_rev]; linarith [hw'd i]
  have hG' : IsGaussVariables K' w' := isGaussVariables_of_norm_sub_le K' w w' hG hw'1 (by norm_num) (by norm_num)
    (fun i => (hw'd i).le)
  have hind : AlgebraicIndependent K' w' := Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.algebraicIndependent_of_isGaussVariables K' w' hG'
  have hLNalg := isAlgebraic_adjoin_of_mem_adjoinHZSubfield K' y h' z' hhs hzs
  set R := adjoinVariables K' w' with hR
  have hint : ∀ t ∈ LN, IsIntegral R t := fun t ht =>
    isIntegral_adjoinVariables_of_isAlgebraic K' w' (isAlgebraic_adjoin_of_algebraicIndependent K' y (LN : Set E) hLNalg w' hind hw'L ht)
  have hyLN : ∀ k, y k ∈ LN := fun k => Subfield.subset_closure
    (Or.inl (Or.inl (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))))
  have hhLN : ∀ i, h' i ∈ LN := fun i => Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hzLN : ∀ i, z' i ∈ LN := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  set S0 : Finset E := Finset.univ.image y ∪ Finset.univ.image h' ∪ Finset.univ.image z' with hS0
  have hS0LN : ∀ x ∈ S0, x ∈ LN := by
    intro x hx
    simp only [hS0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hyLN k
    · exact hhLN i
    · exact hzLN i
  obtain ⟨d, b, hbM, hMspan⟩ := exists_finite_span_adjoin_of_isIntegral R S0 fun x hx => hint x (hS0LN x hx)
  set Mi := IntermediateField.adjoin R (S0 : Set E) with hMi
  have hKR : K' ≤ R := le_sup_left
  have hRF : R ≤ Fs := sup_le hKF (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hLNF (hw'L i)))
  have hLNM : ∀ t ∈ LN, t ∈ Mi := by
    have hKyM : adjoinSubfield K' y ≤ Mi.toSubfield := Subfield.closure_le.2 (Set.union_subset
      (fun c hc => Mi.algebraMap_mem (⟨c, hKR hc⟩ : R))
      (by rintro _ ⟨k, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
    have : LN ≤ Mi.toSubfield := Subfield.closure_le.2 (Set.union_subset (Set.union_subset hKyM
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
    exact fun t ht => this ht
  have hMF : Mi.toSubfield ≤ Fs := IntermediateField.adjoin_le_subfield R (S0 : Set E)
    (by rintro _ ⟨c, rfl⟩; exact hRF c.2) (fun x hx => hLNF (hS0LN x hx))
  have hbF : ∀ i, b i ∈ Fs := fun i => hMF (hbM i)
  set L0 := R.topologicalClosure with hL0
  have hL0F : L0 ≤ Fs := Subfield.topologicalClosure_minimal R hRF hFc
  have hRL0 : R ≤ L0 := Subfield.le_topologicalClosure R
  have hVc : IsClosed (Submodule.span L0 (Set.range b) : Set E) :=
    isClosed_span_range L0 (Subfield.isClosed_topologicalClosure R) b
  have hLNV : (LN : Set E) ⊆ Submodule.span L0 (Set.range b) := by
    intro t ht
    obtain ⟨cR, hcR⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hMspan t (hLNM t ht))
    rw [← hcR]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem (Submodule.span L0 (Set.range b)) (⟨cR i, hRL0 (cR i).2⟩ : L0)
      (Submodule.subset_span ⟨i, rfl⟩)
    simpa [Subfield.smul_def] using this
  have hspan : ∀ z ∈ Fs, z ∈ Submodule.span L0 (Set.range b) := fun z hz =>
    (closure_minimal hLNV hVc) (hdense hz)
  have hMi0 : ∀ ρ : (Fin j → Fin p) × (Fin m → Fin p) → E, (∀ a, ρ a ∈ L0) →
      ∑ a, basisVarMonomial u w' a * ρ a ^ p = 0 → ∀ a, ρ a = 0 := fun ρ hρ h0 a =>
    eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero hO hG' ρ hρ h0 a
  have hgen : ∀ z ∈ Fs, ∃ d : (Fin j → Fin p) × (Fin m → Fin p) → E, (∀ γ, d γ ∈ Fs) ∧
      z = ∑ γ, (evalMonomial (fun i => (u i : E)) γ.1 * evalMonomial y γ.2) * d γ ^ p := by
    intro z hz
    obtain ⟨cz, hczF, hcz⟩ := hex z hz
    exact ⟨fun γ => cz γ.1 γ.2, fun γ => hczF _ _, by simp only [hcz, Fintype.sum_prod_type]⟩
  have hcc := eq_zero_of_sum_mul_pow_eq_zero_of_finite (p := p) Fs L0 hL0F (basisVarMonomial u w') (fun γ => evalMonomial (fun i => (u i : E)) γ.1 * evalMonomial y γ.2)
    (fun a => hRL0 (basisVarMonomial_mem_adjoinVariables u w' a)) hMi0 b hbF hspan hgen (fun γ => c γ.1 γ.2)
    (fun γ => hcF _ _) (by simpa only [Fintype.sum_prod_type] using hrel)
  funext I J
  exact congrFun hcc (I, J)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {R : Type u} [CommRing R] {p : ℕ}

lemma isPBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (t ∘ e) := by
  intro f
  let E' : (ι → Fin p) ≃ (ι' → Fin p) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have hE' : ∀ I i', E' I i' = I (e i') := fun I i' => rfl
  have hmon : ∀ I, ∏ i', (t ∘ e) i' ^ ((E' I) i' : ℕ) = ∏ i, t i ^ (I i : ℕ) := fun I => by
    simp only [hE', Function.comp]
    exact Equiv.prod_comp e (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, ∑ I', (∏ i', (t ∘ e) i' ^ (I' i' : ℕ)) * c I' ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (E' I) ^ p := fun c => by
    rw [← Equiv.sum_comp E']
    simp_rw [hmon]
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨a ∘ E'.symm, ?_, fun b' hb' => ?_⟩
  · show f = _
    rw [hsum]; simpa using ha
  · have hb2 : f = ∑ I', (∏ i', (t ∘ e) i' ^ (I' i' : ℕ)) * b' I' ^ p := hb'
    rw [hsum] at hb2
    have := hu (fun I => b' (E' I)) hb2
    funext I'
    have h2 := congrFun this (E'.symm I')
    simpa using h2

lemma not_isPBasis_zero [Nontrivial R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis 0 t) : False := by
  obtain ⟨a0, h0, -⟩ := h 0
  obtain ⟨a1, h1, -⟩ := h 1
  simp only [pow_zero, mul_one] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

theorem isPBasisOfOrthonormal_of_existsSeparableDenseModel {p : ℕ} (hR : ExistsRingPBasisGenerators.{u} p) (hDM : ExistsSeparableDenseModel.{u} p) : IsPBasisOfOrthonormal.{u} p := by
  intro E _ _ _ _ K' hKc L _ _ D j u hO hw
  obtain ⟨w, hwF, hG⟩ := hw
  rcases CharP.char_is_prime_or_zero L p with hpp | hp0
  swap
  · subst hp0; exact (not_isPBasis_zero _ D.pb).elim
  have : Fact p.Prime := ⟨hpp⟩
  have hs := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv.symm _ D.pbst
  have hτ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv.symm _ D.pb
  obtain ⟨M, h, -, hτh, hfrac, τA, hτA, hτApb⟩ := hR L D.kst _ hs D.fg _ hτ ∅
  have hGood : D.IsRingPBasisGenerators h := by
    refine ⟨fun i => ?_, fun i => ?_, hfrac, τA ∘ finSumFinEquiv, fun i => ?_,
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv _ hτApb⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inl i))
      exact ⟨i', by simpa using hi'⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inr i))
      exact ⟨i', by simpa using hi'⟩
    · simp [hτA]
  obtain ⟨h', z', hh', hz', hx⟩ := hDM E K' hKc L D M h hGood 1 one_pos
  set S0 : Subfield E := Subfield.closure ((K' : Set E) ∪ Set.range D.x) with hS0
  set Fs := S0.topologicalClosure with hFs
  have hS0LeFs : S0 ≤ Fs := Subfield.le_topologicalClosure S0
  have hKF : K' ≤ Fs := fun c hc => hS0LeFs (Subfield.subset_closure (Or.inl hc))
  have hxF : ∀ g : L, D.x g ∈ Fs := fun g => hS0LeFs (Subfield.subset_closure (Or.inr ⟨g, rfl⟩))
  have hRC : ∀ a ∈ D.completedRingCompositum, a ∈ Fs := by
    intro a ha
    have h1 : Subring.closure ((K' : Set E) ∪ Set.range D.x) ≤ S0.toSubring :=
      Subring.closure_le.2 Subfield.subset_closure
    exact closure_mono h1 ha
  have hLNF : adjoinHZSubfield K' (D.x ∘ D.y) h' z' ≤ Fs := Subfield.closure_le.2 (Set.union_subset
    (Set.union_subset (Subfield.closure_le.2 (Set.union_subset hKF (by rintro _ ⟨k, rfl⟩; exact hxF _)))
      (by rintro _ ⟨i, rfl⟩; exact hRC _ (hh' i).1))
    (by rintro _ ⟨i, rfl⟩; exact hRC _ (hz' i).1))
  have hdense : (Fs : Set E) ⊆ closure (adjoinHZSubfield K' (D.x ∘ D.y) h' z' : Set E) := by
    have h1 : S0 ≤ (adjoinHZSubfield K' (D.x ∘ D.y) h' z').topologicalClosure := Subfield.closure_le.2
      (Set.union_subset (fun c hc => Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Or.inl (Or.inl (Subfield.subset_closure (Or.inl hc))))))
        (by rintro _ ⟨g, rfl⟩; exact hx g))
    exact closure_minimal h1 (Subfield.isClosed_topologicalClosure _)
  exact exists_unique_pthPower_coeffs_of_dense (p := p) Fs (Subfield.isClosed_topologicalClosure S0) K' hKF u hO (D.x ∘ D.y)
    (fun k => hxF _) h' z' (fun i => hRC _ (hh' i).1) (fun i => hRC _ (hz' i).1)
    (fun i => (hh' i).2.2) (fun i => (hz' i).2.2) hLNF hdense w (fun i => (hwF i).1) hG

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}
open Desingularization.LogResolution.DeckTransformations.DigitMonomials MvPolynomial

lemma norm_aeval_pow_le_norm_sum_mul_digitMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ} (β : Fin r → E)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (P : Fin r × DigitExponentIndex j m p a → MvPolynomial (Fin m) K') (x0 : Fin r × DigitExponentIndex j m p a) :
    ‖aeval w (P x0)‖ ^ (p ^ a) ≤
      ‖∑ x, aeval w (P x) ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2))‖ := by
  have hS : ∑ x, aeval w (P x) ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)) =
      ∑ i, β i * aeval w (digitPolynomialSum u fun k => P (i, k)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_digitPolynomialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  set S := ∑ x, aeval w (P x) ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)) with hSd
  have hq := p_pow_pos (p := p) a
  set C := ‖S‖ ^ ((p ^ a : ℕ) : ℝ)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  have hCq : C ^ (p ^ a) = ‖S‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hq.ne'
  have hle : ‖aeval w (P x0)‖ ≤ C := by
    refine norm_aeval_le_of_coeff_le w hw _ hC0 fun L0 => ?_
    obtain ⟨i0, D0, J0⟩ := x0
    have h1 := norm_pow_le_norm_sum_digitMonomial hu a (fun D => (((P (i0, (D, J0))).coeff L0 : K') : E))
      (fun D => SetLike.coe_mem _) D0
    have h2 := hβ (fun i => digitPolynomialSum u fun k => P (i, k)) i0 (exponentFinsupp J0 + p ^ a • L0)
    rw [coeff_digitPolynomialSum] at h2
    rw [← hS, ← hCq] at h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hC0 hq.ne').1 (h1.trans h2)
  calc ‖aeval w (P x0)‖ ^ (p ^ a) ≤ C ^ (p ^ a) := pow_le_pow_left₀ (norm_nonneg _) hle _
    _ = ‖S‖ := hCq

lemma norm_pow_le_norm_sum_mul_digitMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ} (β : Fin r → E)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (c : Fin r × DigitExponentIndex j m p a → E) (hc : ∀ x, c x ∈ adjoinVariables K' w) (x0 : Fin r × DigitExponentIndex j m p a) :
    ‖c x0‖ ^ (p ^ a) ≤ ‖∑ x, c x ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2))‖ := by
  classical
  obtain ⟨Q, hQ, hP⟩ := exists_common_denominator K' w c hc
  choose P hPc using hP
  have h := norm_aeval_pow_le_norm_sum_mul_digitMonomial hu hw β hβ P x0
  simp only [← hPc] at h
  have : ∑ x, (c x * aeval w Q) ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)) =
      aeval w Q ^ (p ^ a) * ∑ x, c x ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, norm_mul, mul_pow, norm_mul, norm_pow] at h
  have hpos : 0 < ‖aeval w Q‖ ^ (p ^ a) := pow_pos (norm_pos_iff.2 hQ) _
  exact le_of_mul_le_mul_right (h.trans_eq (mul_comm _ _)) hpos

lemma exists_approx_sum_digitMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a r : ℕ} (β : Fin r → E) (y : E)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ (A : Fin r → MvPolynomial (Fin m) K') (h : MvPolynomial (Fin m) K'),
      ‖aeval w h‖ = 1 ∧ ‖y - ∑ i, β i * aeval w (A i) / aeval w h‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ c : Fin r × DigitExponentIndex j m p a → E, (∀ x, c x ∈ adjoinVariables K' w) ∧
      ‖y - ∑ x, c x ^ (p ^ a) * (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2))‖ < ε := by
  intro ε hε
  obtain ⟨A, h, hh, hA⟩ := hy ε hε
  have hH : aeval w h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh
  choose c hcR hc using fun i => exists_aeval_eq_sum_digitMonomial_wMonomial w hu a (A i * h ^ (p ^ a - 1))
  refine ⟨fun x => c x.1 x.2 / aeval w h, fun x => div_mem (hcR _ _) (aeval_mem_adjoinVariables K' w h), ?_⟩
  have hz : ∑ x : Fin r × DigitExponentIndex j m p a, (c x.1 x.2 / aeval w h) ^ (p ^ a) *
      (β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)) = ∑ i, β i * aeval w (A i) / aeval w h := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := hc i
    rw [map_mul, map_pow] at e1
    have e2 : aeval w (A i) =
        (∑ k, digitMonomial u k.1 * wMonomial w k.2 * c i k ^ (p ^ a)) / aeval w h ^ (p ^ a - 1) := by
      rw [← e1]; field_simp
    rw [e2]
    have hq : aeval w h ^ (p ^ a) = aeval w h ^ (p ^ a - 1) * aeval w h := by
      rw [← pow_succ, Nat.sub_add_cancel (p_pow_pos a)]
    simp only [div_pow, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq]; field_simp
  rw [hz]; exact hA

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
open Desingularization.LogResolution.DeckTransformations.DigitMonomials MvPolynomial

noncomputable def iterateFrobeniusSubfield (a : ℕ) (S : Subfield E) : Subfield E := S.map (iterateFrobenius E p a)

lemma mem_iterateFrobeniusSubfield {a : ℕ} {S : Subfield E} {x : E} : x ∈ iterateFrobeniusSubfield (p := p) a S ↔ ∃ c ∈ S, c ^ (p ^ a) = x := by
  simp [iterateFrobeniusSubfield, Subfield.mem_map, iterateFrobenius_def]

end

section
open Desingularization.LogResolution.DeckTransformations.DigitMonomials MvPolynomial

theorem exists_orthonormal_family_dense_of_sphericallyComplete {p : ℕ} [hp : Fact p.Prime] (hG : ExistsDenseOrthonormalFamily.{u} p) {E : Type u} [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' F : Subfield E) (j m : ℕ) (u : Fin j → K')
    (w : Fin m → E) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : IsGaussVariables K' w) (hRF : adjoinVariables K' w ≤ F)
    (hfin : ∃ (s : ℕ) (θ : Fin s → E), ∀ y ∈ F, y ∈ Submodule.span (adjoinVariables K' w) (Set.range θ)) :
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ F ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ adjoinVariables K' w) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ F, ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ adjoinVariables K' w) ∧ ‖y - ∑ i, c i * e i‖ < ε := by
  classical
  obtain ⟨s, θs, hθs⟩ := hfin
  set R := adjoinVariables K' w with hRdef
  obtain ⟨D, f, a, θ, hfF, hspanf, hθsep, hT⟩ := exists_spanning_family_pow_mem_of_isSeparable (p := p) R F hRF θs hθs
  set Fs : Subfield E := K' ⊔ Subfield.closure (insert θ (Set.range w)) with hFs
  have hSubfieldLe : R ≤ Fs := sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) K'
  have hθT : θ ∈ Fs := (le_sup_right : _ ≤ Fs) (Subfield.subset_closure (Set.mem_insert _ _))
  set K1 := Fs.topologicalClosure with hK1
  obtain ⟨r, β, -, hBD⟩ := hG E K' Fs K1 hsph hval j m u w θ hu hw.2 hw.1 hθsep rfl rfl
  set q := p ^ a with hqdef
  have hq : 0 < q := p_pow_pos a
  set Rq := iterateFrobeniusSubfield (p := p) a R with hRq
  set Fq := iterateFrobeniusSubfield (p := p) a F with hFq
  let ι := Fin r × DigitExponentIndex j m p a
  let eq := Fintype.equivFin ι
  let N := Fintype.card ι
  let gx : ι → E := fun x => β x.1 * (digitMonomial u x.2.1 * wMonomial w x.2.2)
  let g : Fin N → E := fun k => gx (eq.symm k)
  have hg1 : ∀ k, ‖g k‖ ≤ 1 := by
    intro k
    simp only [g, gx, norm_mul]
    exact mul_le_one₀ (hBD.1 _).2 (by positivity)
      (mul_le_one₀ (norm_digitMonomial_le_one hu _) (norm_nonneg _) (norm_wMonomial_le_one hw.1 _))
  have hsum : ∀ c : Fin N → E, ∑ k, c k * g k = ∑ x : ι, c (eq x) * gx x := by
    intro c
    rw [← eq.sum_comp]
    simp [g]
  have hgR : ∀ c : Fin N → E, (∀ k, c k ∈ Rq) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖ := by
    intro c hc k
    choose c0 hc0R hc0 using fun k => (mem_iterateFrobeniusSubfield (p := p)).1 (hc k)
    have h1 := norm_pow_le_norm_sum_mul_digitMonomial hu hw.1 β hBD.2.1 (fun x => c0 (eq x)) (fun x => hc0R _) (eq.symm k)
    rw [hsum]
    have h2 : ∑ x : ι, c (eq x) * gx x = ∑ x : ι, c0 (eq x) ^ (p ^ a) * gx x :=
      Finset.sum_congr rfl fun x _ => by rw [hc0]
    rw [h2, ← hc0 k]
    simpa [norm_pow] using h1
  have hdense : ∀ t, ∀ ε : ℝ, 0 < ε →
      ∃ c : Fin N → E, (∀ k, c k ∈ Rq) ∧ ‖f t ^ q - ∑ k, c k * g k‖ < ε := by
    intro t ε hε
    have hK1 : f t ^ q ∈ K1 := Subfield.le_topologicalClosure _ (hT Fs hSubfieldLe hθT t)
    obtain ⟨c, hcR, hc⟩ := exists_approx_sum_digitMonomial (a := a) hu β (f t ^ q) (fun ε hε => hBD.2.2 _ hK1 ε hε) ε hε
    refine ⟨fun k => c (eq.symm k) ^ q, fun k => (mem_iterateFrobeniusSubfield (p := p)).2 ⟨_, hcR _, rfl⟩, ?_⟩
    rw [hsum]; simpa [gx] using hc
  set Kc := Rq.topologicalClosure with hKcd
  have hK : (Kc : Set E) = closure (Rq : Set E) := rfl
  have hgKc := norm_le_norm_linearCombination_of_closure Rq Kc hK g hg1 hgR
  choose b hb using fun t => exists_linearCombination_eq_of_approx Rq Kc hK g hgR (f t ^ q) (hdense t)
  have hRqF : Rq ≤ Fq := fun x hx => by
    obtain ⟨c, hc, hce⟩ := (mem_iterateFrobeniusSubfield (p := p)).1 hx
    exact (mem_iterateFrobeniusSubfield (p := p)).2 ⟨c, hRF hc, hce⟩
  have hfFq : ∀ t, f t ^ q ∈ Fq := fun t => (mem_iterateFrobeniusSubfield (p := p)).2 ⟨_, hfF t, rfl⟩
  have hspanFq : ∀ y ∈ Fq, ∃ c : Fin D → E, (∀ t, c t ∈ Rq) ∧ y = ∑ t, c t * f t ^ q := by
    intro y hy
    obtain ⟨z, hzF, rfl⟩ := (mem_iterateFrobeniusSubfield (p := p)).1 hy
    obtain ⟨c, hcR, hc⟩ := hspanf z hzF
    refine ⟨fun t => c t ^ q, fun t => (mem_iterateFrobeniusSubfield (p := p)).2 ⟨_, hcR t, rfl⟩, ?_⟩
    rw [hc, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_pow]
  obtain ⟨d, e, heF, heON, hedense⟩ := exists_orthonormal_family_dense_span Kc Rq Fq (Subfield.le_topologicalClosure Rq) hRqF
    (exists_near_of_mem_closure Rq Kc hK) g hg1 hgKc (fun t => f t ^ q) hfFq hspanFq
    (Matrix.of fun t k => b t k) hb
  choose e1 he1F he1 using fun i => (mem_iterateFrobeniusSubfield (p := p)).1 (heF i).1
  refine ⟨d, e1, fun i => ⟨he1F i, ?_⟩, fun c hc i => ?_, fun y hy ε hε => ?_⟩
  · have h1 := (heF i).2
    rw [← he1 i, norm_pow] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq.ne').1 h1
  · have h1 := heON (fun i => c i ^ q) (fun i => (mem_iterateFrobeniusSubfield (p := p)).2 ⟨_, hc i, rfl⟩) i
    have h2 : ∑ i', c i' ^ q * e i' = (∑ i', c i' * e1 i') ^ q := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun i' _ => by rw [mul_pow, he1]
    rw [h2, norm_pow, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq.ne').1 h1
  · obtain ⟨c, hcR, hc⟩ := hedense (y ^ q) ((mem_iterateFrobeniusSubfield (p := p)).2 ⟨y, hy, rfl⟩) (ε ^ q) (by positivity)
    choose c0 hc0R hc0 using fun i => (mem_iterateFrobeniusSubfield (p := p)).1 (hcR i)
    refine ⟨c0, hc0R, ?_⟩
    have h2 : y ^ q - ∑ i, c i * e i = (y - ∑ i, c0 i * e1 i) ^ q := by
      rw [sub_pow_char_pow, sum_pow_char_pow]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, he1, hc0]
    rw [h2, norm_pow] at hc
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hq.ne').1 hc

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p]

theorem exists_finite_dense_model_of_isGaussVariables (Fs : Subfield E) (K' : Subfield E) (hKF : K' ≤ Fs) {m M e : ℕ} (y : Fin m → E)
    (h' : Fin M → E) (z' : Fin e → E)
    (hhs : ∀ i, IsSeparable (adjoinSubfield K' y) (h' i)) (hzs : ∀ i, IsSeparable (adjoinSubfield K' y) (z' i))
    (hLNF : adjoinHZSubfield K' y h' z' ≤ Fs) (hdense : (Fs : Set E) ⊆ closure (adjoinHZSubfield K' y h' z' : Set E))
    (w : Fin m → E) (hwF : ∀ i, w i ∈ Fs) (hG : IsGaussVariables K' w) :
    ∃ (w' : Fin m → E) (Fm : Subfield E) (d : ℕ) (b : Fin d → E), (∀ i, ‖w i - w' i‖ ≤ 1 / 2) ∧
      IsGaussVariables K' w' ∧ (∀ i, w' i ∈ Fs) ∧ adjoinVariables K' w' ≤ Fm ∧ Fm ≤ Fs ∧ (Fs : Set E) ⊆ closure (Fm : Set E) ∧
      ∀ z ∈ Fm, z ∈ Submodule.span (adjoinVariables K' w') (Set.range b) := by
  classical
  set LN := adjoinHZSubfield K' y h' z' with hLN
  have happ : ∀ i, ∃ t ∈ LN, ‖w i - t‖ < 1 / 2 := fun i => by
    obtain ⟨t, ht, hd⟩ := Metric.mem_closure_iff.1 (hdense (hwF i)) (1 / 2) (by norm_num)
    exact ⟨t, ht, by rwa [dist_eq_norm] at hd⟩
  choose w' hw'L hw'd using happ
  have hw'1 : ∀ i, ‖w' i‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (w i) (w' i - w i)
    rw [add_sub_cancel] at this
    refine this.trans (max_le (hG.1 i) ?_)
    rw [norm_sub_rev]; linarith [hw'd i]
  have hG' : IsGaussVariables K' w' := isGaussVariables_of_norm_sub_le K' w w' hG hw'1 (by norm_num) (by norm_num)
    (fun i => (hw'd i).le)
  have hind : AlgebraicIndependent K' w' := Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation.algebraicIndependent_of_isGaussVariables K' w' hG'
  have hLNalg := isAlgebraic_adjoin_of_mem_adjoinHZSubfield K' y h' z' hhs hzs
  set R := adjoinVariables K' w' with hR
  have hint : ∀ t ∈ LN, IsIntegral R t := fun t ht =>
    isIntegral_adjoinVariables_of_isAlgebraic K' w' (isAlgebraic_adjoin_of_algebraicIndependent K' y (LN : Set E) hLNalg w' hind hw'L ht)
  have hyLN : ∀ k, y k ∈ LN := fun k => Subfield.subset_closure
    (Or.inl (Or.inl (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))))
  have hhLN : ∀ i, h' i ∈ LN := fun i => Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hzLN : ∀ i, z' i ∈ LN := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  set S0 : Finset E := Finset.univ.image y ∪ Finset.univ.image h' ∪ Finset.univ.image z' with hS0
  have hS0LN : ∀ x ∈ S0, x ∈ LN := by
    intro x hx
    simp only [hS0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hyLN k
    · exact hhLN i
    · exact hzLN i
  obtain ⟨d, b, hbM, hMspan⟩ := exists_finite_span_adjoin_of_isIntegral R S0 fun x hx => hint x (hS0LN x hx)
  set Mi := IntermediateField.adjoin R (S0 : Set E) with hMi
  have hKR : K' ≤ R := le_sup_left
  have hRF : R ≤ Fs := sup_le hKF (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hLNF (hw'L i)))
  have hLNM : LN ≤ Mi.toSubfield := by
    have hKyM : adjoinSubfield K' y ≤ Mi.toSubfield := Subfield.closure_le.2 (Set.union_subset
      (fun c hc => Mi.algebraMap_mem (⟨c, hKR hc⟩ : R))
      (by rintro _ ⟨k, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
    exact Subfield.closure_le.2 (Set.union_subset (Set.union_subset hKyM
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin _ _ (by simp [hS0])))
  have hMF : Mi.toSubfield ≤ Fs := IntermediateField.adjoin_le_subfield R (S0 : Set E)
    (by rintro _ ⟨c, rfl⟩; exact hRF c.2) (fun x hx => hLNF (hS0LN x hx))
  have hRM : R ≤ Mi.toSubfield := fun c hc => Mi.algebraMap_mem (⟨c, hc⟩ : R)
  refine ⟨w', Mi.toSubfield, d, b, fun i => (hw'd i).le, hG', fun i => hLNF (hw'L i), hRM, hMF,
    fun z hz => closure_mono hLNM (hdense hz), fun z hz => hMspan z hz⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {K' : Subfield E} {m : ℕ} {w w' : Fin m → E}
open MvPolynomial

lemma norm_aeval_eq_of_isGaussVariables (hw : IsGaussVariables K' w) (hw' : IsGaussVariables K' w') (P : MvPolynomial (Fin m) K') :
    ‖aeval w P‖ = ‖aeval w' P‖ :=
  le_antisymm (RestrictedSeriesEvaluation.norm_aeval_le_of_norm_coeff_le K' w hw.1 P (norm_nonneg _) fun I => RestrictedSeriesEvaluation.norm_coeff_le_norm_aeval K' w' hw' P I)
    (RestrictedSeriesEvaluation.norm_aeval_le_of_norm_coeff_le K' w' hw'.1 P (norm_nonneg _) fun I => RestrictedSeriesEvaluation.norm_coeff_le_norm_aeval K' w hw P I)

lemma norm_aeval_sub_le_of_isGaussVariables (hw : IsGaussVariables K' w) (hw' : IsGaussVariables K' w') {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : ∀ i, ‖w i - w' i‖ ≤ θ) (P : MvPolynomial (Fin m) K') :
    ‖aeval w P - aeval w' P‖ ≤ θ * ‖aeval w' P‖ := by
  rw [aeval_def, eval₂_eq, aeval_def, eval₂_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_
  rw [← mul_sub, norm_mul, mul_comm θ]
  refine mul_le_mul ?_ (norm_prod_sub_prod_le _ _ _ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw.1 i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw'.1 i)) hθ
    (fun i => norm_pow_sub_pow_le (hw.1 i) (hw'.1 i) hθ (hd i) _)) (norm_nonneg _) (norm_nonneg _)
  have := RestrictedSeriesEvaluation.norm_coeff_le_norm_aeval K' w' hw' P d
  rw [aeval_def, eval₂_eq] at this
  exact this

lemma exists_mem_adjoinVariables_norm_sub_le_half (hw : IsGaussVariables K' w) (hw' : IsGaussVariables K' w') (hd : ∀ i, ‖w i - w' i‖ ≤ 1 / 2) :
    ∀ c ∈ adjoinVariables K' w', ∃ c' ∈ adjoinVariables K' w, ‖c - c'‖ ≤ 1 / 2 * ‖c‖ := by
  intro c hc
  obtain ⟨P, Q, hQ, rfl⟩ := DigitMonomials.exists_eq_aeval_div_aeval K' w' c hc
  have hQe := norm_aeval_eq_of_isGaussVariables hw hw' Q
  have hQ0 : aeval w Q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQe; exact hQ (norm_eq_zero.1 hQe.symm)
  refine ⟨aeval w P / aeval w Q, div_mem (DigitMonomials.aeval_mem_adjoinVariables K' w P)
    (DigitMonomials.aeval_mem_adjoinVariables K' w Q), ?_⟩
  have hd' : ∀ i, ‖w' i - w i‖ ≤ 1 / 2 := fun i => by rw [norm_sub_rev]; exact hd i
  have key : aeval w' P / aeval w' Q - aeval w P / aeval w Q =
      (aeval w' P * (aeval w Q - aeval w' Q) + aeval w' Q * (aeval w' P - aeval w P)) /
        (aeval w' Q * aeval w Q) := by
    field_simp; ring
  have hPd := norm_aeval_sub_le_of_isGaussVariables hw hw' (by norm_num) hd Q
  have hPd2 := norm_aeval_sub_le_of_isGaussVariables hw' hw (by norm_num) hd' P
  rw [norm_aeval_eq_of_isGaussVariables hw hw' P] at hPd2
  have hnum : ‖aeval w' P * (aeval w Q - aeval w' Q) + aeval w' Q * (aeval w' P - aeval w P)‖ ≤
      1 / 2 * (‖aeval w' P‖ * ‖aeval w' Q‖) := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖aeval w' P‖ * ‖aeval w Q - aeval w' Q‖ ≤ ‖aeval w' P‖ * (1 / 2 * ‖aeval w' Q‖) :=
            mul_le_mul_of_nonneg_left hPd (norm_nonneg _)
        _ = 1 / 2 * (‖aeval w' P‖ * ‖aeval w' Q‖) := by ring
    · rw [norm_mul]
      calc ‖aeval w' Q‖ * ‖aeval w' P - aeval w P‖ ≤ ‖aeval w' Q‖ * (1 / 2 * ‖aeval w' P‖) :=
            mul_le_mul_of_nonneg_left hPd2 (norm_nonneg _)
        _ = 1 / 2 * (‖aeval w' P‖ * ‖aeval w' Q‖) := by ring
  have hn : 0 < ‖aeval w' Q‖ := norm_pos_iff.2 hQ
  rw [key, norm_div, norm_mul, norm_div, hQe, div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / 2 * (‖aeval w' P‖ * ‖aeval w' Q‖) := hnum
    _ = 1 / 2 * (‖aeval w' P‖ / ‖aeval w' Q‖) * (‖aeval w' Q‖ * ‖aeval w' Q‖) := by
        field_simp

lemma exists_near_mem_closure_adjoinVariables (hw : IsGaussVariables K' w) (hw' : IsGaussVariables K' w') (hd : ∀ i, ‖w i - w' i‖ ≤ 1 / 2) :
    ∀ c ∈ (adjoinVariables K' w').topologicalClosure, ∃ c' ∈ (adjoinVariables K' w).topologicalClosure,
      ‖c - c'‖ ≤ 1 / 2 * ‖c‖ := by
  intro c hc
  by_cases h0 : c = 0
  · exact ⟨0, Subfield.zero_mem _, by simp [h0]⟩
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 h0
  obtain ⟨r, hr, hcr⟩ := Metric.mem_closure_iff.1 hc (1 / 2 * ‖c‖) (by positivity)
  rw [dist_eq_norm] at hcr
  have hrc : ‖r‖ = ‖c‖ := by
    have h1 : ‖c - r‖ < ‖c‖ := by linarith
    have h2 := IsUltrametricDist.norm_add_le_max r (c - r)
    rw [add_sub_cancel] at h2
    have h3 := IsUltrametricDist.norm_add_le_max c (-(c - r))
    rw [norm_neg, show c + -(c - r) = r by ring] at h3
    rcases le_max_iff.1 h2 with h4 | h4
    · exact le_antisymm (h3.trans (max_le le_rfl h1.le)) h4
    · exact absurd h4 (not_le.2 h1)
  obtain ⟨r', hr'R, hrr'⟩ := exists_mem_adjoinVariables_norm_sub_le_half hw hw' hd r hr
  refine ⟨r', Subfield.le_topologicalClosure _ hr'R, ?_⟩
  have := IsUltrametricDist.norm_add_le_max (c - r) (r - r')
  rw [show c - r + (r - r') = c - r' by ring] at this
  refine this.trans (max_le hcr.le ?_)
  rw [← hrc]; exact hrr'

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

theorem orthonormal_spanning_of_mutual_half_approx (Fs L0 F0 : Subfield E) (hF0c : IsClosed (F0 : Set E)) (hF0F : F0 ≤ Fs) {d : ℕ}
    (e : Fin d → E) (heF : ∀ i, e i ∈ Fs) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (hON : ∀ c : Fin d → E, (∀ i, c i ∈ L0) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖)
    (hspan : ∀ y ∈ Fs, ∃ c : Fin d → E, (∀ i, c i ∈ L0) ∧ y = ∑ i, c i * e i)
    (hLF : ∀ c ∈ L0, ∃ c' ∈ F0, ‖c - c'‖ ≤ 1 / 2 * ‖c‖)
    (hFL : ∀ c ∈ F0, ∃ c' ∈ L0, ‖c - c'‖ ≤ 1 / 2 * ‖c‖) :
    (∀ c : Fin d → E, (∀ i, c i ∈ F0) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
    ∀ y ∈ Fs, ∃ c : Fin d → E, (∀ i, c i ∈ F0) ∧ y = ∑ i, c i * e i := by
  classical
  constructor
  · intro c hc i0
    have : Nonempty (Fin d) := ⟨i0⟩
    obtain ⟨i1, hi1⟩ := Finite.exists_max fun i => ‖c i‖
    set M := ‖c i1‖ with hM
    by_cases hM0 : M = 0
    · have := hi1 i0; rw [hM0] at this; exact this.trans (norm_nonneg _)
    have hMpos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM0)
    choose c' hc'L hcc' using fun i => hFL (c i) (hc i)
    have hy : ‖∑ i, (c i - c' i) * e i‖ ≤ 1 / 2 * M :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (he1 i)).trans ((hcc' i).trans
          (mul_le_mul_of_nonneg_left (hi1 i) (by norm_num)))
    have hx : M ≤ ‖∑ i, c' i * e i‖ := by
      refine le_trans ?_ (hON c' hc'L i1)
      have h2 := IsUltrametricDist.norm_add_le_max (c' i1) (c i1 - c' i1)
      rw [add_sub_cancel] at h2
      rcases le_max_iff.1 h2 with h3 | h3
      · exact h3
      · have := h3.trans (hcc' i1); rw [← hM] at this; linarith
    have hsum : ∑ i, c i * e i = ∑ i, c' i * e i + ∑ i, (c i - c' i) * e i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    exact (hi1 i0).trans (hx.trans (DigitMonomials.norm_le_norm_add_of_norm_lt (by linarith)))
  · have hstep : ∀ yv : E, ∃ c : Fin d → E, (∀ i, c i ∈ F0) ∧ (yv ∈ Fs →
        yv - ∑ i, c i * e i ∈ Fs ∧ ‖yv - ∑ i, c i * e i‖ ≤ 1 / 2 * ‖yv‖ ∧ ∀ i, ‖c i‖ ≤ ‖yv‖) := by
      intro yv
      by_cases hyv : yv ∈ Fs
      · obtain ⟨cl, hclL, hcl⟩ := hspan yv hyv
        choose ct hctF hct using fun i => hLF (cl i) (hclL i)
        refine ⟨ct, hctF, fun _ => ⟨Fs.sub_mem hyv (Fs.sum_mem fun i _ => Fs.mul_mem (hF0F (hctF i)) (heF i)),
          ?_, fun i => ?_⟩⟩
        · have : yv - ∑ i, ct i * e i = ∑ i, (cl i - ct i) * e i := by
            rw [hcl, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_right (norm_nonneg _) (he1 i)).trans ((hct i).trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hcl]; exact hON cl hclL i
        · have h2 := IsUltrametricDist.norm_add_le_max (cl i) (ct i - cl i)
          rw [add_sub_cancel] at h2
          have hcli : ‖cl i‖ ≤ ‖yv‖ := by rw [hcl]; exact hON cl hclL i
          refine h2.trans (max_le hcli ?_)
          rw [norm_sub_rev]
          refine (hct i).trans ?_
          nlinarith [norm_nonneg (cl i)]
      · exact ⟨0, fun _ => F0.zero_mem, fun h => absurd h hyv⟩
    choose C hCF hC using hstep
    intro y hy
    let Y : ℕ → E := fun n => Nat.rec y (fun _ yn => yn - ∑ i, C yn i * e i) n
    have hYs : ∀ n, Y (n + 1) = Y n - ∑ i, C (Y n) i * e i := fun n => rfl
    have hYF : ∀ n, Y n ∈ Fs ∧ ‖Y n‖ ≤ (1 / 2) ^ n * ‖y‖ := by
      intro n
      induction n with
      | zero => exact ⟨hy, by simp [Y]⟩
      | succ n ih =>
        rw [hYs]
        obtain ⟨h1, h2, -⟩ := hC (Y n) ih.1
        refine ⟨h1, h2.trans ?_⟩
        rw [pow_succ]
        nlinarith [ih.2, norm_nonneg (Y n)]
    have hCb : ∀ n i, ‖C (Y n) i‖ ≤ (1 / 2) ^ n * ‖y‖ := fun n i =>
      ((hC (Y n) (hYF n).1).2.2 i).trans (hYF n).2
    let S : ℕ → Fin d → E := fun N i => ∑ n ∈ Finset.range N, C (Y n) i
    have hSY : ∀ N, y - ∑ i, S N i * e i = Y N := by
      intro N
      induction N with
      | zero => simp [S, Y]
      | succ N ih =>
        have : y - ∑ i, S (N + 1) i * e i = (y - ∑ i, S N i * e i) - ∑ i, C (Y N) i * e i := by
          simp only [S, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
          ring
        rw [this, ih, hYs]
    have hSd : ∀ i N n, N ≤ n → ‖S n i - S N i‖ ≤ (1 / 2) ^ N * ‖y‖ := by
      intro i N n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have : S (n + 1) i - S N i = (S n i - S N i) + C (Y n) i := by
          simp only [S, Finset.sum_range_succ]; ring
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((hCb n i).trans ?_))
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
          (norm_nonneg _)
    have hb0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * ‖y‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const ‖y‖
    have hcau : ∀ i, CauchySeq fun N => S N i := by
      intro i
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => (1 / 2 : ℝ) ^ N * ‖y‖) (fun n k N hn hk => ?_) hb0
      rw [dist_eq_norm]
      have : S n i - S k i = (S n i - S N i) - (S k i - S N i) := by ring
      rw [this, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hSd i N n hn)
        (by rw [norm_neg]; exact hSd i N k hk))
    choose s hs using fun i => cauchySeq_tendsto_of_complete (hcau i)
    have hsF : ∀ i, s i ∈ F0 := fun i => hF0c.mem_of_tendsto (hs i)
      (Eventually.of_forall fun N => F0.sum_mem fun n _ => hCF _ i)
    refine ⟨s, hsF, ?_⟩
    have h1 : Tendsto (fun N => y - ∑ i, S N i * e i) atTop (𝓝 (y - ∑ i, s i * e i)) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => (hs i).mul_const (e i))
    have h2 : Tendsto (fun N => y - ∑ i, S N i * e i) atTop (𝓝 0) := by
      simp_rw [hSY]
      exact squeeze_zero_norm (fun N => (hYF N).2) hb0
    have := tendsto_nhds_unique h1 h2
    exact (sub_eq_zero.1 this)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables

noncomputable abbrev DenseModelData.adjoinClosure {p : ℕ} {E : Type u} [NormedField E] {K' : Subfield E} {L : Type u} [Field L]
    (D : DenseModelData p K' L) : Subfield E :=
  (Subfield.closure ((K' : Set E) ∪ Set.range D.x)).topologicalClosure

lemma exists_dense_adjoinHZSubfield {p : ℕ} [Fact p.Prime] (hR : ExistsRingPBasisGenerators.{u} p) (hDM : ExistsSeparableDenseModel.{u} p) {E : Type u}
    [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] {K' : Subfield E}
    (hKc : IsClosed (K' : Set E)) {L : Type u} [Field L] [CharP L p] (D : DenseModelData p K' L) :
    K' ≤ D.adjoinClosure ∧ (∀ g : L, D.x g ∈ D.adjoinClosure) ∧ ∃ (M e : ℕ) (h' : Fin M → E) (z' : Fin e → E),
      (∀ i, h' i ∈ D.adjoinClosure) ∧ (∀ i, z' i ∈ D.adjoinClosure) ∧ (∀ i, IsSeparable (adjoinSubfield K' (D.x ∘ D.y)) (h' i)) ∧
      (∀ i, IsSeparable (adjoinSubfield K' (D.x ∘ D.y)) (z' i)) ∧ adjoinHZSubfield K' (D.x ∘ D.y) h' z' ≤ D.adjoinClosure ∧
      (D.adjoinClosure : Set E) ⊆ closure (adjoinHZSubfield K' (D.x ∘ D.y) h' z' : Set E) := by
  have hs := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv.symm _ D.pbst
  have hτ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv.symm _ D.pb
  obtain ⟨M, h, -, hτh, hfrac, τA, hτA, hτApb⟩ := hR L D.kst _ hs D.fg _ hτ ∅
  have hGood : D.IsRingPBasisGenerators h := by
    refine ⟨fun i => ?_, fun i => ?_, hfrac, τA ∘ finSumFinEquiv, fun i => ?_,
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussVariables.isPBasis_comp_equiv finSumFinEquiv _ hτApb⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inl i))
      exact ⟨i', by simpa using hi'⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inr i))
      exact ⟨i', by simpa using hi'⟩
    · simp [hτA]
  obtain ⟨h', z', hh', hz', hx⟩ := hDM E K' hKc L D M h hGood 1 one_pos
  set S0 : Subfield E := Subfield.closure ((K' : Set E) ∪ Set.range D.x) with hS0
  have hS0LeFs : S0 ≤ D.adjoinClosure := Subfield.le_topologicalClosure S0
  have hKF : K' ≤ D.adjoinClosure := fun c hc => hS0LeFs (Subfield.subset_closure (Or.inl hc))
  have hxF : ∀ g : L, D.x g ∈ D.adjoinClosure := fun g => hS0LeFs (Subfield.subset_closure (Or.inr ⟨g, rfl⟩))
  have hRC : ∀ a ∈ D.completedRingCompositum, a ∈ D.adjoinClosure := by
    intro a ha
    have h1 : Subring.closure ((K' : Set E) ∪ Set.range D.x) ≤ S0.toSubring :=
      Subring.closure_le.2 Subfield.subset_closure
    exact closure_mono h1 ha
  refine ⟨hKF, hxF, _, _, h', z', fun i => hRC _ (hh' i).1, fun i => hRC _ (hz' i).1,
    fun i => (hh' i).2.2, fun i => (hz' i).2.2, ?_, ?_⟩
  · exact Subfield.closure_le.2 (Set.union_subset
      (Set.union_subset (Subfield.closure_le.2 (Set.union_subset hKF (by rintro _ ⟨k, rfl⟩; exact hxF _)))
        (by rintro _ ⟨i, rfl⟩; exact hRC _ (hh' i).1))
      (by rintro _ ⟨i, rfl⟩; exact hRC _ (hz' i).1))
  · have h1 : S0 ≤ (adjoinHZSubfield K' (D.x ∘ D.y) h' z').topologicalClosure := Subfield.closure_le.2
      (Set.union_subset (fun c hc => Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Or.inl (Or.inl (Subfield.subset_closure (Or.inl hc))))))
        (by rintro _ ⟨g, rfl⟩; exact hx g))
    exact closure_minimal h1 (Subfield.isClosed_topologicalClosure _)

def ExistsOrthonormalBasisOverAdjoin (p : ℕ) : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E),
    IsClosed (K' : Set E) → Desingularization.AbsorbingWords.SphericallyComplete K' → (∀ r : ℝ, 0 ≤ r → ∃ a ∈ K', ‖a‖ = r) →
    ∀ {j : ℕ} (u : Fin j → K'), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    ∀ (L : Type u) [Field L] [CharP L p] (D : DenseModelData p K' L) (w : Fin D.m → E),
      (∀ i, w i ∈ D.completedCompositum ∧ ‖w i‖ ≤ 1) → IsGaussVariables K' w →
      ∃ (d : ℕ) (b : Fin d → E), (∀ i, b i ∈ D.completedCompositum ∧ ‖b i‖ = 1) ∧
        (∀ c : Fin d → E, (∀ i, c i ∈ closure (Subfield.closure ((K' : Set E) ∪ Set.range w) : Set E)) →
          ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) ∧
        ∀ a ∈ D.completedCompositum, ∃ c : Fin d → E,
          (∀ i, c i ∈ closure (Subfield.closure ((K' : Set E) ∪ Set.range w) : Set E)) ∧ a = ∑ i, c i * b i

theorem existsOrthonormalBasisOverAdjoin_of_existsDenseOrthonormalFamily {p : ℕ} (hR : ExistsRingPBasisGenerators.{u} p) (hDM : ExistsSeparableDenseModel.{u} p) (hG : ExistsDenseOrthonormalFamily.{u} p) : ExistsOrthonormalBasisOverAdjoin.{u} p := by
  intro E _ _ _ _ K' hKc hsph hval j u hO L _ _ D w hwF hGw
  rcases CharP.char_is_prime_or_zero L p with hpp | hp0
  swap
  · subst hp0; exact (not_isPBasis_zero _ D.pb).elim
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨hKF, hxF, M, e, h', z', hhF, hzF, hhs, hzs, hLNF, hdense⟩ := exists_dense_adjoinHZSubfield hR hDM hKc D
  set Fs := D.adjoinClosure with hFs
  have hFc : IsClosed (Fs : Set E) := Subfield.isClosed_topologicalClosure _
  obtain ⟨w', Fm, d0, b0, hd, hG', hw'F, hRFm, hFmF, hFcl, hFmspan⟩ :=
    exists_finite_dense_model_of_isGaussVariables Fs K' hKF (D.x ∘ D.y) h' z' hhs hzs hLNF hdense w (fun i => (hwF i).1) hGw
  obtain ⟨d, eb, heF, heON, hedense⟩ :=
    exists_orthonormal_family_dense_of_sphericallyComplete hG K' Fm j D.m u w' hsph hval hO hG' hRFm ⟨d0, b0, hFmspan⟩
  set R' := adjoinVariables K' w' with hR'
  set L0 := R'.topologicalClosure with hL0
  have hK : (L0 : Set E) = closure (R' : Set E) := rfl
  have he1 : ∀ i, ‖eb i‖ ≤ 1 := fun i => (heF i).2
  have hON0 := DigitMonomials.norm_le_norm_linearCombination_of_closure R' L0 hK eb he1 heON
  have hONL : ∀ c : Fin d → E, (∀ i, c i ∈ L0) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * eb i'‖ :=
    fun c hc i => hON0 (fun i => ⟨c i, hc i⟩) i
  have hspanL : ∀ y ∈ Fs, ∃ c : Fin d → E, (∀ i, c i ∈ L0) ∧ y = ∑ i, c i * eb i := by
    intro y hy
    have happ : ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ R') ∧ ‖y - ∑ i, c i * eb i‖ < ε := by
      intro ε hε
      obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 (hFcl hy) ε hε
      rw [dist_eq_norm] at hyz
      obtain ⟨c, hcR, hc⟩ := hedense z hz ε hε
      refine ⟨c, hcR, ?_⟩
      have := IsUltrametricDist.norm_add_le_max (y - z) (z - ∑ i, c i * eb i)
      rw [show y - z + (z - ∑ i, c i * eb i) = y - ∑ i, c i * eb i by ring] at this
      exact this.trans_lt (max_lt hyz hc)
    obtain ⟨c, hc⟩ := DigitMonomials.exists_linearCombination_eq_of_approx R' L0 hK eb heON y happ
    exact ⟨fun i => c i, fun i => (c i).2, hc⟩
  set F0 := (adjoinVariables K' w).topologicalClosure with hF0
  have hRwF : adjoinVariables K' w ≤ Fs := sup_le hKF (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact (hwF i).1))
  have hF0F : F0 ≤ Fs := Subfield.topologicalClosure_minimal _ hRwF hFc
  have hd' : ∀ i, ‖w' i - w i‖ ≤ 1 / 2 := fun i => by rw [norm_sub_rev]; exact hd i
  obtain ⟨hONF, hspanF⟩ := orthonormal_spanning_of_mutual_half_approx Fs L0 F0 (Subfield.isClosed_topologicalClosure _) hF0F eb
    (fun i => hFmF (heF i).1) he1 hONL hspanL (exists_near_mem_closure_adjoinVariables hGw hG' hd) (exists_near_mem_closure_adjoinVariables hG' hGw hd')
  have hcl : closure (Subfield.closure ((K' : Set E) ∪ Set.range w) : Set E) = (F0 : Set E) := by
    have : Subfield.closure ((K' : Set E) ∪ Set.range w) = adjoinVariables K' w := le_antisymm
      (Subfield.closure_le.2 (Set.union_subset (fun c hc => (le_sup_left : K' ≤ adjoinVariables K' w) hc)
        (by rintro _ ⟨i, rfl⟩; exact (le_sup_right : _ ≤ adjoinVariables K' w) (Subfield.subset_closure ⟨i, rfl⟩))))
      (sup_le (fun c hc => Subfield.subset_closure (Or.inl hc))
        (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩))))
    rw [this]; rfl
  refine ⟨d, eb, fun i => ⟨hFmF (heF i).1, le_antisymm (he1 i) ?_⟩, fun c hc i => ?_, fun a ha => ?_⟩
  · have h1 := hONL (Pi.single i 1) (fun i' => by
      by_cases h : i' = i
      · subst h; simp [L0.one_mem]
      · simp [h, L0.zero_mem]) i
    simpa [Pi.single_apply] using h1
  · exact hONF c (fun i => by rw [← SetLike.mem_coe, ← hcl]; exact hc i) i
  · obtain ⟨c, hc, hca⟩ := hspanF a ha
    exact ⟨c, fun i => by rw [hcl]; exact hc i, hca⟩

theorem existsOrthonormalBasisOverAdjoin_of_existsSeparableDenseModel {p : ℕ} (hR : ExistsRingPBasisGenerators.{u} p) (hDM : ExistsSeparableDenseModel.{u} p) : ExistsOrthonormalBasisOverAdjoin.{u} p := by
  intro E _ _ _ _ K' hKc hsph hval j u hO L _ _ D w hwF hGw
  rcases CharP.char_is_prime_or_zero L p with hpp | hp0
  swap
  · subst hp0; exact (not_isPBasis_zero _ D.pb).elim
  have : Fact p.Prime := ⟨hpp⟩
  exact existsOrthonormalBasisOverAdjoin_of_existsDenseOrthonormalFamily hR hDM (Desingularization.LogResolution.AlgClosedValuedFields.existsDenseOrthonormalFamily_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.coordinateDegreeBoundOfIntegral) E K' hKc hsph hval u hO L D w hwF hGw

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
