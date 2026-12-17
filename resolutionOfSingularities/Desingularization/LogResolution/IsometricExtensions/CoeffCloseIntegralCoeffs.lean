import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I; rw [coeff_C]; split_ifs <;> simp [hc]

lemma hasIntegralCoeffs_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  simpa using hasIntegralCoeffs_C (j := j) (c := (1 : P)) (by simp)

lemma hasIntegralCoeffs_zero : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by simp

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma hasIntegralCoeffs_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := by
  rw [sub_eq_add_neg]; exact hasIntegralCoeffs_add hf (hasIntegralCoeffs_neg hg)

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  classical
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero => simpa using hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntegralCoeffs_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasIntegralCoeffs_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntegralCoeffs_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasIntegralCoeffs_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma HasIntegralCoeffs.hasBoundedCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma HasIntegralCoeffs.supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

def integralSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {f | HasIntegralCoeffs f}
  mul_mem' := hasIntegralCoeffs_mul
  one_mem' := hasIntegralCoeffs_one
  add_mem' := hasIntegralCoeffs_add
  zero_mem' := hasIntegralCoeffs_zero
  neg_mem' := hasIntegralCoeffs_neg

lemma hasIntegralCoeffs_det (M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h : ∀ a b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (M a b)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs M.det := by
  let M' : Matrix (Fin j) (Fin j) (integralSubring (j := j) (P := P)) := fun a b => ⟨M a b, h a b⟩
  have hM : M = M'.map (integralSubring (j := j) (P := P)).subtype := by ext a b; rfl
  have h2 := RingHom.map_det (integralSubring (j := j) (P := P)).subtype M'
  rw [RingHom.mapMatrix_apply] at h2
  rw [hM, ← h2]
  exact (Matrix.det M').2

lemma isAdmissibleSubst_zero_iff {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ ↔ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) ∧ constantCoeff (τ m) = 0 := by
  constructor
  · intro h m; exact ⟨(h m).1, norm_le_zero_iff.1 (h m).2⟩
  · intro h m; exact ⟨(h m).1, by rw [(h m).2, norm_zero]⟩

lemma constantCoeff_eq_zero_of_isAdmissibleSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) (m : Fin j) : constantCoeff (τ m) = 0 :=
  (isAdmissibleSubst_zero_iff.1 h m).2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffClose (ε : ℝ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ I, ‖coeff I (f - g)‖ ≤ ε

lemma coeffClose_refl {ε : ℝ} (hε : 0 ≤ ε) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : CoeffClose ε f f := fun I => by simpa using hε

lemma CoeffClose.mul {ε : ℝ} {f f' g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g')
    (h1 : CoeffClose ε f f') (h2 : CoeffClose ε g g') : CoeffClose ε (f * g) (f' * g') := fun I => by
  classical
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hε hf h2 I
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hε zero_le_one h1 hg' I

lemma CoeffClose.pow {ε : ℝ} {f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hε : 0 ≤ ε) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hf' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f')
    (h : CoeffClose ε f f') (n : ℕ) : CoeffClose ε (f ^ n) (f' ^ n) := by
  induction n with
  | zero => simpa using coeffClose_refl hε (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  | succ n ih => rw [pow_succ, pow_succ]; exact CoeffClose.mul hε (hasIntegralCoeffs_pow hf n) hf' ih h

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : Fin j) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single s n) = τ s ^ n := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_monomialSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod; exact hasIntegralCoeffs_prod _ _ fun m _ => hasIntegralCoeffs_pow (hτ m) _

lemma coeffClose_monomialSubst {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hτ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' m)) (h : ∀ m, CoeffClose ε (τ m) (τ' m)) (I : Fin j →₀ ℕ) :
    CoeffClose ε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ' I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero]; exact coeffClose_refl hε _
  · intro s n I _ _ ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single, monomialSubst_single]
    exact CoeffClose.mul hε (hasIntegralCoeffs_pow (hτ s) n) (hasIntegralCoeffs_monomialSubst hτ' I) (CoeffClose.pow hε (hτ s) (hτ' s) (h s) n) ih

lemma norm_coeff_comp_sub_le_of_coeffClose [CompleteSpace P] {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ)
    (hτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ') (h : ∀ m, CoeffClose ε (τ m) (τ' m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' f)‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← Summable.tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ le_rfl zero_lt_one hf J)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ' le_rfl zero_lt_one hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have hc := coeffClose_monomialSubst hε (fun m => (hτ m).1) (fun m => (hτ' m).1) h I J
  rwa [map_sub] at hc

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, hf.2⟩

lemma hasConstantNorm_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (f * g) := by
  classical
  refine ⟨by rw [map_mul (constantCoeff (σ := Fin j) (R := P))]; exact mul_ne_zero hf.1 hg.1, fun I => ?_⟩
  have e : constantCoeff (f * g) = constantCoeff f * constantCoeff g := map_mul _ _ _
  rw [e, norm_mul]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (norm_nonneg _) (norm_nonneg _) hf.2 hg.2 I

lemma constantCoeff_comp [CompleteSpace P] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = constantCoeff f := by
  have h1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f - C (constantCoeff f)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  conv_lhs => rw [h1]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, map_add, constantCoeff_C]
  have h0 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - C (constantCoeff f))) = 0 := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => constantCoeff_eq_zero_of_isAdmissibleSubst hτ m)]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun m => constantCoeff_eq_zero_of_isAdmissibleSubst hτ m)
      (fun m => constantCoeff_eq_zero_of_isAdmissibleSubst hτ m) (by simp)
  rw [h0, add_zero]

lemma hasConstantNorm_comp [CompleteSpace P] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  refine ⟨by rw [constantCoeff_comp hτ (hasBoundedCoeffs_of_hasConstantNorm hf)]; exact hf.1, fun I => ?_⟩
  rw [constantCoeff_comp hτ (hasBoundedCoeffs_of_hasConstantNorm hf)]
  have hc := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ le_rfl zero_le_one (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (ρ := 0) hf.2) I
  simpa using hc

lemma hasConstantNorm_jacobian_of_isPolydiscAutomorphism {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism v) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) := by
  refine ⟨fun h => ?_, fun I => ?_⟩
  · have h2 := hv.2; rw [h, norm_zero] at h2; exact zero_ne_one h2
  · rw [hv.2]; exact hasIntegralCoeffs_det _ (fun a b => by simp only [Matrix.of_apply]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hv.1 a).1 b) I

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ)

lemma artinSchreierSubst_self (a : Fin j) (π : P) : artinSchreierSubst p a π a = X a ^ p - C (π ^ (p - 1)) * X a := by simp [artinSchreierSubst]

lemma artinSchreierSubst_of_ne {a m : Fin j} (π : P) (h : m ≠ a) : artinSchreierSubst p a π m = X m := by simp [artinSchreierSubst, h]

lemma isAdmissibleSubst_artinSchreierSubst (hp : 1 ≤ p) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := by
  rw [isAdmissibleSubst_zero_iff]; intro m
  by_cases h : m = a
  · subst h; rw [artinSchreierSubst_self]
    refine ⟨hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_X _) _) (hasIntegralCoeffs_mul (hasIntegralCoeffs_C ?_) (hasIntegralCoeffs_X _)), ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    · simp [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow (by omega : p ≠ 0)]
  · rw [artinSchreierSubst_of_ne p π h]; exact ⟨hasIntegralCoeffs_X m, constantCoeff_X m⟩

lemma charP_polydiscSeries [CharP P p] : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma formalPartialDeriv_X (b m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if b = m then 1 else 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]; split_ifs <;> simp_all

lemma formalPartialDeriv_artinSchreierSubst [Fact p.Prime] [CharP P p] (a b m : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m) = if b = m then (if m = a then -C (π ^ (p - 1)) else 1) else 0 := by
  classical
  have := charP_polydiscSeries (j := j) (P := P) p
  by_cases h : m = a
  · subst h
    rw [artinSchreierSubst_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, map_sub, Derivation.leibniz, pderiv_pow, pderiv_C, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, formalPartialDeriv_X]
    simp only [CharP.cast_eq_zero, zero_mul, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [artinSchreierSubst_of_ne p π h, formalPartialDeriv_X]; simp [h]

lemma jacobian_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (artinSchreierSubst p a π) = -C (π ^ (p - 1)) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have hM : (Matrix.of fun m b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m)) =
      Matrix.diagonal (fun m => if m = a then -C (π ^ (p - 1)) else 1) := by
    ext m b
    rw [Matrix.of_apply, formalPartialDeriv_artinSchreierSubst, Matrix.diagonal_apply]
    by_cases h : m = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [hM, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

lemma hasConstantNorm_jacobian_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ : π ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (artinSchreierSubst p a π)) := by
  classical
  rw [jacobian_artinSchreierSubst]
  refine ⟨by simp [hπ], fun I => ?_⟩
  rw [← map_neg, coeff_C, constantCoeff_C]; split_ifs <;> simp

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower
