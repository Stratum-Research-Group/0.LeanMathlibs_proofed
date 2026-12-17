import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalTaylorExpansion
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
import Desingularization.PowerSeriesOrder.OrthonormalSpan
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameCoefficientSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] {F : Type u} [NormedField F]

lemma coeff_hasseDeriv (I J : σ →₀ ℕ) (f : MvPowerSeries σ F) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : F)) * coeff (J + I) f := rfl

lemma norm_prod_choose_le_one [IsUltrametricDist F] (I J : σ →₀ ℕ) :
    ‖(∏ s, ((J s + I s).choose (I s) : F))‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ =>
    IsUltrametricDist.norm_natCast_le_one F _

lemma isBdd_hasseDeriv [IsUltrametricDist F] (I : σ →₀ ℕ) {f : MvPowerSeries σ F} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun J => ?_⟩
  rw [coeff_hasseDeriv, norm_mul]
  calc _ ≤ 1 * C := mul_le_mul (norm_prod_choose_le_one I J) (hC _) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

lemma hasseDeriv_zero (f : MvPowerSeries σ F) : hasseDeriv 0 f = f := by
  ext J; rw [coeff_hasseDeriv]; simp

lemma hasseDeriv_sum_smul {ι : Type*} (s : Finset ι) (I : σ →₀ ℕ) (c : ι → F)
    (f : ι → MvPowerSeries σ F) : hasseDeriv I (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • hasseDeriv I (f i) := by
  ext J
  rw [coeff_hasseDeriv, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_smul, coeff_hasseDeriv, smul_eq_mul]; ring
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : PowerSeriesModel p ι t j} {hj : j ≤ n} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} (L : FieldTower S hj w E)

lemma boundedSeriesMap_eq_zero (g : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) (hg : g.1 = 0) :
    (L.ζ g : E.Q) = 0 := by
  have := L.ζ_C 0 g (by rw [hg, map_zero])
  simpa using this

lemma boundedSeriesMap_sum {ι' : Type*} (s : Finset ι') (c : ι' → L.Kj) (f : ι' → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) (g : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f})
    (hg : g.1 = ∑ i ∈ s, c i • f i) : (L.ζ g : E.Q) = ∑ i ∈ s, (c i : E.Q) * L.ζ ⟨f i, hf i⟩ := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => rw [Finset.sum_empty]; exact boundedSeriesMap_eq_zero L g (by rw [hg, Finset.sum_empty])
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hg ⊢
    let g1 : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨c a • f a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf a)⟩
    let g2 : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
      ⟨∑ i ∈ s, c i • f i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf i)⟩
    let gc : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨C (c a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
    have h1 := L.ζ_add g1 g2 g hg
    have h2 := L.ζ_mul gc ⟨f a, hf a⟩ g1 (by show c a • f a = C (c a) * f a; rw [smul_eq_C_mul])
    have h3 := L.ζ_C (c a) gc rfl
    rw [h1, Subfield.coe_add, h2, Subfield.coe_mul, h3, ih g2 rfl]

lemma seriesEmbedding_mem_subtowerField (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : L.O) (ha : (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj G) : L.ξ a ∈ L.Kj := by
  rw [L.Kj_eq]
  exact (le_sup_right : Subfield.closure _ ≤ L.K' ⊔ _) (Subfield.subset_closure ⟨a, G, ha, rfl⟩)

lemma hasBoundedCoeffs_frameCoeff {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj g I) := by
  obtain ⟨C, hC⟩ := hg; exact ⟨C, fun B => hC _⟩

open Classical in
noncomputable def frameCoeffSeries (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun I =>
  if hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (frameCoeff hj g I)) then
    ⟨L.ξ ⟨extendVars hj (frameCoeff hj g I), (L.O_eq _).2 hb⟩, seriesEmbedding_mem_subtowerField L _ _ rfl⟩ else 0

lemma coeff_frameCoeffSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (a : L.O) (ha : (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj (frameCoeff hj g I)) :
    ((coeff I (frameCoeffSeries L g) : L.Kj) : E.Q) = L.ξ a := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (frameCoeff hj g I)) := ha ▸ (L.O_eq a).1 a.2
  show ((frameCoeffSeries L g I : L.Kj) : E.Q) = _
  rw [frameCoeffSeries, dif_pos hb]
  show L.ξ _ = L.ξ a
  congr 1; exact Subtype.ext ha.symm

lemma hasBoundedCoeffs_frameCoeffSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeffSeries L g) := by
  refine ⟨Desingularization.NonarchimedeanAnalysis.supNorm g, fun I => ?_⟩
  have hb := AnalyticFrames.FiberBlockHomogeneity.isBounded_extendVars hj (hasBoundedCoeffs_frameCoeff (hj := hj) hg I)
  have := coeff_frameCoeffSeries L I ⟨_, (L.O_eq _).2 hb⟩ rfl
  calc ‖coeff I (frameCoeffSeries L g)‖ = ‖((coeff I (frameCoeffSeries L g) : L.Kj) : E.Q)‖ := rfl
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj (frameCoeff hj g I)) := by rw [this, L.ξ_iso]
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj g I) := AnalyticFrames.FiberBlockHomogeneity.supNorm_extendVars hj (hasBoundedCoeffs_frameCoeff (hj := hj) hg I)
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun B => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg _

lemma extendVars_smul (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (c • f) = c • extendVars hj f := by
  unfold extendVars; exact MvPowerSeries.subst_smul (AnalyticFrames.FiberBlockHomogeneity.hasSubst_X_castLE hj) c f

lemma frameCoeff_hasseDeriv (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    frameCoeff hj (hasseDeriv (Finsupp.mapDomain Subtype.val J) g) I =
      (∏ t : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ((I t + J t).choose (J t) : P)) • frameCoeff hj g (I + J) := by
  classical
  ext B
  rw [coeff_smul, AnalyticFrames.FiberBlockHomogeneity.coeff_fiberCoeff_eq_coeff_add, AnalyticFrames.FiberBlockHomogeneity.coeff_fiberCoeff_eq_coeff_add, coeff_hasseDeriv, Finsupp.mapDomain_add,
    ← add_assoc]
  congr 1
  rw [← Finset.prod_filter_of_ne (p := fun s : Fin n => j ≤ (s : ℕ)) ?_]
  · rw [Finset.prod_subtype (p := fun s : Fin n => j ≤ (s : ℕ)) (Finset.univ.filter fun s : Fin n => j ≤ (s : ℕ)) (by simp)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : Finsupp.mapDomain (Fin.castLE hj) B t.1 = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨m, hm⟩
      have h2 := t.2
      rw [← hm, Fin.val_castLE] at h2
      exact absurd m.isLt (by omega)
    rw [Finsupp.add_apply, h1, zero_add, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · intro s _ hs
    by_contra hjs
    apply hs
    have : Finsupp.mapDomain Subtype.val J s = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, rfl⟩; exact hjs t.2)
    rw [this]; simp

lemma boundedSeriesMap_hasseDeriv_frameCoeffSeries [IsUltrametricDist P] {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ)
    (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv J (frameCoeffSeries L g))) (a : L.O)
    (ha : (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv (Finsupp.mapDomain Subtype.val J) g) :
    (L.ζ ⟨hasseDeriv J (frameCoeffSeries L g), hb⟩ : E.Q) = L.ξ a := by
  refine L.ζ_O a _ fun I a' ha' => ?_
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (frameCoeff hj g (I + J))) := AnalyticFrames.FiberBlockHomogeneity.isBounded_extendVars hj (hasBoundedCoeffs_frameCoeff (hj := hj) hg _)
  let b : L.O := ⟨_, (L.O_eq _).2 hb2⟩
  have hab : a' = algebraMap P L.O (∏ t : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ((I t + J t).choose (J t) : P)) * b := by
    apply Subtype.ext
    rw [ha', ha, frameCoeff_hasseDeriv, extendVars_smul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C,
      ← smul_eq_C_mul]
  rw [coeff_hasseDeriv, Subfield.coe_mul, coeff_frameCoeffSeries L (I + J) b rfl, hab, map_mul, L.ξ_C, map_prod]
  simp only [map_natCast]
  push_cast
  rfl

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameCoefficientSeries
