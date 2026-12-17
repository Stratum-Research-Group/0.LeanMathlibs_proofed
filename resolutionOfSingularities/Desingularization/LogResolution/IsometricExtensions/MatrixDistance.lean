import Desingularization.LogResolution.IsometricExtensions.NormAlgHom
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

section
variable {H : Type u} [NormedField H]

lemma tsum_mem_of_isClosed {ι : Type*} (S : Subfield H) (hS : IsClosed (S : Set H)) {t : ι → H}
    (ht : ∀ i, t i ∈ S) : ∑' i, t i ∈ S := by
  classical
  by_cases hs : Summable t
  · exact hS.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun F => S.sum_mem fun i _ => ht i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact S.zero_mem

lemma evalTsum_mem_of_isClosed {j : ℕ} (S : Subfield H) (hS : IsClosed (S : Set H)) {x : Fin j → H}
    (hx : ∀ m, x m ∈ S) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : ∀ I, coeff I f ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum x f ∈ S := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  refine tsum_mem_of_isClosed S hS fun I => S.mul_mem (hf I) ?_
  unfold Finsupp.prod
  exact prod_mem fun m _ => S.pow_mem (hx m) _

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ : ℝ} (L : TowerLevel p G β Kh γ) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

lemma apply_embedding_coordinate_of_isGraphPoint {ι : G.E →+* H} {x e : Fin j → H} {T : G.E →+* H} (hP : L.IsGraphPoint ι x e T) (m : Fin j) :
    T (G.ψ (G.u m)) = ι (G.ψ (G.u m)) + e m := by
  rw [hP.2.2, G.taylor_coordinate, map_add, map_C, map_X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hP.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma matrixDistanceLE_symm {T₁ T₂ : G.E →+* H} {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₂ T₁ c :=
  ⟨h.1, fun a b => (h.2 a b).symm⟩

lemma matrixDistanceLE_mono {T₁ T₂ : G.E →+* H} {c c' : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) (hc : c ≤ c') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c' :=
  ⟨h.1.trans hc, fun a b => ⟨(h.2 a b).1.trans hc, (h.2 a b).2.trans hc⟩⟩

lemma matrixDistanceLE_trans [IsUltrametricDist H] {T₁ T₂ T₃ : G.E →+* H} {c c' : ℝ} (h₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c)
    (h₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₂ T₃ c') (hdet : (M.map T₂).det ≠ 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₃ (c * c') := by
  have hc : 0 ≤ c := zero_le_one.trans h₁.1
  have hc' : 0 ≤ c' := zero_le_one.trans h₂.1
  have hu : IsUnit (M.map T₂).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨one_le_mul_of_one_le_of_one_le h₁.1 h₂.1, fun a b => ⟨?_, ?_⟩⟩
  · have e : M.map T₃ * (M.map T₁)⁻¹
        = (M.map T₃ * (M.map T₂)⁻¹) * (M.map T₂ * (M.map T₁)⁻¹) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₂)⁻¹, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [e, mul_comm c]
    exact norm_mul_apply_le_mul _ _ hc' hc (fun a b => (h₂.2 a b).1) (fun a b => (h₁.2 a b).1) a b
  · have e : M.map T₁ * (M.map T₃)⁻¹
        = (M.map T₁ * (M.map T₂)⁻¹) * (M.map T₂ * (M.map T₃)⁻¹) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₂)⁻¹, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [e]
    exact norm_mul_apply_le_mul _ _ hc hc' (fun a b => (h₁.2 a b).2) (fun a b => (h₂.2 a b).2) a b

lemma det_map_ne_zero_of_isSeparableTriangularFrame {k : Type u} [Field k] [Algebra k P] {β : Fin j → G.O} {r : ℕ} {b : Fin r → G.E}
    (hF : Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k M b) (T : G.E →+* H) : (M.map T).det ≠ 0 := by
  have hdet : (M.map T).det = T M.det := (RingHom.map_det T M).symm
  rw [hdet, map_ne_zero]
  have hlt : M.BlockTriangular OrderDual.toDual := fun a l hal => hF.1 a l hal
  rw [Matrix.det_of_lowerTriangular M hlt, Finset.prod_ne_zero_iff]
  intro a _
  obtain ⟨c, hc, hMc⟩ := hF.2.1 a
  rw [hMc]
  have hu : IsUnit (algebraMap P G.O c) := (IsUnit.mk0 c hc).map _
  exact (hu.map G.ψ).ne_zero

end

end Desingularization.LogResolution.FiberSystems.MatrixDistance
