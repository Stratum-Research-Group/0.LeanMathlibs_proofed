import Desingularization.SemistableReduction.WeightedGaussCompletion.CoefficientFieldInclusion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F)

def genAmbient (l : Fin Δ.Fr.m) : T.KK := ⟨η (F.h (Fin.cast Δ.em l)), T.L_le _⟩

def matrixGenSum (a : Fin Δ.Fr.m) : T.KK := ∑ l, coeffFieldInclusion T (Δ.Fr.M a l) * genAmbient T F Δ l

def adjoinImageSubring : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma mem_adjoinClosure_of_mem_adjoinImageSubring {x : P} (hx : x ∈ adjoinImageSubring T) : x ∈ T.adjoinClosure := subset_closure hx

lemma mem_adjoinImageSubring_of_mem_coeffField {x : P} (hx : x ∈ T.K') : x ∈ adjoinImageSubring T := Subring.subset_closure (Or.inl hx)

lemma eta_mem_adjoinImageSubring (h : K) : η h ∈ adjoinImageSubring T := Subring.subset_closure (Or.inr ⟨h, rfl⟩)

lemma coe_matrixGenSum_eq_basis (a : Fin Δ.Fr.m) : (matrixGenSum T F Δ a : P) = F.x (Fin.cast Δ.em a) := by
  rw [F.x_eq, matrixGenSum]
  push_cast
  simp only [genAmbient, coeffFieldInclusion]
  rw [← Fintype.sum_equiv (finCongr Δ.em) _ _ (fun l => rfl)]
  refine Fintype.sum_congr _ _ fun l => ?_
  simp only [finCongr_apply]
  change ((Δ.Fr.M a l : T.K') : P) * _ = _
  rw [Δ.M_eq]

lemma matrixGenSum_mem_adjoinImageSubring (a : Fin Δ.Fr.m) : (matrixGenSum T F Δ a : P) ∈ adjoinImageSubring T := by
  rw [matrixGenSum]
  push_cast
  exact (adjoinImageSubring T).sum_mem fun l _ => (adjoinImageSubring T).mul_mem (mem_adjoinImageSubring_of_mem_coeffField T (Δ.Fr.M a l).2) (eta_mem_adjoinImageSubring T _)

lemma norm_matrixGenSum_le_one (a : Fin Δ.Fr.m) : ‖matrixGenSum T F Δ a‖ ≤ 1 := by
  change ‖(matrixGenSum T F Δ a : P)‖ ≤ 1
  rw [coe_matrixGenSum_eq_basis]
  exact F.x_le _

lemma norm_le_norm_sum_mul_matrixGenSum (c : Fin Δ.Fr.m → P) (hc : ∀ a, c a ∈ T.K') (a : Fin Δ.Fr.m) :
    ‖c a‖ ≤ ‖∑ b, c b * (matrixGenSum T F Δ b : P)‖ := by
  have := F.orth (fun a' => c (Fin.cast Δ.em.symm a')) (fun a' => hc _) (Fin.cast Δ.em a)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  convert this using 2
  rw [← Fintype.sum_equiv (finCongr Δ.em) _ _ (fun l => rfl)]
  refine Fintype.sum_congr _ _ fun l => ?_
  simp [coe_matrixGenSum_eq_basis]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

noncomputable def thetaGen (l : Fin Δ.Fr.m) : G.E := taylorEmbedding T G (genAmbient T F Δ l)

include hte in
lemma sum_map_matrix_mul_thetaGen_eq (a : Fin Δ.Fr.m) :
    ∑ l, ((Δ.Fr.M.map (thetaCoeffField T G G' tay' htl) a l : extensionHomRange T G G') : G.E) * thetaGen T F Δ G l =
      taylorEmbedding T G (matrixGenSum T F Δ a) := by
  rw [matrixGenSum, map_sum]
  refine Fintype.sum_congr _ _ fun l => ?_
  rw [map_mul, Matrix.map_apply, thetaGen, coe_thetaCoeffField T G G' tay' htl hte]
  rfl

include hte in
theorem norm_le_norm_sum_mul_matrix_thetaGen (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (c : Fin Δ.Fr.m → extensionHomRange T G G') (a : Fin Δ.Fr.m) :
    ‖(c a : G.E)‖ ≤ ‖∑ b, (c b : G.E) *
      ∑ l, ((Δ.Fr.M.map (thetaCoeffField T G G' tay' htl) b l : extensionHomRange T G G') : G.E) * thetaGen T F Δ G l‖ := by
  simp_rw [sum_map_matrix_mul_thetaGen_eq T F Δ G G' tay' htl hte]
  exact norm_le_norm_sum_mul_taylorEmbedding T G G' hO hbig (matrixGenSum T F Δ) (fun s => ⟨mem_adjoinClosure_of_mem_adjoinImageSubring T (matrixGenSum_mem_adjoinImageSubring T F Δ s), norm_matrixGenSum_le_one T F Δ s⟩)
    (fun c hc s => norm_le_norm_sum_mul_matrixGenSum T F Δ c hc s) (fun b => (c b : G.E)) (fun b => (c b).2) a

include hte in
lemma norm_sum_map_matrix_mul_thetaGen_le_one (a : Fin Δ.Fr.m) :
    ‖∑ l, ((Δ.Fr.M.map (thetaCoeffField T G G' tay' htl) a l : extensionHomRange T G G') : G.E) * thetaGen T F Δ G l‖ ≤ 1 := by
  rw [sum_map_matrix_mul_thetaGen_eq T F Δ G G' tay' htl hte, norm_taylorEmbedding]
  exact norm_matrixGenSum_le_one T F Δ a
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
