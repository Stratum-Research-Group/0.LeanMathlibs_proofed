import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SubstitutionEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F)

def initialHeight (l : Fin Δ.Fr.m) : T.KK := ⟨η (F.h (Fin.cast Δ.em l)), T.L_le _⟩

def basePoint (a : Fin Δ.Fr.m) : T.KK := ∑ l, inclusion T (Δ.Fr.M a l) * initialHeight T F Δ l

def initialSet : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma closedBall_subset_algebraic {x : P} (hx : x ∈ initialSet T) : x ∈ T.ambientAlgebra := subset_closure hx

lemma subfield_subset_closedBall {x : P} (hx : x ∈ T.K') : x ∈ initialSet T := Subring.subset_closure (Or.inl hx)

lemma range_subset_closedBall (h : K) : η h ∈ initialSet T := Subring.subset_closure (Or.inr ⟨h, rfl⟩)

lemma coe_basePoint (a : Fin Δ.Fr.m) : (basePoint T F Δ a : P) = F.x (Fin.cast Δ.em a) := by
  rw [F.x_eq, basePoint]
  push_cast
  simp only [initialHeight, inclusion]
  rw [← Fintype.sum_equiv (finCongr Δ.em) _ _ (fun l => rfl)]
  refine Fintype.sum_congr _ _ fun l => ?_
  simp only [finCongr_apply]
  change ((Δ.Fr.M a l : T.K') : P) * _ = _
  rw [Δ.M_eq]

lemma basePoint_mem_closedBall (a : Fin Δ.Fr.m) : (basePoint T F Δ a : P) ∈ initialSet T := by
  rw [basePoint]
  push_cast
  exact (initialSet T).sum_mem fun l _ => (initialSet T).mul_mem (subfield_subset_closedBall T (Δ.Fr.M a l).2) (range_subset_closedBall T _)

lemma norm_basePoint_le (a : Fin Δ.Fr.m) : ‖basePoint T F Δ a‖ ≤ 1 := by
  change ‖(basePoint T F Δ a : P)‖ ≤ 1
  rw [coe_basePoint]; exact F.x_le _

lemma basePoint_orthogonal (c : Fin Δ.Fr.m → P) (hc : ∀ a, c a ∈ T.K') (a : Fin Δ.Fr.m) :
    ‖c a‖ ≤ ‖∑ b, c b * (basePoint T F Δ b : P)‖ := by
  have := F.orth (fun a' => c (Fin.cast Δ.em.symm a')) (fun a' => hc _) (Fin.cast Δ.em a)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  convert this using 2
  rw [← Fintype.sum_equiv (finCongr Δ.em) _ _ (fun l => rfl)]
  refine Fintype.sum_congr _ _ fun l => ?_
  simp [coe_basePoint]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

noncomputable def firstHeight (l : Fin Δ.Fr.m) : G.E := thetaSeries T G (initialHeight T F Δ l)

include hte in
lemma nextPoint_eq (a : Fin Δ.Fr.m) :
    ∑ l, ((Δ.Fr.M.map (reducedThetaSeries T G G' tay' htl) a l : firstExtensionField T G G') : G.E) * firstHeight T F Δ G l =
      thetaSeries T G (basePoint T F Δ a) := by
  rw [basePoint, map_sum]
  refine Fintype.sum_congr _ _ fun l => ?_
  rw [map_mul, Matrix.map_apply, firstHeight, restrictedTranslation_coe T G G' tay' htl hte]
  rfl

include hte in
theorem isOrthogonal_one (hO : T.orthogonalComplement) (hbig : LargeAction k P) (c : Fin Δ.Fr.m → firstExtensionField T G G') (a : Fin Δ.Fr.m) :
    ‖(c a : G.E)‖ ≤ ‖∑ b, (c b : G.E) *
      ∑ l, ((Δ.Fr.M.map (reducedThetaSeries T G G' tay' htl) b l : firstExtensionField T G G') : G.E) * firstHeight T F Δ G l‖ := by
  simp_rw [nextPoint_eq T F Δ G G' tay' htl hte]
  exact isOrthogonal_basis T G G' hO hbig (basePoint T F Δ) (fun s => ⟨closedBall_subset_algebraic T (basePoint_mem_closedBall T F Δ s), norm_basePoint_le T F Δ s⟩)
    (fun c hc s => basePoint_orthogonal T F Δ c hc s) (fun b => (c b : G.E)) (fun b => (c b).2) a

include hte in
lemma norm_nextPoint_le (a : Fin Δ.Fr.m) :
    ‖∑ l, ((Δ.Fr.M.map (reducedThetaSeries T G G' tay' htl) a l : firstExtensionField T G G') : G.E) * firstHeight T F Δ G l‖ ≤ 1 := by
  rw [nextPoint_eq T F Δ G G' tay' htl hte, norm_translation]; exact norm_basePoint_le T F Δ a
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
