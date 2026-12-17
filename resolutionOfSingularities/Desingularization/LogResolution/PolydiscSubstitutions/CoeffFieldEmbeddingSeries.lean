import Desingularization.LogResolution.PolydiscSubstitutions.BaseCoordDerivative
import Desingularization.CompleteValuedFields.BoundedCoeffs
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma constantCoeff_subst_of_constantCoeff_eq_zero {α γ : Type} {R : Type*} [CommRing R] [Finite α] {a : α → MvPowerSeries γ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries α R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

lemma hasBoundedCoeffs_of_norm_coeff_le {E : Type*} [NormedField E] (f : PowerSeries E) {B : ℝ}
    (h : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  refine ⟨B, fun I => ?_⟩
  have : I = Finsupp.single () (I ()) := Finsupp.ext fun u => by cases u; simp
  rw [this]; exact h _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_ambientField_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma embedding_coeffField_mem_imageAmbientField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := embedding_ambientField_mem_imageAmbientField Z ⟨x, Y.T.le₂ x.2⟩

lemma imageAmbientField_le_ambientField : Z.N₀ ≤ Z.N := fun c hc => by
  have h1 := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h1

noncomputable def kappaBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem Z.N₀.one_mem) _) (embedding_coeffField_mem_imageAmbientField Z _)⟩,
    hasBoundedCoeffs_of_norm_coeff_le _ (B := ‖x‖) fun m => by
      rw [PowerSeries.coeff_mk]
      show ‖(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact W.le x m⟩

lemma coeffFieldEmbedding_eq_eval_kappaBoundedSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (kappaBoundedSeries Z x) :=
  Z.κ_eq x _ fun m => by simp [kappaBoundedSeries]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries]; exact Z.Z.mem _

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  rw [Z.κ_eq x ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩]
  · exact Z.Z.cst ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  · intro m
    rw [hx, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma coeffFieldEmbedding_eq_sub_slope_mul_of_eq_lastCoord (x : Y.T.K') (hx : (x : P) = η (lastCoord t hj)) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) := by
  have hmv := W.mv x hx
  set a : Z.N₀ := ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ with ha
  set c : Z.N₀ := ⟨-Z.E.i (W.lam : P), Z.N₀.neg_mem (embedding_coeffField_mem_imageAmbientField Z _)⟩ with hc
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
  let fcX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fc.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a + PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fcX.2⟩
  have e1 : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hmv]
    rcases m with _ | _ | m <;>
      simp [f, a, c, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C_mul]
  rw [e1, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a fa rfl, Z.Z.cst c fc rfl,
    Z.b₀_eq fX rfl]
  simp only [a, c]; ring

lemma subst_taylor_eq_subst_map_seriesEmbedding {m : ℕ} (l : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q)
    (hl : ∀ a, constantCoeff (l a) = 0) (h : K) (x : Z.N) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    subst l (Z.taylor x) = subst (fun b => l (Sum.inl b)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.Φ h)) := by
  have hB : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) P)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hB' : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hC : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hA : HasSubst (Sum.elim (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) :=
    hasSubst_of_constantCoeff_zero fun a => by
      cases a with
      | inl b => simp
      | inr b => exact b.elim0
  have hL : HasSubst l := hasSubst_of_constantCoeff_zero hl
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ x hx, Y.T.taylor_map_eq_subst h, map_subst hB]
  simp only [map_X]
  rw [subst_comp_subst_apply hB' hA]
  have e : (fun b : Fin n => subst (Sum.elim (fun b : Fin n =>
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) = fun b => X (Sum.inl b) :=
    funext fun b => by rw [subst_X hA]; rfl
  rw [e, subst_comp_subst_apply hC hL]
  congr 1; funext b; rw [subst_X hL]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
