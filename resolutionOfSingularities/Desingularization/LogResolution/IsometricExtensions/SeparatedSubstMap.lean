import Desingularization.LogResolution.IsometricExtensions.FiniteAgreementSets
open scoped TensorProduct
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

lemma norm_add_add_le {H : Type u} [NormedField H] [IsUltrametricDist H] {u v w : H} {C : ℝ}
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ C) : ‖u + v + w‖ ≤ C := by
  have h1 : ‖u + v‖ ≤ C :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hw)

lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_sub_substMap_le_of_separatesPartners (hPt : GraphPointsFiniteSeparated.{u} k p) {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    {Kh : Subfield G.E} {γ l : ℝ} (L : TowerLevel p G β Kh γ) (hKcl : IsClosed (Kh : Set G.E))
    (hKP : ∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) (hKβ : ∀ m, G.ψ (β m) ∈ Kh)
    (hl0 : 0 < l) (hlγ : l < γ ^ 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₁ : ℝ}
    (hS : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c) (hc1 : c₁ ≤ c)
    {z : G.E ⊗[Kh] G.E → ℝ} (R : GaussRealization Kh l z) (hW : L.DistanceLe M b R c₁) {d : ℝ} (hd : d < 1)
    (hdist : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ ≤ d * ‖a‖) :
    ∀ y, ‖R.ι₁ (L.σ y) - R.ι₂ (L.σ y)‖ ≤ l / γ * ‖y‖ := by
  obtain ⟨ρ, s₀, hρ1, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  have hx : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  obtain ⟨e₁, e₂, T₁, T₂, hP1, hP2, hb, hDl⟩ := hW
  obtain ⟨-, h1iso, h1c, h1P, h1β, -, h1σ, -⟩ := (hP R.H R.ι₁ R.x R.iso.1 hx).1 e₁ T₁ hP1
  obtain ⟨-, h2iso, h2c, h2P, h2β, -, h2σ, -⟩ := (hP R.H R.ι₂ R.x R.iso.2 hx).1 e₂ T₂ hP2
  have hmap : ∀ m, map R.ι₁ (L.tn m) = map R.ι₂ (L.tn m) := fun m => by
    ext I; rw [coeff_map, coeff_map]; exact R.agree _ (L.tn_mem m I)
  have hpart : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β (max ρ d) T₁ T₂ := by
    refine ⟨⟨fun x => ⟨h1iso x, h2iso x⟩, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
    · rw [h1P, h2P]; exact R.agree _ (hKP c)
    · rw [h1β, h2β, hmap]
    · have e : T₂ x - T₁ x = (T₂ x - R.ι₂ x) + (R.ι₂ x - R.ι₁ x) + (R.ι₁ x - T₁ x) := by ring
      have hx0 := norm_nonneg x
      rw [e]
      refine norm_add_add_le ((h2c x).trans ?_) ?_ ?_
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
      · rw [norm_sub_rev]
        exact (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
      · rw [norm_sub_rev]
        exact (h1c x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
  have hDlc : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c :=
    ⟨hDl.1.trans hc1, fun a b => ⟨(hDl.2 a b).1.trans hc1, (hDl.2 a b).2.trans hc1⟩⟩
  have hT : T₁ = T₂ := hS R.H T₁ T₂ (max ρ d) (max_lt hρ1 hd) hpart hb hDlc
  intro y
  have e : R.ι₁ (L.σ y) - R.ι₂ (L.σ y) =
      (R.ι₁ (L.σ y) - T₁ (L.σ y)) + (T₂ (L.σ y) - R.ι₂ (L.σ y)) + 0 := by rw [hT]; ring
  rw [e]
  refine norm_add_add_le ?_ (h2σ y) (by rw [norm_zero]; positivity)
  rw [norm_sub_rev]
  exact h1σ y

lemma norm_embedding_coordinate {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (m : Fin j) :
    ‖G.ψ (G.u m)‖ = 1 := by
  rw [G.iso, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]

lemma norm_embedding_le_one {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma jacobianAtOrigin_sub_C {j : ℕ} {E : Type u} [NormedField E] (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (x : Fin j → E) :
    jacobianAtOrigin (fun m => F m - C (x m)) = jacobianAtOrigin F := by
  unfold jacobianAtOrigin; congr 1; ext a b
  simp [coeff_C, Finsupp.single_eq_zero]

theorem apply_substMap_eq_of_dist_le [Fact p.Prime] [CharP k p] (hUU : RingHomUniqueAndDisplaced.{u} p) (hN : UltrametricInverseFunction.{u}) {j : ℕ}
    {P : Type u} [NormedField P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
    {Kh : Subfield G.E} {γ l : ℝ} (L : TowerLevel p G β Kh γ) (hl0 : 0 < l) (hlγ : l < γ ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] (T T' : G.E →+* Q) (hT : IsIsometric T) (hKh : ∀ a ∈ Kh, T a = T' a)
    (hclose : ∀ y, ‖T (L.σ y) - T' (L.σ y)‖ ≤ l / γ * ‖y‖) :
    ∀ y, T (L.σ y) = T' (L.σ y) := by
  have : CharP G.E p := charP_field (k := k) G
  set φ : G.E →+* Q := T.comp L.σ with hφ
  set φ' : G.E →+* Q := T'.comp L.σ with hφ'
  have hφiso : ∀ x, ‖φ x‖ = ‖x‖ := fun x => by rw [hφ, RingHom.comp_apply, hT, L.sig.1]
  set c' := l / γ with hc'
  have hc'0 : 0 ≤ c' := div_nonneg hl0.le hγ0.le
  have hc'γ : c' < γ := by rw [hc', div_lt_iff₀ hγ0]; nlinarith
  have hc'1 : c' < 1 := hc'γ.trans hγ1
  have hcl : ∀ x, ‖φ' x - φ x‖ ≤ c' * ‖x‖ := fun x => by
    rw [norm_sub_rev]; exact hclose x
  set u : Fin j → G.E := fun m => G.ψ (G.u m) with hu
  set z' : Fin j → Q := fun m => φ' (u m) - φ (u m) with hz'
  have hz'c : ∀ m, ‖z' m‖ ≤ c' := fun m => by
    have := hcl (u m); rw [hu, norm_embedding_coordinate, mul_one] at this; exact this
  have hUφ := hUU G.E (Fin j) u G.opb Q φ (fun x => (hφiso x).le)
  obtain ⟨φ'', h''u, h''c, h''s⟩ := hUφ.2 inferInstance G.taylor ⟨G.constantCoeff_taylor, G.taylor_coordinate, G.norm_coeff_taylor_le⟩ z' c'
    hc'0 hc'1 hz'c
  have hU'' := hUU G.E (Fin j) u G.opb Q φ'' (fun x => (norm_apply_eq_of_norm_sub_le hφiso hc'1 h''c x).le)
  have heq : φ' = φ'' := by
    refine hU''.1 φ' c' hc'1 (fun x => ?_) (fun m => ?_)
    · have e : φ' x - φ'' x = (φ' x - φ x) - (φ'' x - φ x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le (hcl x) (h''c x))
    · rw [h''u m, hz']; ring
  set V : Fin j → G.E := fun m => G.ψ (L.U m) with hV
  have hV1 : ∀ m, ‖V m‖ ≤ 1 := fun m => norm_embedding_le_one G (L.U m) (L.U_int m)
  have hVK : ∀ m, φ' (V m) = φ (V m) := fun m => (hKh _ (L.U_mem m)).symm
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map φ (G.taylor (V m) - C (V m)) with hf
  have hfi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f m) ∧ constantCoeff (f m) = 0 := by
    intro m
    refine ⟨fun I => ?_, ?_⟩
    · rw [hf, coeff_map, hφiso, map_sub]
      refine (norm_sub_le_max _ _).trans (max_le ((G.norm_coeff_taylor_le _ _).trans (hV1 m)) ?_)
      rw [coeff_C]; split_ifs
      · exact hV1 m
      · rw [norm_zero]; exact zero_le_one
    · rw [hf, constantCoeff_map, map_sub, constantCoeff_C, G.constantCoeff_taylor, sub_self, map_zero]
  have hlin : γ ≤ ‖jacobianAtOrigin f‖ := by
    have e : jacobianAtOrigin f = φ (jacobianAtOrigin fun m => G.taylor (G.ψ (L.U m))) := by
      rw [hf, jacobianAtOrigin_map, jacobianAtOrigin_sub_C]
    rw [e, hφiso]; exact L.big
  have hlin0 : jacobianAtOrigin f ≠ 0 := by
    intro h; rw [h, norm_zero] at hlin; linarith
  obtain ⟨-, hinj⟩ := hN j Q f hfi hlin0
  have hz'1 : ∀ m, ‖z' m‖ < 1 := fun m => (hz'c m).trans_lt hc'1
  have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (f m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (f m) := by
    intro m
    rw [evalTsum_zero, (hfi m).2]
    show Desingularization.NonarchimedeanAnalysis.evalTsum z' (map φ (G.taylor (V m) - C (V m))) = 0
    rw [map_sub, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz'1 (hasBoundedCoeffs_map_taylor G φ hφiso _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    have hs := (h''s (V m)).tsum_eq
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum z' (map φ (G.taylor (V m))) = φ'' (V m) := by
      rw [← hs, Desingularization.NonarchimedeanAnalysis.evalTsum]; congr 1
    rw [e2, ← heq, hVK, sub_self]
  have hz0 : z' = 0 := hinj z' 0
    (((pi_norm_le_iff_of_nonneg hc'0).2 hz'c).trans_lt (hc'γ.trans_le hlin))
    (by rw [norm_zero]; exact hγ0.trans_le hlin) hev
  have hφφ : φ' = φ := hUφ.1 φ' c' hc'1 hcl fun m => by
    have := congrFun hz0 m; rw [hz'] at this; exact sub_eq_zero.1 this
  intro y
  exact (RingHom.congr_fun hφφ y).symm

end Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement
