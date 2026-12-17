import Desingularization.SemistableReduction.LevelSubgroups.HasseTaylorOnSeriesRing
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (B : FormalGaFlow U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)

noncomputable def transportedTaylorFun (a : U.K') : U.O := (hT a).choose

lemma seriesEmbedding_transportedTaylorFun (a : U.K') : U.jO (transportedTaylorFun U H hT a) = H (U.jO (U.taylor a)) := (hT a).choose_spec.1

noncomputable def transportedTaylor : U.K' →+* U.O where
  toFun := transportedTaylorFun U H hT
  map_one' := eq_of_seriesEmbedding_eq U (by rw [seriesEmbedding_transportedTaylorFun]; simp)
  map_mul' a b := eq_of_seriesEmbedding_eq U (by rw [seriesEmbedding_transportedTaylorFun, map_mul, map_mul, map_mul, map_mul, seriesEmbedding_transportedTaylorFun, seriesEmbedding_transportedTaylorFun])
  map_zero' := eq_of_seriesEmbedding_eq U (by rw [seriesEmbedding_transportedTaylorFun]; simp)
  map_add' a b := eq_of_seriesEmbedding_eq U (by rw [seriesEmbedding_transportedTaylorFun, map_add, map_add, map_add, map_add, seriesEmbedding_transportedTaylorFun, seriesEmbedding_transportedTaylorFun])

lemma seriesEmbedding_transportedTaylor (a : U.K') : U.jO (transportedTaylor U H hT a) = H (U.jO (U.taylor a)) := seriesEmbedding_transportedTaylorFun U H hT a

lemma supN_transportedTaylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((transportedTaylor U H hT a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ :=
  (hT a).choose_spec.2

lemma exists_pow_eq_of_mem_perfectField {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ ∈ U.P₀, μ ^ p ^ N = x := by
  intro N
  induction N with
  | zero => exact ⟨x, hx, by simp⟩
  | succ N ih =>
    obtain ⟨μ, hμ, rfl⟩ := ih
    obtain ⟨ν, hν, rfl⟩ := U.scal.1 μ hμ
    exact ⟨ν, hν, by rw [← pow_mul, pow_succ']⟩

lemma exists_coeffField_pow_eq_of_mem_perfectField {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ : U.K', μ ^ p ^ N = ⟨x, U.le₁ hx⟩ := by
  intro N
  obtain ⟨μ, hμ, e⟩ := exists_pow_eq_of_mem_perfectField U hx N
  exact ⟨⟨μ, U.le₁ hμ⟩, Subtype.ext (by simpa using e)⟩

lemma map_flowOnBaseField (a : U.K') : PowerSeries.map U.K'.subtype (flowOnBaseField U B a) = B.ψ (ofBaseFieldHom U a) := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_flowOnBaseField U B a n

lemma flowOnBaseField_of_mem_perfectField {x : P} (hx : x ∈ U.P₀) :
    flowOnBaseField U B ⟨x, U.le₁ hx⟩ = PowerSeries.C ⟨x, U.le₁ hx⟩ := by
  have : CharP (PowerSeries P) p := charP_powerSeries
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowOnBaseField, PowerSeries.map_C]
  have e := apply_eq_of_constantCoeff_eq_of_forall_exists_pow_eq p (B.ψ.comp (ofBaseFieldHom U)) (PowerSeries.C.comp U.K'.subtype)
    (fun y => by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, B.zero, coe_ofBaseFieldHom])
    ⟨x, U.le₁ hx⟩ (exists_coeffField_pow_eq_of_mem_perfectField U hx)
  simpa using e

variable {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma map_seriesEmbedding_algebraMap_of_isInducedAction (hact : U.IsInducedAction h H σ) (x : P) :
    H (U.jO (algebraMap P U.O x)) = U.jO (algebraMap P U.O (h x)) := by
  apply hact.2.2.2.2
  rw [coe_algebraMap_boundedSeries, coe_algebraMap_boundedSeries, MvPowerSeries.map_C, MvPowerSeries.subst_C]
  rfl

lemma transportedTaylor_of_taylor_eq_algebraMap (hact : U.IsInducedAction h H σ) (a : U.K') (ha : U.taylor a = algebraMap P U.O a) :
    transportedTaylor U H hT a = algebraMap P U.O (h a) :=
  eq_of_seriesEmbedding_eq U (by rw [seriesEmbedding_transportedTaylor, ha, map_seriesEmbedding_algebraMap_of_isInducedAction U H hact])

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (B : FormalGaFlow U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma rescale_C {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]

lemma flowOnBaseField_of_mem_fieldRange (a : U.K') (ha : (a : P) ∈ η.fieldRange) : flowOnBaseField U B a = PowerSeries.C a := by
  obtain ⟨g, hg⟩ := ha
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowOnBaseField, PowerSeries.map_C]
  have : ofBaseFieldHom U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_ofBaseFieldHom]; exact hg.symm)
  rw [this, B.flow_embedding]; exact congrArg PowerSeries.C hg

lemma transportedTaylor_of_mem_fieldRange (hact : U.IsInducedAction h H σ) (a : U.K') (ha : (a : P) ∈ η.fieldRange) :
    transportedTaylor U H hT a = U.taylor a := by
  obtain ⟨g, hg⟩ := ha
  have : ofBaseFieldHom U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_ofBaseFieldHom]; exact hg.symm)
  apply eq_of_seriesEmbedding_eq U
  rw [seriesEmbedding_transportedTaylor, ← affinoidEmbedding_ofBaseFieldHom, this, hact.2.1 g]

def lambdaInBaseField : U.K' := ⟨B.lam, U.le₁ B.lam_mem.1⟩

lemma flowOnBaseField_pBasis_axisIndex : flowOnBaseField U B (B.β B.i₀) =
    PowerSeries.C (B.β B.i₀) - PowerSeries.C (lambdaInBaseField U B) * PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowOnBaseField]
  have e : ofBaseFieldHom U (B.β B.i₀) = ⟨η B.s, U.hL B.s⟩ - ofBaseFieldHom U (lambdaInBaseField U B) * B.b := by
    apply Subtype.ext
    show (B.β B.i₀ : P) = η B.s - B.lam * (B.b : P)
    linear_combination B.b_eq
  have hl : B.ψ (ofBaseFieldHom U (lambdaInBaseField U B)) = PowerSeries.C B.lam := by
    rw [← map_flowOnBaseField, lambdaInBaseField, flowOnBaseField_of_mem_perfectField U B B.lam_mem.1, PowerSeries.map_C]; rfl
  rw [e, map_sub, map_mul, B.flow_embedding, hl, B.b_mov]
  simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, Subfield.subtype_apply, lambdaInBaseField]
  have hb : (B.β B.i₀ : P) = η B.s - B.lam * B.b := by linear_combination B.b_eq
  rw [hb, map_sub, map_mul]; ring

lemma transportedTaylor_pBasis_axisIndex (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    transportedTaylor U H hT (B.β B.i₀) = U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀) +
      algebraMap P U.O (h (B.β B.i₀)) := by
  apply eq_of_seriesEmbedding_eq U
  rw [seriesEmbedding_transportedTaylor, map_add, ← map_seriesEmbedding_algebraMap_of_isInducedAction U H hact, ← hβ, ← map_add, ← map_add, sub_add_cancel]

theorem hasseTaylorOnSeriesRing_comp_transportedTaylor (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    (hasseTaylorOnSeriesRing U B).comp (transportedTaylor U H hT) =
      (PowerSeries.rescale (algebraMap P U.O (B.lam / h B.lam))).comp
        ((PowerSeries.map (transportedTaylor U H hT)).comp (flowOnBaseField U B)) := by
  have := charP_powerSeries_boundedSeries U
  have hpt := fun a => RingHom.congr_fun (hasseTaylorOnSeriesRing_comp_taylor U B) a
  simp only [RingHom.comp_apply] at hpt
  refine ringHom_ext_of_constantCoeff_eq_of_pBasis p (R := U.O) B.β (fun y => B.pb y) _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_hasseTaylorOnSeriesRing, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_map,
      coeff_zero_flowOnBaseField]
  simp only [RingHom.comp_apply]
  by_cases hi : i = B.i₀
  · subst hi
    have hlt : U.taylor (lambdaInBaseField U B) = algebraMap P U.O B.lam := taylor_eq_algebraMap_of_forall_exists_pow_eq U _ (exists_coeffField_pow_eq_of_mem_perfectField U B.lam_mem.1)
    have hl2 : transportedTaylor U H hT (lambdaInBaseField U B) = algebraMap P U.O (h B.lam) := transportedTaylor_of_taylor_eq_algebraMap U H hT hact _ hlt
    have hhl : h B.lam ≠ 0 := by
      intro h0; apply B.lam_mem.2; rw [← map_zero h] at h0; exact h.injective h0
    have key : PowerSeries.C (algebraMap P U.O (h B.lam)) *
        PowerSeries.C (algebraMap P U.O (B.lam / h B.lam)) = PowerSeries.C (algebraMap P U.O B.lam) := by
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hhl]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, map_add, map_sub, hpt, hasseTaylorOnSeriesRing_algebraMap, hasseTaylorOnSeriesRing_algebraMap,
      flowOnBaseField_pBasis_axisIndex]
    simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, rescale_C,
      PowerSeries.rescale_X]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, hlt, hl2]
    simp only [map_sub, map_add]
    linear_combination PowerSeries.X * key
  · have hb := B.β_L i hi
    rw [transportedTaylor_of_mem_fieldRange U H hT hact _ hb, hpt, flowOnBaseField_of_mem_fieldRange U B _ hb, PowerSeries.map_C, PowerSeries.map_C,
      rescale_C, transportedTaylor_of_mem_fieldRange U H hT hact _ hb]

end

end Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
