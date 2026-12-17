import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnitWeight
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylorExpansion a)) ∧ supNorm (c : series j P) = ‖(a : P)‖)

noncomputable def seriesTruncationFun (a : U.K') : U.O := (hT a).choose

lemma integersEmbedding_truncatedTaylor_eval (a : U.K') : U.jO (seriesTruncationFun U H hT a) = H (U.jO (U.taylorExpansion a)) := (hT a).choose_spec.1

noncomputable def seriesTruncation : U.K' →+* U.O where
  toFun := seriesTruncationFun U H hT
  map_one' := integersEmbedding_injective U (by rw [integersEmbedding_truncatedTaylor_eval]; simp)
  map_mul' a b := integersEmbedding_injective U (by rw [integersEmbedding_truncatedTaylor_eval, map_mul, map_mul, map_mul, map_mul, integersEmbedding_truncatedTaylor_eval, integersEmbedding_truncatedTaylor_eval])
  map_zero' := integersEmbedding_injective U (by rw [integersEmbedding_truncatedTaylor_eval]; simp)
  map_add' a b := integersEmbedding_injective U (by rw [integersEmbedding_truncatedTaylor_eval, map_add, map_add, map_add, map_add, integersEmbedding_truncatedTaylor_eval, integersEmbedding_truncatedTaylor_eval])

lemma integersEmbedding_truncatedTaylor (a : U.K') : U.jO (seriesTruncation U H hT a) = H (U.jO (U.taylorExpansion a)) := integersEmbedding_truncatedTaylor_eval U H hT a

lemma supNorm_truncatedTaylor (a : U.K') : supNorm ((seriesTruncation U H hT a : U.O) : series j P) = ‖(a : P)‖ :=
  (hT a).choose_spec.2

lemma perfectRing_perfectSubring {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ ∈ U.P₀, μ ^ p ^ N = x := by
  intro N
  induction N with
  | zero => exact ⟨x, hx, by simp⟩
  | succ N ih =>
    obtain ⟨μ, hμ, rfl⟩ := ih
    obtain ⟨ν, hν, rfl⟩ := U.scal.1 μ hμ
    exact ⟨ν, hν, by rw [← pow_mul, pow_succ']⟩

lemma perfectField {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ : U.K', μ ^ p ^ N = ⟨x, U.le₁ hx⟩ := by
  intro N
  obtain ⟨μ, hμ, e⟩ := perfectRing_perfectSubring U hx N
  exact ⟨⟨μ, U.le₁ hμ⟩, Subtype.ext (by simpa using e)⟩

lemma map_substMapField (a : U.K') : PowerSeries.map U.K'.subtype (substitutionFieldHom U B a) = B.ψ (fieldInclusion U a) := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_substMapField U B a n

lemma substMapField_of_perfectRing {x : P} (hx : x ∈ U.P₀) :
    substitutionFieldHom U B ⟨x, U.le₁ hx⟩ = PowerSeries.C ⟨x, U.le₁ hx⟩ := by
  have : CharP (PowerSeries P) p := charP_powerSeries_perfectSubring
  apply map_injective_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_substMapField, PowerSeries.map_C]
  have e := eq_of_perfectRing p (B.ψ.comp (fieldInclusion U)) (PowerSeries.C.comp U.K'.subtype)
    (fun y => by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, B.zero, fieldInclusion_coe])
    ⟨x, U.le₁ hx⟩ (perfectField U hx)
  simpa using e

variable {h : P ≃ₐ[k] P} {σ : Fin j → series j P}

lemma integersEmbedding_comp_algebraMap (hact : U.IsAction h H σ) (x : P) :
    H (U.jO (algebraMap P U.O x)) = U.jO (algebraMap P U.O (h x)) := by
  apply hact.2.2.2.2
  rw [coe_algebraMap_integers, coe_algebraMap_integers, MvPowerSeries.map_C, MvPowerSeries.subst_C]
  rfl

lemma truncatedTaylor_of_perfectRing (hact : U.IsAction h H σ) (a : U.K') (ha : U.taylorExpansion a = algebraMap P U.O a) :
    seriesTruncation U H hT a = algebraMap P U.O (h a) :=
  integersEmbedding_injective U (by rw [integersEmbedding_truncatedTaylor, ha, integersEmbedding_comp_algebraMap U H hact])

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylorExpansion a)) ∧ supNorm (c : series j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → series j P}

lemma rescale_C_apply {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]

lemma substMapField_eta (a : U.K') (ha : (a : P) ∈ η.fieldRange) : substitutionFieldHom U B a = PowerSeries.C a := by
  obtain ⟨g, hg⟩ := ha
  apply map_injective_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_substMapField, PowerSeries.map_C]
  have : fieldInclusion U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [fieldInclusion_coe]; exact hg.symm)
  rw [this, B.invariant]; exact congrArg PowerSeries.C hg

lemma truncatedTaylor_eta (hact : U.IsAction h H σ) (a : U.K') (ha : (a : P) ∈ η.fieldRange) :
    seriesTruncation U H hT a = U.taylorExpansion a := by
  obtain ⟨g, hg⟩ := ha
  have : fieldInclusion U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [fieldInclusion_coe]; exact hg.symm)
  apply integersEmbedding_injective U
  rw [integersEmbedding_truncatedTaylor, ← ringEmbedding_fieldInclusion, this, hact.2.1 g]

def fieldScalar : U.K' := ⟨B.lam, U.le₁ B.lam_mem.1⟩

lemma substMapField_beta_zero : substitutionFieldHom U B (B.β B.i₀) =
    PowerSeries.C (B.β B.i₀) - PowerSeries.C (fieldScalar U B) * PowerSeries.X := by
  apply map_injective_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_substMapField]
  have e : fieldInclusion U (B.β B.i₀) = ⟨η B.s, U.hL B.s⟩ - fieldInclusion U (fieldScalar U B) * B.b := by
    apply Subtype.ext
    show (B.β B.i₀ : P) = η B.s - B.lam * (B.b : P)
    linear_combination B.b_eq
  have hl : B.ψ (fieldInclusion U (fieldScalar U B)) = PowerSeries.C B.lam := by
    rw [← map_substMapField, fieldScalar, substMapField_of_perfectRing U B B.lam_mem.1, PowerSeries.map_C]; rfl
  rw [e, map_sub, map_mul, B.invariant, hl, B.b_mov]
  simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, Subfield.subtype_apply, fieldScalar]
  have hb : (B.β B.i₀ : P) = η B.s - B.lam * B.b := by linear_combination B.b_eq
  rw [hb, map_sub, map_mul]; ring

lemma truncatedTaylor_beta_zero (hact : U.IsAction h H σ)
    (hβ : H (U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    seriesTruncation U H hT (B.β B.i₀) = U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀) +
      algebraMap P U.O (h (B.β B.i₀)) := by
  apply integersEmbedding_injective U
  rw [integersEmbedding_truncatedTaylor, map_add, ← integersEmbedding_comp_algebraMap U H hact, ← hβ, ← map_add, ← map_add, sub_add_cancel]

theorem substMapIntegers_truncatedTaylor (hact : U.IsAction h H σ)
    (hβ : H (U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    (substitutionStalkHom U B).comp (seriesTruncation U H hT) =
      (PowerSeries.rescale (algebraMap P U.O (B.lam / h B.lam))).comp
        ((PowerSeries.map (seriesTruncation U H hT)).comp (substitutionFieldHom U B)) := by
  have := charP_powerSeries_integers U
  have hpt := fun a => RingHom.congr_fun (substMapIntegers_taylor U B) a
  simp only [RingHom.comp_apply] at hpt
  refine hom_ext_pullback p (R := U.O) B.β (fun y => B.pb y) _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_substMapIntegers, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_map,
      constantCoeff_substMapField]
  simp only [RingHom.comp_apply]
  by_cases hi : i = B.i₀
  · subst hi
    have hlt : U.taylorExpansion (fieldScalar U B) = algebraMap P U.O B.lam := taylor_of_perfectRing U _ (perfectField U B.lam_mem.1)
    have hl2 : seriesTruncation U H hT (fieldScalar U B) = algebraMap P U.O (h B.lam) := truncatedTaylor_of_perfectRing U H hT hact _ hlt
    have hhl : h B.lam ≠ 0 := by
      intro h0; apply B.lam_mem.2; rw [← map_zero h] at h0; exact h.injective h0
    have key : PowerSeries.C (algebraMap P U.O (h B.lam)) *
        PowerSeries.C (algebraMap P U.O (B.lam / h B.lam)) = PowerSeries.C (algebraMap P U.O B.lam) := by
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hhl]
    rw [truncatedTaylor_beta_zero U B H hT hact hβ, map_add, map_sub, hpt, substMapIntegers_algebraMap, substMapIntegers_algebraMap,
      substMapField_beta_zero]
    simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, rescale_C_apply,
      PowerSeries.rescale_X]
    rw [truncatedTaylor_beta_zero U B H hT hact hβ, hlt, hl2]
    simp only [map_sub, map_add]
    linear_combination PowerSeries.X * key
  · have hb := B.β_L i hi
    rw [truncatedTaylor_eta U H hT hact _ hb, hpt, substMapField_eta U B _ hb, PowerSeries.map_C, PowerSeries.map_C,
      rescale_C_apply, truncatedTaylor_eta U H hT hact _ hb]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
