import Desingularization.LogResolution.AdditivePolynomials.HasseTaylorSubring
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)

noncomputable def transportedTaylorFun (a : U.K') : U.O := (hT a).choose

lemma ofBoundedSeries_transportedTaylorFun (a : U.K') : U.jO (transportedTaylorFun U H hT a) = H (U.jO (U.taylor a)) := (hT a).choose_spec.1

noncomputable def transportedTaylor : U.K' →+* U.O where
  toFun := transportedTaylorFun U H hT
  map_one' := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun]; simp)
  map_mul' a b := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun, map_mul, map_mul, map_mul, map_mul, ofBoundedSeries_transportedTaylorFun, ofBoundedSeries_transportedTaylorFun])
  map_zero' := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun]; simp)
  map_add' a b := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun, map_add, map_add, map_add, map_add, ofBoundedSeries_transportedTaylorFun, ofBoundedSeries_transportedTaylorFun])

lemma ofBoundedSeries_transportedTaylor (a : U.K') : U.jO (transportedTaylor U H hT a) = H (U.jO (U.taylor a)) := ofBoundedSeries_transportedTaylorFun U H hT a

lemma supNorm_transportedTaylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((transportedTaylor U H hT a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ :=
  (hT a).choose_spec.2

lemma exists_mem_perfectSubfield_pow_eq {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ ∈ U.P₀, μ ^ p ^ N = x := by
  intro N
  induction N with
  | zero => exact ⟨x, hx, by simp⟩
  | succ N ih =>
    obtain ⟨μ, hμ, rfl⟩ := ih
    obtain ⟨ν, hν, rfl⟩ := U.scal.1 μ hμ
    exact ⟨ν, hν, by rw [← pow_mul, pow_succ']⟩

lemma exists_coeffField_pow_eq_of_mem_perfectSubfield {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ : U.K', μ ^ p ^ N = ⟨x, U.le₁ hx⟩ := by
  intro N
  obtain ⟨μ, hμ, e⟩ := exists_mem_perfectSubfield_pow_eq U hx N
  exact ⟨⟨μ, U.le₁ hμ⟩, Subtype.ext (by simpa using e)⟩

lemma map_flowSubfield (a : U.K') : PowerSeries.map U.K'.subtype (flowSubfield U B a) = B.ψ (subfieldToAffinoid U a) := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_flowSubfield U B a n

lemma flowSubfield_of_mem_perfectSubfield {x : P} (hx : x ∈ U.P₀) :
    flowSubfield U B ⟨x, U.le₁ hx⟩ = PowerSeries.C ⟨x, U.le₁ hx⟩ := by
  have : CharP (PowerSeries P) p := charP_powerSeries
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield, PowerSeries.map_C]
  have e := apply_eq_apply_of_forall_exists_pow_eq p (B.ψ.comp (subfieldToAffinoid U)) (PowerSeries.C.comp U.K'.subtype)
    (fun y => by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, B.zero, coe_subfieldToAffinoid])
    ⟨x, U.le₁ hx⟩ (exists_coeffField_pow_eq_of_mem_perfectSubfield U hx)
  simpa using e

variable {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma apply_ofBoundedSeries_algebraMap (hact : U.IsInducedAction h H σ) (x : P) :
    H (U.jO (algebraMap P U.O x)) = U.jO (algebraMap P U.O (h x)) := by
  apply hact.2.2.2.2
  rw [coe_algebraMap_boundedSeries, coe_algebraMap_boundedSeries, MvPowerSeries.map_C, MvPowerSeries.subst_C]
  rfl

lemma transportedTaylor_eq_algebraMap_of_taylor_eq (hact : U.IsInducedAction h H σ) (a : U.K') (ha : U.taylor a = algebraMap P U.O a) :
    transportedTaylor U H hT a = algebraMap P U.O (h a) :=
  eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylor, ha, apply_ofBoundedSeries_algebraMap U H hact])

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma rescale_C_eq {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]

lemma flowSubfield_of_mem_fieldRange (a : U.K') (ha : (a : P) ∈ η.fieldRange) : flowSubfield U B a = PowerSeries.C a := by
  obtain ⟨g, hg⟩ := ha
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield, PowerSeries.map_C]
  have : subfieldToAffinoid U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_subfieldToAffinoid]; exact hg.symm)
  rw [this, B.flow_embedding]; exact congrArg PowerSeries.C hg

lemma transportedTaylor_of_mem_fieldRange (hact : U.IsInducedAction h H σ) (a : U.K') (ha : (a : P) ∈ η.fieldRange) :
    transportedTaylor U H hT a = U.taylor a := by
  obtain ⟨g, hg⟩ := ha
  have : subfieldToAffinoid U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_subfieldToAffinoid]; exact hg.symm)
  apply eq_of_ofBoundedSeries_eq U
  rw [ofBoundedSeries_transportedTaylor, ← ofAdjoinRange_subfieldToAffinoid, this, hact.2.1 g]

def lambdaSubfield : U.K' := ⟨B.lam, U.le₁ B.lam_mem.1⟩

lemma flowSubfield_pBasis_axisIndex : flowSubfield U B (B.β B.i₀) =
    PowerSeries.C (B.β B.i₀) - PowerSeries.C (lambdaSubfield U B) * PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield]
  have e : subfieldToAffinoid U (B.β B.i₀) = ⟨η B.s, U.hL B.s⟩ - subfieldToAffinoid U (lambdaSubfield U B) * B.b := by
    apply Subtype.ext
    show (B.β B.i₀ : P) = η B.s - B.lam * (B.b : P)
    linear_combination B.b_eq
  have hl : B.ψ (subfieldToAffinoid U (lambdaSubfield U B)) = PowerSeries.C B.lam := by
    rw [← map_flowSubfield, lambdaSubfield, flowSubfield_of_mem_perfectSubfield U B B.lam_mem.1, PowerSeries.map_C]; rfl
  rw [e, map_sub, map_mul, B.flow_embedding, hl, B.b_mov]
  simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, Subfield.subtype_apply, lambdaSubfield]
  have hb : (B.β B.i₀ : P) = η B.s - B.lam * B.b := by linear_combination B.b_eq
  rw [hb, map_sub, map_mul]; ring

lemma transportedTaylor_pBasis_axisIndex (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    transportedTaylor U H hT (B.β B.i₀) = U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀) +
      algebraMap P U.O (h (B.β B.i₀)) := by
  apply eq_of_ofBoundedSeries_eq U
  rw [ofBoundedSeries_transportedTaylor, map_add, ← apply_ofBoundedSeries_algebraMap U H hact, ← hβ, ← map_add, ← map_add, sub_add_cancel]

theorem hasseTaylorSubring_comp_transportedTaylor (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    (hasseTaylorSubring U B).comp (transportedTaylor U H hT) =
      (PowerSeries.rescale (algebraMap P U.O (B.lam / h B.lam))).comp
        ((PowerSeries.map (transportedTaylor U H hT)).comp (flowSubfield U B)) := by
  have := charP_powerSeries_boundedSeries U
  have hpt := fun a => RingHom.congr_fun (hasseTaylorSubring_comp_taylor U B) a
  simp only [RingHom.comp_apply] at hpt
  refine ringHom_ext_of_pBasis p (R := U.O) B.β (fun y => B.pb y) _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_hasseTaylorSubring, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_map,
      coeff_zero_flowSubfield]
  simp only [RingHom.comp_apply]
  by_cases hi : i = B.i₀
  · subst hi
    have hlt : U.taylor (lambdaSubfield U B) = algebraMap P U.O B.lam := taylor_eq_algebraMap_of_exists_pow_eq U _ (exists_coeffField_pow_eq_of_mem_perfectSubfield U B.lam_mem.1)
    have hl2 : transportedTaylor U H hT (lambdaSubfield U B) = algebraMap P U.O (h B.lam) := transportedTaylor_eq_algebraMap_of_taylor_eq U H hT hact _ hlt
    have hhl : h B.lam ≠ 0 := by
      intro h0; apply B.lam_mem.2; rw [← map_zero h] at h0; exact h.injective h0
    have key : PowerSeries.C (algebraMap P U.O (h B.lam)) *
        PowerSeries.C (algebraMap P U.O (B.lam / h B.lam)) = PowerSeries.C (algebraMap P U.O B.lam) := by
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hhl]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, map_add, map_sub, hpt, hasseTaylorSubring_algebraMap, hasseTaylorSubring_algebraMap,
      flowSubfield_pBasis_axisIndex]
    simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, rescale_C_eq,
      PowerSeries.rescale_X]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, hlt, hl2]
    simp only [map_sub, map_add]
    linear_combination PowerSeries.X * key
  · have hb := B.β_L i hi
    rw [transportedTaylor_of_mem_fieldRange U H hT hact _ hb, hpt, flowSubfield_of_mem_fieldRange U B _ hb, PowerSeries.map_C, PowerSeries.map_C,
      rescale_C_eq, transportedTaylor_of_mem_fieldRange U H hT hact _ hb]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
