import Desingularization.SemistableReduction.TaylorPolydiscs.SubfieldExpansion
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

lemma witnessGap_constants_spec {c C₀ t₀ : ℝ} (hc : 1 < c) (hC₀ : 0 < C₀) (ht₀ : 0 < t₀) (N : ℝ) (hN0 : 0 ≤ N) :
    let c₂ := min (Real.sqrt c) ((1 + Real.exp t₀) / 2)
    let δ := Real.log c₂ / (2 * C₀ * (N + 1))
    1 < c₂ ∧ c₂ < Real.exp t₀ ∧ c₂ * c₂ ≤ c ∧ c₂ ≤ c ∧ 0 < δ ∧ C₀ * (N * δ) < Real.log c₂ := by
  intro c₂ δ
  have hE1 : 1 < Real.exp t₀ := by simpa using Real.exp_lt_exp.mpr ht₀
  have hs : 1 < Real.sqrt c := by rw [Real.lt_sqrt zero_le_one]; simpa using hc
  have hc₂1 : 1 < c₂ := lt_min hs (by linarith)
  have hc₂t : c₂ < Real.exp t₀ := (min_le_right _ _).trans_lt (by linarith)
  have hc₂sq : c₂ * c₂ ≤ c := by
    have h1 : c₂ ≤ Real.sqrt c := min_le_left _ _
    calc c₂ * c₂ ≤ Real.sqrt c * Real.sqrt c := mul_self_le_mul_self (by linarith) h1
      _ = c := Real.mul_self_sqrt (by linarith)
  have hlog : 0 < Real.log c₂ := Real.log_pos hc₂1
  have hδ0 : 0 < δ := by positivity
  refine ⟨hc₂1, hc₂t, hc₂sq, by nlinarith, hδ0, ?_⟩
  have e : C₀ * (N * δ) = N * Real.log c₂ / (2 * (N + 1)) := by
    simp only [δ]; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

lemma norm_psi_algebraMap {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (c : P) :
    ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O c : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := rfl
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem existsWitnessGap_of_graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} (hPF : GraphPointsFiniteSeparated k p) (hD : AlmostOrthonormalPBasisOverGaussPoint k p) :
    ExistsWitnessGap k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc m₀ r M b c hF hW hc hS
  obtain ⟨a, C₀, t₀, hC₀, ht₀, hWin⟩ := hW
  obtain ⟨hc₂1, hc₂t, hc₂sq, hc₂c, hδ0, hCμ⟩ :=
    witnessGap_constants_spec hc hC₀ ht₀ ((j * p ^ a : ℕ) : ℝ) (Nat.cast_nonneg _)
  set c₂ : ℝ := min (Real.sqrt c) ((1 + Real.exp t₀) / 2) with hc₂def
  set δ : ℝ := Real.log c₂ / (2 * C₀ * (((j * p ^ a : ℕ) : ℝ) + 1)) with hδ
  set μ : ℝ := ((j * p ^ a : ℕ) : ℝ) * δ with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
  refine ⟨Real.exp (C₀ * μ), c₂, Real.exp (-δ), Real.one_le_exp (mul_nonneg hC₀.le hμ0), ?_, hc₂c, ?_, ?_⟩
  · calc Real.exp (C₀ * μ) < Real.exp (Real.log c₂) := Real.exp_lt_exp.mpr hCμ
      _ = c₂ := Real.exp_log (by linarith)
  · calc Real.exp (-δ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  intro Kh γ l Lv hKh hcP hβ hl₀ hl hlγ hγ hγ1 z R hwit
  obtain ⟨e₁, e₂, T₁, T₂, hP₁, hP₂, hb, hdl⟩ := hwit
  obtain ⟨ρ, s₀, hρ, hs₀, hpt⟩ := hPF j P G β hHomogeneousPolydisc Kh γ l Lv hKh hcP hβ hl hlγ hγ hγ1
  have hxl : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl.le).mpr fun m => (R.gauss.1 m).le
  have hpt₁ := (hpt R.H R.ι₁ R.x R.iso.1 hxl).1
  have hpt₂ := (hpt R.H R.ι₂ R.x R.iso.2 hxl).1
  have hD' := hD j P G β hHomogeneousPolydisc Kh γ l Lv hKh hcP hβ hl hlγ hγ hγ1 z R
  let H₀ : Subfield R.H := (R.baseSubfield ⊔ Subfield.closure (Set.range R.x)).topologicalClosure
  have hH₀eq : (H₀ : Set R.H) =
      closure ((R.baseSubfield ⊔ Subfield.closure (Set.range R.x) : Subfield R.H) : Set R.H) := rfl
  have hH₀c : IsClosed (H₀ : Set R.H) := Subfield.isClosed_topologicalClosure _
  have hOm : ∀ y ∈ R.baseSubfield, y ∈ H₀ := fun y hy =>
    Subfield.le_topologicalClosure _ ((le_sup_left : R.baseSubfield ≤ R.baseSubfield ⊔ Subfield.closure (Set.range R.x)) hy)
  have hxH₀ : ∀ m, R.x m ∈ H₀ := fun m => Subfield.le_topologicalClosure _
    ((le_sup_right : Subfield.closure (Set.range R.x) ≤ R.baseSubfield ⊔ Subfield.closure (Set.range R.x))
      (Subfield.subset_closure ⟨m, rfl⟩))
  have hι₁ : ∀ a, R.ι₁ a ∈ H₀ := fun a => hOm _ (R.mem a).1
  have hι₂ : ∀ a, R.ι₂ a ∈ H₀ := fun a => hOm _ (R.mem a).2
  have hnt : ∃ y ∈ H₀, y ≠ 0 ∧ ‖y‖ ≠ 1 := by
    obtain ⟨c', hc'⟩ := hHomogeneousPolydisc.big.onto 2 (by norm_num)
    have hn : ‖R.ι₁ (G.ψ (algebraMap P G.O c'))‖ = 2 := by
      rw [R.iso.1, norm_psi_algebraMap, hc']
    refine ⟨_, hι₁ (G.ψ (algebraMap P G.O c')), fun h0 => ?_, by rw [hn]; norm_num⟩
    rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨hsep₁, hcl₁, hT₁, hbas₁⟩ :=
    hD' H₀ (H₀ ⊔ Subfield.closure (Set.range e₁)) R.ι₁ e₁ T₁ (Or.inl rfl) hP₁ hH₀eq rfl
  obtain ⟨hsep₂, hcl₂, hT₂, -⟩ :=
    hD' H₀ (H₀ ⊔ Subfield.closure (Set.range e₂)) R.ι₂ e₂ T₂ (Or.inr rfl) hP₂ hH₀eq rfl
  have h12 : ∀ m, e₁ m ∈ H₀ ⊔ Subfield.closure (Set.range e₂) :=
    graphPoint_coord_mem_of_distLe Lv hF hS hρ hc₂sq H₀ _ le_sup_left hcl₂ hH₀c hnt R.ι₁ hι₁ R.x hxH₀
      (fun e T h => ⟨(hpt₁ e T h).2.1, (hpt₁ e T h).2.2.1, (hpt₁ e T h).2.2.2.1, (hpt₁ e T h).2.2.2.2.1⟩)
      e₁ T₁ hP₁ hsep₁ hT₁ T₂ hT₂ hb hdl
  have h21 : ∀ m, e₂ m ∈ H₀ ⊔ Subfield.closure (Set.range e₁) :=
    graphPoint_coord_mem_of_distLe Lv hF hS hρ hc₂sq H₀ _ le_sup_left hcl₁ hH₀c hnt R.ι₂ hι₂ R.x hxH₀
      (fun e T h => ⟨(hpt₂ e T h).2.1, (hpt₂ e T h).2.2.1, (hpt₂ e T h).2.2.2.1, (hpt₂ e T h).2.2.2.2.1⟩)
      e₂ T₂ hP₂ hsep₂ hT₂ T₁ hT₁ (fun s => (hb s).symm) (transitionBound_symm hdl)
  have hEq : H₀ ⊔ Subfield.closure (Set.range e₁) = H₀ ⊔ Subfield.closure (Set.range e₂) :=
    le_antisymm
      (sup_le le_sup_left (Subfield.closure_le.mpr (by rintro _ ⟨m, rfl⟩; exact h12 m)))
      (sup_le le_sup_left (Subfield.closure_le.mpr (by rintro _ ⟨m, rfl⟩; exact h21 m)))
  set Hf := H₀ ⊔ Subfield.closure (Set.range e₁) with hHf
  obtain ⟨-, -, hT₂f, hbas₂f⟩ := hD' H₀ Hf R.ι₂ e₂ T₂ (Or.inr rfl) hP₂ hH₀eq hEq
  have : CompleteSpace Hf := hcl₁.completeSpace_coe
  let T₁' : G.E →+* Hf := T₁.codRestrict Hf hT₁
  let T₂' : G.E →+* Hf := T₂.codRestrict Hf hT₂f
  have hsub : ∀ y : Hf, ‖Hf.subtype y‖ = ‖y‖ := fun y => rfl
  have hc1 : Hf.subtype.comp T₁' = T₁ := RingHom.ext fun _ => rfl
  have hc2 : Hf.subtype.comp T₂' = T₂ := RingHom.ext fun _ => rfl
  have hdl' : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁' T₂' c₂ := distLe_of_distLe_comp_isometry Hf.subtype hsub T₁' T₂' (by rw [hc1, hc2]; exact hdl)
  have hν : 0 < Real.exp (-δ) := Real.exp_pos _
  have hexp : (Real.exp (-δ))⁻¹ ^ (j * p ^ a) = Real.exp μ := by
    rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
  have hbW : ∀ T ∈ ({T₁', T₂'} : Set (G.E →+* Hf)), ∀ x : Hf, ∃! zz : (Fin j → Fin (p ^ a)) → Hf,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * zz I ^ p ^ a ∧
        ∀ I, ‖zz I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖ := by
    intro T hT x
    rcases hT with rfl | hT
    · have := hbas₁ (Real.exp (-δ)) a hν hl₀
      rw [hexp] at this
      exact existsUnique_expansion_in_subfield Hf (fun m => T₁ (G.ψ (G.u m))) (fun m => hT₁ _) _ this x
    · rw [Set.mem_singleton_iff] at hT; subst hT
      have := hbas₂f (Real.exp (-δ)) a hν hl₀
      rw [hexp] at this
      exact existsUnique_expansion_in_subfield Hf (fun m => T₂ (G.ψ (G.u m))) (fun m => hT₂f _) _ this x
  have hag : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁' T₂' := by
    refine ⟨fun y => ⟨(hpt₁ e₁ T₁ hP₁).2.1 y, (hpt₂ e₂ T₂ hP₂).2.1 y⟩, fun c' => Subtype.ext ?_,
      fun m => Subtype.ext ?_⟩
    · show T₁ _ = T₂ _
      rw [(hpt₁ e₁ T₁ hP₁).2.2.2.1, (hpt₂ e₂ T₂ hP₂).2.2.2.1]; exact R.agree _ (hcP c')
    · show T₁ _ = T₂ _
      rw [(hpt₁ e₁ T₁ hP₁).2.2.2.2.1, (hpt₂ e₂ T₂ hP₂).2.2.2.2.1]
      congr 1; ext I; rw [coeff_map, coeff_map]; exact R.agree _ (Lv.tn_mem m I)
  have hwin := hWin Hf T₁' T₂' μ hag (fun s => Subtype.ext (hb s)) hμ0 hbW c₂ hc₂t hdl'
  have hfin := distLe_comp_isometry Hf.subtype hsub T₁' T₂' hwin
  rw [hc1, hc2] at hfin
  exact ⟨e₁, e₂, T₁, T₂, hP₁, hP₂, hb, hfin⟩

end Desingularization.SemistableReduction.UniversalPolydiscs
