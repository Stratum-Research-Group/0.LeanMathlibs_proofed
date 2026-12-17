import Foliation.AllRanks.Local.Splitting.HenselianFixedField

universe u

namespace Foliation.AllRanks.Local.Splitting

section

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem nu_eq_of_norm_eq {a b : Ω} (h : ‖a‖ = ‖b‖) : addVal a = addVal b := by
  unfold addVal
  have : a = 0 ↔ b = 0 := by rw [← norm_eq_zero, h, norm_eq_zero]
  by_cases ha : a = 0
  · simp [ha, this.1 ha]
  · simp [ha, mt this.2 ha, h]

theorem nu_mul_eq_add (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  unfold addVal
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0 <;> simp [hb]
  by_cases hb : b = 0
  · subst hb; simp [ha]
  rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb), ← EReal.coe_add, neg_add]

theorem continuousExtensionMapsTo_eq_apply {g : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hg : g ∈ decompositionGroup K) (a : algClosureInCompletion K) {h' : Ω} (H : ContinuousExtensionMapsTo K g (a : Ω) h') :
    h' = ((g a : algClosureInCompletion K) : Ω) := by
  by_contra hne
  have hd : 0 < ‖h' - ((g a : algClosureInCompletion K) : Ω)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨b, h1, h2⟩ := H _ hd
  have h3 : ‖((g b : algClosureInCompletion K) : Ω) - ((g a : algClosureInCompletion K) : Ω)‖ = ‖(b : Ω) - (a : Ω)‖ := by
    have := norm_decompositionGroup_apply hg (b - a)
    rw [_root_.map_sub] at this
    simpa using this
  have h4 := IsUltrametricDist.norm_add_le_max (h' - ((g b : algClosureInCompletion K) : Ω)) (((g b : algClosureInCompletion K) : Ω) - ((g a : algClosureInCompletion K) : Ω))
  rw [sub_add_sub_cancel] at h4
  rw [h3] at h4
  have h1' : ‖(b : Ω) - (a : Ω)‖ < ‖h' - ((g a : algClosureInCompletion K) : Ω)‖ := by rwa [norm_sub_rev]
  exact lt_irrefl _ (lt_of_le_of_lt h4 (max_lt h2 h1'))

variable {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂)

theorem phiLtTau_approx (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) {Ξ : Type} [AddCommGroup Ξ] (deg : Fin A.ρ → Ξ)
    (D : Set Ω) (hD0 : (0 : Ω) ∈ D) {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) (hXD : ∀ j, X j ∈ closure D)
    (hXdeg : ∀ j, deg j ≠ 0 → X j = 0) :
    ∃ Z : Fin A.ρ → Ω, PhiLtTau F T₁ T₂ Z ∧ (∀ j, Z j ∈ D) ∧ (∀ j, deg j ≠ 0 → Z j = 0) := by
  classical
  obtain ⟨δ, hδ, hU⟩ := phiLtTau_open T₁ T₂ hStd hA hX
  have hap : ∀ j, ∃ a ∈ D, dist (X j) a < δ := fun j => Metric.mem_closure_iff.1 (hXD j) δ hδ
  choose a ha had using hap
  let Z : Fin A.ρ → Ω := fun j => if deg j = 0 then a j else 0
  refine ⟨Z, ?_, fun j => ?_, fun j hj => by simp [Z, hj]⟩
  · have := hU (Z - X) fun j => by
      by_cases hj : deg j = 0
      · simp only [Z, hj, if_true, Pi.sub_apply]
        rw [norm_sub_rev, ← dist_eq_norm]; exact had j
      · simp [Z, hj, hXdeg j hj, hδ]
    rwa [add_sub_cancel] at this
  · by_cases hj : deg j = 0
    · simp only [Z, hj, if_true]; exact ha j
    · simp only [Z, hj, if_false]; exact hD0

theorem phiLtTau_descent (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) (hN₁ : N₁.IsFlat) (hN₂ : N₂.IsFlat) (hT₁ : T₁.IsTurrittin F)
    (hT₂ : T₂.IsTurrittin F) {Ξ : Type} [AddCommGroup Ξ] (deg : Fin A.ρ → Ξ)
    (hG : ∀ σ ∈ decompositionGroup K, ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.algebroidMatrix = 1 ∧ ∀ h : Ω, ContinuousExtensionMapsTo K σ h (S.fieldAut h))
    {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) (hXa : ∀ j, X j ∈ algClosureInCompletion K) (hXdeg : ∀ j, deg j ≠ 0 → X j = 0) :
    ∃ V : Fin A.ρ → Ω, PhiLtTau F T₁ T₂ V ∧ (∀ j, V j ∈ henselizationField K) ∧ (∀ j, deg j ≠ 0 → V j = 0) := by
  classical
  have hS := hStd.1.2.2
  have : IsAlgClosed Ω := hS.isAlgClosed
  have : CharZero Ω := charZero_of_std hStd
  set E := henselizationSubfield K with hE
  have : CharZero E := RingHom.charZero (algebraMap E Ω)
  set K' : IntermediateField E Ω := IntermediateField.adjoin E (Set.range X) with hK'
  have : FiniteDimensional E K' := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨j, rfl⟩ := hx
    exact isIntegral_henselizationSubfield_of_mem_Ka (hXa j))
  obtain ⟨n, π, πs, hy, hn⟩ := LieAndTame.boundedTraceFrameExists Ω E isHenselianInside_henselizationSubfield
    (fun m hm => norm_natCast_eq_one_of_std hStd hm) K'
  let y : Fin A.ρ → K' := fun j => ⟨X j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

  have hemb : ∀ τ : K' →ₐ[E] Ω, A.anchorOrder X < tauSeminorm F T₁ T₂ (fun j => τ (y j)) := fun τ => by
    obtain ⟨g, hg, hg', hgτ⟩ := exists_decompositionGroup_restrictToFiniteExt_eq K' τ
    obtain ⟨S, hSs, hU, hGM⟩ := hG g hg
    have := anchorOrder_lt_tauSeminorm_symmetry_act T₁ T₂ hStd hA hN₁ hN₂ hT₁ hT₂ S hSs hX
    have e : S.actAlgebroid X = fun j => τ (y j) := by
      unfold AlgebroidSymmetry.actAlgebroid
      rw [hU, Matrix.vecMul_one]
      ext j
      rw [← hgτ, restrictToFiniteExt_apply]
      exact continuousExtensionMapsTo_eq_apply hg (inclFiniteExt K' (y j)) (hGM (X j))
    rwa [e] at this
  have hiso : ∀ (τ : K' →ₐ[E] Ω) (z : K'), ‖τ z‖ = ‖(z : Ω)‖ := fun τ z => isHenselianInside_henselizationSubfield K' inferInstance τ z
  have htr : ∀ z : K', ((Algebra.trace E K' z : E) : Ω) = ∑ τ : K' →ₐ[E] Ω, τ z := fun z =>
    by rw [← trace_eq_sum_embeddings Ω]; rfl
  let W : Fin n → Fin A.ρ → Ω := fun i =>
    ∑ τ : K' →ₐ[E] Ω, (((π i : K') : Ω) * τ (πs i)) • (fun j => τ (y j))
  have hWj : ∀ i j, W i j = ((π i : K') : Ω) * ((Algebra.trace E K' (πs i * y j) : E) : Ω) := fun i j => by
    simp only [W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, htr, Finset.mul_sum, _root_.map_mul, _root_.mul_assoc]
  have hsum : X = ∑ i, W i := by
    ext j
    rw [Finset.sum_apply]
    simp only [hWj]
    have := congrArg (fun z : K' => (z : Ω)) (hy (y j))
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul] at this
    exact this
  have hWt : ∀ i ∈ Finset.univ, A.anchorOrder X < tauSeminorm F T₁ T₂ (W i) := fun i _ =>
    lt_tauSeminorm_linear_finLinearCombination T₁ T₂ hStd hA _ _ _ (anchorOrder_ne_top_of_phiLtTau T₁ T₂ hX)
      (fun τ _ => by
        rw [nu_mul_eq_add, nu_eq_of_norm_eq (hiso τ (πs i))]
        exact hn i)
      (fun τ _ => hemb τ)
  obtain ⟨i, -, hWi⟩ := exists_phiLtTau_summand T₁ T₂ hStd Finset.univ W hX hsum hWt
  have hπ : ((π i : K') : Ω) ≠ 0 := by
    intro h0
    have hW0 : W i = 0 := by ext j; rw [hWj, h0, MulZeroClass.zero_mul]; rfl
    unfold PhiLtTau at hWi
    rw [hW0] at hWi
    have : A.anchorOrder 0 = ⊤ := by unfold AlgebroidData.anchorOrder; rw [anchor_zero]; exact phi_zero_eq_top
    rw [this] at hWi
    exact not_top_lt hWi
  let V : Fin A.ρ → Ω := fun j => ((Algebra.trace E K' (πs i * y j) : E) : Ω)
  have hWV : W i = ((π i : K') : Ω) • V := by ext j; rw [hWj]; rfl
  refine ⟨V, ?_, fun j => (Algebra.trace E K' (πs i * y j)).2, fun j hj => ?_⟩
  · have := phiLtTau_smul T₁ T₂ hStd hA (inv_ne_zero hπ) hWi
    rwa [hWV, smul_smul, inv_mul_cancel₀ hπ, one_smul] at this
  · have hy0 : y j = 0 := Subtype.ext (hXdeg j hj)
    simp only [V, hy0, MulZeroClass.mul_zero, _root_.map_zero]
    rfl

end

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_rational_degreeZero_phiLtTau (K : IntermediateField k Ω) (F : MonomialFrame K) : ExistsDegreeZeroPhiLtTau K F := by
  intro hStd A N₁ N₂ T₁ T₂ Ξ _ _ deg hA hN₁ hN₂ hT₁ hT₂ hdeg hG hch hex
  classical
  obtain ⟨X, -, hX⟩ := hex
  have hS := hStd.1.2.2

  have hX0 := phiLtTau_degreeZero_part T₁ T₂ hStd hA hN₁ hN₂ hT₁ hT₂ deg hdeg hch hX

  obtain ⟨Xa, hXa, hXaKa, hXadeg⟩ := phiLtTau_approx T₁ T₂ hStd hA deg (algClosureInCompletion K : Set Ω) (zero_mem _) hX0
    (fun j => hS.dense_relAlgClosure.closure_eq ▸ Set.mem_univ _) (fun j hj => by simp [hj])

  obtain ⟨V, hV, hVkh, hVdeg⟩ := phiLtTau_descent T₁ T₂ hStd hA hN₁ hN₂ hT₁ hT₂ deg hG hXa hXaKa hXadeg

  obtain ⟨Z, hZ, hZK, hZdeg⟩ := phiLtTau_approx T₁ T₂ hStd hA deg (K : Set Ω) (zero_mem K) hV
    (fun j => Kh_subset_completionIn K hStd.1 (hVkh j)) hVdeg
  exact ⟨Z, hZK, hZdeg, hZ⟩

end Foliation.AllRanks.Local.Splitting
