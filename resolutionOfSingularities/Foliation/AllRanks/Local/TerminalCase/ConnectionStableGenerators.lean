import Foliation.AllRanks.Local.TerminalCase.DerivationApproximation
import Foliation.AllRanks.Local.Statement.ValuativeDerivations

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix Local.Statement Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem matrix_inv_map_of_isUnit_det {L : Type*} [Field L] {n : Type} [Fintype n] [DecidableEq n] (f : L →+* Ω)
    (A : Matrix n n L) (hA : IsUnit (A.map f).det) : (A⁻¹).map f = (A.map f)⁻¹ := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have : (A.map f).det = f A.det := by rw [RingHom.map_det]; rfl
    rw [this, h0, _root_.map_zero] at hA
    exact not_isUnit_zero hA
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have h2 : (A⁻¹).map f * A.map f = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
  exact (Matrix.inv_eq_left_inv h2).symm

theorem phi_zero_derivation_nonneg : (0 : EReal) ≤ derivationOrder (0 : Derivation k Ω Ω) := by
  refine le_iInf fun h => le_iInf fun hh => ?_
  simp only [Derivation.zero_apply]
  have : addVal (0 : Ω) = ⊤ := by simp [addVal]
  rw [this]
  have hne : addVal h ≠ ⊤ := by simp [addVal, hh]
  rw [EReal.top_sub hne]; exact le_top

theorem exists_pos_mem_divisibleValueGroup {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) : ∃ μ : ℝ, μ ∈ divisibleValueGroup K ∧ 0 < μ := by
  obtain ⟨a0, ha0K, ha00, ha01⟩ := hstd.1.2.2.exists_norm_ne_one
  have hv : addValReal a0 ≠ 0 := by
    unfold addValReal
    have : Real.log ‖a0‖ ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr ha00) ha01
    intro h; apply this; linarith
  have hmem : addValReal a0 ∈ divisibleValueGroup K := Submodule.subset_span ⟨a0, ⟨ha0K, ha00⟩, rfl⟩
  refine ⟨|addValReal a0|, ?_, abs_pos.mpr hv⟩
  rcases abs_choice (addValReal a0) with h | h <;> rw [h]
  · exact hmem
  · exact neg_mem hmem

theorem norm_xpow_eq_exp_neg {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h := hF.addValReal_valuePow γ hγ
  unfold addValReal at h
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr (hF.valuePow_ne_zero γ hγ)
  rw [← Real.exp_log hpos]; congr 1; linarith

theorem exists_rescaledDerivationData {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) {ρ : ℕ} (gam : Fin ρ → ℝ)
    (D0 : Fin ρ → Derivation k Ω Ω) (hg : ∀ i, gam i ∈ divisibleValueGroup K) (hD : ∀ i, D0 i ∈ Curves.Local.Derivations.boundedDerivations k Ω)
    (hG : ∀ i, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 i h) (D0 i h'))
    (hphi : ∀ i, 0 ≤ derivationOrder (F.valuePow (gam i) • D0 i)) :
    ∃ (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω), RescaledDerivationData F ρ gam D0 abar bbar := by
  have hF := hstd.2
  have hn : ∀ i h, ‖F.valuePow (gam i) * D0 i h‖ ≤ ‖h‖ := fun i h => by
    have := norm_derivation_apply_le_self_of_phi_nonneg (hphi i) h
    simpa [Derivation.smul_apply] using this
  have ha : ∀ i l, ∃ cb ∈ residueCoordAlgClosure F, ‖F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - cb‖ < 1 := by
    intro i l
    refine hL1.2.1 _ ?_
    rw [norm_div]
    exact div_le_one_of_le₀ (hn i _) (norm_nonneg _)
  have hb : ∀ i l, ∃ cb ∈ residueCoordAlgClosure F, ‖F.valuePow (gam i) * D0 i (F.residueCoord l) - cb‖ < 1 := by
    intro i l
    exact hL1.2.1 _ ((hn i _).trans (hF.norm_residueCoord_le_one l))
  choose abar habar using ha
  choose bbar hbbar using hb
  exact ⟨abar, bbar, ⟨hg, hD, hG, hphi, fun i l => ⟨(habar i l).1, (habar i l).2⟩,
    fun i l => ⟨(hbbar i l).1, (hbbar i l).2⟩⟩⟩

theorem exists_connectionStable_generators_of_approximation {L : IntermediateField k Ω} (hLKa : L ≤ algClosureInCompletion K) (R' : Subring L) [IsNoetherianRing R']
    (hRO : ∀ x ∈ R', ‖((x : L) : Ω)‖ ≤ 1) {q ρ a N : ℕ} {ω : L} {Dfl : Fin ρ → Derivation k L L}
    {Bfl S U : Fin ρ → Matrix (Fin q) (Fin q) L} {cfl : Fin ρ → Fin ρ → Fin ρ → L}
    {V : Fin ρ → Fin ρ → Derivation k L L} {Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L}
    (H : AlmostFlatConnectionData a N R' ω Dfl Bfl S U cfl V Em) (δ : Fin ρ → Derivation k Ω Ω) (hδn : ∀ j h, ‖δ j h‖ ≤ ‖h‖)
    (B : Fin ρ → Matrix (Fin q) (Fin q) Ω) {η : ℝ} (hη : 0 ≤ η)
    (happ : ∀ j (y : L), ‖δ j y - ((Dfl j y : L) : Ω)‖ ≤ η * ‖(y : Ω)‖)
    (hBapp : ∀ j s t, ‖B j s t - ((Bfl j s t : L) : Ω)‖ ≤ η)
    (hsmall : η * (‖(ω : Ω)‖⁻¹) ^ (2 * a * ρ) ≤ 1) :
    ∃ Gen0 : Finset (Fin q → Ω), (∀ w ∈ Gen0, ∀ t, w t ∈ algClosureInCompletion K) ∧
      (∀ l, (Pi.single l 1 : Fin q → Ω) ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω))) ∧
      ∀ j, ∀ v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)),
        connectionApply (δ j) (B j) v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)) := by
  classical
  obtain ⟨MM, hfg, hM0, hMb, hMst⟩ := H.exists_fg_connection_stable_submodule
  obtain ⟨s, hsfin, hsspan⟩ := Submodule.fg_def.mp hfg
  let ι : (Fin q → L) → (Fin q → Ω) := fun v t => ((v t : L) : Ω)
  let Gen0 : Finset (Fin q → Ω) := hsfin.toFinset.image ι
  set Λ := Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)) with hΛ
  have hmap : ∀ v ∈ MM, ι v ∈ Λ := by
    intro v hv
    rw [← hsspan] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span (by simp [Gen0]; exact ⟨x, hx, rfl⟩)
    | zero => have : ι 0 = 0 := by funext t; simp [ι]
              rw [this]; exact Λ.zero_mem
    | add x y _ _ hx hy =>
      have : ι (x + y) = ι x + ι y := by funext t; simp [ι]
      rw [this]; exact Λ.add_mem hx hy
    | smul r x _ hx =>
      have hr : ((r : L) : Ω) ∈ normLeOneSubring Ω := hRO r r.2
      have : ι (r • x) = (⟨_, hr⟩ : normLeOneSubring Ω) • ι x := by
        funext t
        show (((r • x) t : L) : Ω) = ((r : L) : Ω) * ((x t : L) : Ω)
        rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, IntermediateField.coe_mul]
      rw [this]; exact Λ.smul_mem _ hx
  have he : ∀ l, (Pi.single l 1 : Fin q → Ω) ∈ Λ := by
    intro l
    have h1 : (Pi.single l (1 : L) : Fin q → L) ∈ MM := by
      refine hM0 _ fun t => ?_
      rw [pow_zero, _root_.one_mul]
      by_cases h : t = l
      · subst h; simp [R'.one_mem]
      · simp [h, R'.zero_mem]
    have h2 : ι (Pi.single l (1 : L)) = Pi.single l 1 := by
      funext t; by_cases h : t = l
      · subst h; simp [ι]
      · simp [ι, h]
    rw [← h2]; exact hmap _ h1
  refine ⟨Gen0, ?_, he, ?_⟩
  · intro w hw t
    simp only [Gen0, Finset.mem_image] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact hLKa (v t).2
  · intro j
    have hδO : ∀ r ∈ normLeOneSubring Ω, δ j r ∈ normLeOneSubring Ω := fun r hr => (hδn j r).trans hr
    refine connectionApply_mem_of_span_le (δ j) (B j) hδO _ Λ (fun w hw => ?_) le_rfl
    have hw' : w ∈ Finset.image ι hsfin.toFinset := hw
    rw [Finset.mem_image] at hw'
    obtain ⟨v, hvs, rfl⟩ := hw'
    rw [Set.Finite.mem_toFinset] at hvs
    have hvM : v ∈ MM := by rw [← hsspan]; exact Submodule.subset_span hvs

    have hvb : ∀ t, ‖((v t : L) : Ω)‖ ≤ (‖(ω : Ω)‖⁻¹) ^ (2 * a * ρ) := by
      intro t
      have h1 := hRO _ (hMb v hvM t)
      rw [IntermediateField.coe_mul, norm_mul, IntermediateField.coe_pow, norm_pow] at h1
      have hω0 : 0 < ‖(ω : Ω)‖ := norm_pos_iff.mpr (by exact_mod_cast H.ω0)
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hω0 _), mul_comm]
      exact h1
    set err : Fin q → Ω := fun t => (δ j ((v t : L) : Ω) - ((Dfl j (v t) : L) : Ω)) +
      ∑ s', ((v s' : L) : Ω) * (B j s' t - ((Bfl j s' t : L) : Ω)) with herr
    have hsplit : connectionApply (δ j) (B j) (ι v) = ι (connectionApply (Dfl j) (Bfl j) v) + err := by
      funext t
      simp only [connectionApply, ι, err, Pi.add_apply, vecMul, dotProduct, IntermediateField.coe_add,
        IntermediateField.coe_sum, IntermediateField.coe_mul, _root_.mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine Λ.add_mem (hmap _ (hMst j v hvM)) ?_
    have herrb : ∀ t, ‖err t‖ ≤ 1 := by
      intro t
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (happ j (v t)).trans ((mul_le_mul_of_nonneg_left (hvb t) hη).trans hsmall)
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s' _ => ?_
        rw [norm_mul]
        calc ‖((v s' : L) : Ω)‖ * ‖B j s' t - ((Bfl j s' t : L) : Ω)‖
            ≤ (‖(ω : Ω)‖⁻¹) ^ (2 * a * ρ) * η :=
              mul_le_mul (hvb s') (hBapp j s' t) (norm_nonneg _) (by positivity)
          _ ≤ 1 := by rw [mul_comm]; exact hsmall
    have herr_eq : err = ∑ t, err t • (Pi.single t 1 : Fin q → Ω) := by
      funext t'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [herr_eq]
    refine Λ.sum_mem fun t _ => ?_
    have : err t • (Pi.single t 1 : Fin q → Ω) = (⟨err t, herrb t⟩ : normLeOneSubring Ω) • Pi.single t 1 := rfl
    rw [this]; exact Λ.smul_mem _ (he t)

theorem exists_le_pow_of_one_lt {C : ℝ} (hC : 1 < C) {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ a : ℕ, ∀ i, f i ≤ C ^ a := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (∑ i, |f i|) hC
  refine ⟨a, fun i => ?_⟩
  calc f i ≤ |f i| := le_abs_self _
    _ ≤ ∑ i, |f i| := Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ i)
    _ ≤ C ^ a := ha.le

theorem norm_sub_comm_le {x y : Ω} {η : ℝ} (h : ‖x - y‖ ≤ η) : ‖y - x‖ ≤ η := by rwa [norm_sub_rev]

theorem exists_connectionStable_generators {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hP2 : ExistsThickTowerForRescaledDerivations K F) {ρ q : ℕ}
    (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (c : Fin ρ → Fin ρ → Fin ρ → Ω)
    (B : Fin ρ → Matrix (Fin q) (Fin q) Ω)
    (h1 : ∀ j, gam j ∈ divisibleValueGroup K ∧ D0 j ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ 0 ≤ derivationOrder (F.valuePow (gam j) • D0 j))
    (h2 : ∀ j, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 j h) (D0 j h'))
    (h3 : ∀ i j l, ‖c i j l‖ ≤ 1)
    (h4 : ∀ i j, ⁅F.valuePow (gam i) • D0 i, F.valuePow (gam j) • D0 j⁆ = ∑ l, c i j l • (F.valuePow (gam l) • D0 l))
    (h5 : ∀ i j, entrywiseDeriv (F.valuePow (gam i) • D0 i) (B j) - entrywiseDeriv (F.valuePow (gam j) • D0 j) (B i) + B j * B i -
      B i * B j = ∑ l, c i j l • B l)
    (h8 : ∀ j, ∃ T : Matrix (Fin q) (Fin q) Ω, IsUnit T.det ∧ IsIntegralMatrix (gaugeTransform (F.valuePow (gam j) • D0 j) (B j) T)) :
    ∃ Gen0 : Finset (Fin q → Ω), (∀ w ∈ Gen0, ∀ t, w t ∈ algClosureInCompletion K) ∧
      (∀ l, (Pi.single l 1 : Fin q → Ω) ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω))) ∧
      ∀ j, ∀ v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)),
        connectionApply (F.valuePow (gam j) • D0 j) (B j) v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -, -, -, -, -, -, hL7, -, -, -, hD8, hL9, hL10, -, -, -,
    hL14, hL15, -, -, -, -, -, -, -, hBas, -, -, -, hNu⟩ := allStatements_of_std K F hstd
  have hF := hstd.2
  set δ : Fin ρ → Derivation k Ω Ω := fun j => F.valuePow (gam j) • D0 j with hδdef
  have hδn : ∀ j h, ‖δ j h‖ ≤ ‖h‖ := fun j h => norm_derivation_apply_le_self_of_phi_nonneg (h1 j).2.2 h
  have hδDD : ∀ j, δ j ∈ Curves.Local.Derivations.boundedDerivations k Ω := fun j => (Curves.Local.Derivations.boundedDerivations k Ω).smul_mem _ (h1 j).2.1
  have hcomm : ∀ i j (x : Ω), δ i (δ j x) - δ j (δ i x) = ∑ l, c i j l * δ l x := by
    intro i j x
    have := congrArg (fun D : Derivation k Ω Ω => D x) (h4 i j)
    simp only [Derivation.commutator_apply] at this
    rw [this, derivation_finsetSum_apply']
    simp [Derivation.smul_apply, hδdef]

  obtain ⟨μ, hμΓ, hμ0⟩ := exists_pos_mem_divisibleValueGroup hstd
  have hωn : ‖F.valuePow μ‖ = Real.exp (-μ) := norm_xpow_eq_exp_neg hF hμΓ
  set Cω : ℝ := Real.exp μ with hCω
  have hC1 : 1 < Cω := Real.one_lt_exp_iff.mpr hμ0
  have hC0 : 0 < Cω := by linarith
  have hωinv : ‖F.valuePow μ‖⁻¹ = Cω := by rw [hωn, ← Real.exp_neg, neg_neg]

  choose Tm hTu hTg using h8
  obtain ⟨a, ha⟩ := exists_le_pow_of_one_lt hC1
    (fun p : Fin ρ × Fin q × Fin q => max ‖Tm p.1 p.2.1 p.2.2‖ ‖(Tm p.1)⁻¹ p.2.1 p.2.2‖)
  obtain ⟨b, hb⟩ := exists_le_pow_of_one_lt hC1 (fun p : Fin ρ × Fin q × Fin q => ‖B p.1 p.2.1 p.2.2‖)
  set A : ℝ := Cω ^ a with hA
  set Bb : ℝ := Cω ^ b with hBbdef
  have hA1 : 1 ≤ A := one_le_pow₀ hC1.le
  have hBb1 : 1 ≤ Bb := one_le_pow₀ hC1.le
  have hTb : ∀ j, EntriesNormLe (Tm j) A := fun j i l => (le_max_left _ _).trans (ha (j, i, l))
  have hTib : ∀ j, EntriesNormLe (Tm j)⁻¹ A := fun j i l => (le_max_right _ _).trans (ha (j, i, l))
  have hBbd : ∀ j, EntriesNormLe (B j) Bb := fun j s t => hb (j, s, t)
  set N' := 2 * ρ * a with hN'

  set gam' : Fin (ρ + ρ * ρ) → ℝ := Fin.append gam (fun _ => (0 : ℝ)) with hgam'
  set D0' : Fin (ρ + ρ * ρ) → Derivation k Ω Ω := Fin.append D0 (fun _ => (0 : Derivation k Ω Ω)) with hD0'
  have hg' : ∀ i, gam' i ∈ divisibleValueGroup K := by
    refine Fin.addCases (fun j => ?_) (fun p => ?_)
    · simp only [hgam', Fin.append_left]; exact (h1 j).1
    · simp only [hgam', Fin.append_right]; exact (divisibleValueGroup K).zero_mem
  have hD' : ∀ i, D0' i ∈ Curves.Local.Derivations.boundedDerivations k Ω := by
    refine Fin.addCases (fun j => ?_) (fun p => ?_)
    · simp only [hD0', Fin.append_left]; exact (h1 j).2.1
    · simp only [hD0', Fin.append_right]; exact (Curves.Local.Derivations.boundedDerivations k Ω).zero_mem
  have hG' : ∀ i, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0' i h) (D0' i h') := by
    refine Fin.addCases (fun j => ?_) (fun p => ?_)
    · simp only [hD0', Fin.append_left]; exact h2 j
    · simp only [hD0', Fin.append_right, Derivation.zero_apply]
      exact fun _ _ _ _ _ => continuousExtensionMapsTo_zero_zero_of_continuousExtensionMapsTo_ka
  have hphi' : ∀ i, 0 ≤ derivationOrder (F.valuePow (gam' i) • D0' i) := by
    refine Fin.addCases (fun j => ?_) (fun p => ?_)
    · simp only [hgam', hD0', Fin.append_left]; exact (h1 j).2.2
    · simp only [hgam', hD0', Fin.append_right, smul_zero]; exact phi_zero_derivation_nonneg
  obtain ⟨abar, bbar, hT0⟩ := exists_rescaledDerivationData hstd hL1 gam' D0' hg' hD' hG' hphi'
  obtain ⟨T, -, τ₀, η₀, hT, -, hτ0, -, hη0, hmain⟩ := hP2 hstd (ρ + ρ * ρ) gam' D0' abar bbar hT0

  obtain ⟨R0, hR0, hR0eta, -⟩ := hD8 T hT.1 hT.2.1 η₀ hη0 (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by simp) (by simp) (by simp) (by simp)

  set θ : ℝ := Real.exp (-(τ₀ + 1)) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set E : ℕ := N' + 3 * a + b + 2 * a * ρ with hE
  set η : ℝ := θ / Cω ^ E with hηdef
  have hη0 : 0 < η := div_pos hθ0 (pow_pos hC0 _)
  have hηk : ∀ k ≤ E, η * Cω ^ k ≤ θ := by
    intro k hk
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hC0 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1.le hk) hθ0.le
  have hηθ : η ≤ θ := by have := hηk 0 (Nat.zero_le _); simpa using this
  have hη1 : η ≤ 1 := hηθ.trans hθ1.le

  set L := T.stageField F T.numBlocks with hLdef
  have hLKa : L ≤ algClosureInCompletion K := (hBas.2.2.2.1 T hT.1 T.numBlocks T.numBlocks le_rfl).2
  have hL0L : frameFieldAlgClosure F ≤ L := (hBas.2.2.2.1 T hT.1 0 T.numBlocks (Nat.zero_le _)).1
  have hdense : Dense (L : Set Ω) := hL15.2.1 T hT
  have happx : ∀ x : Ω, ∃ z : L, ‖x - (z : Ω)‖ ≤ η := by
    intro x
    obtain ⟨z, hz, hd⟩ := hdense.exists_dist_lt x hη0
    exact ⟨⟨z, hz⟩, by rw [← dist_eq_norm]; exact hd.le⟩
  choose Sfl hSfl using fun (j : Fin ρ) (i l : Fin q) => happx (Tm j i l)
  choose Bfl hBfl using fun (j : Fin ρ) (s t : Fin q) => happx (B j s t)
  choose cfl hcfl using fun (i j l : Fin ρ) => happx (c i j l)
  choose Dfl hDfl using fun j => exists_derivation_topField_approx hstd hD8 hL10 hL14 hL15 hBas hNu hT (δ j) (hδDD j) hη0
  let SL : Fin ρ → Matrix (Fin q) (Fin q) L := fun j => Matrix.of (Sfl j)
  let BL : Fin ρ → Matrix (Fin q) (Fin q) L := fun j => Matrix.of (Bfl j)
  let φ : L →+* Ω := algebraMap L Ω
  have hφ : ∀ x : L, φ x = (x : Ω) := fun x => rfl

  let SΩ : Fin ρ → Matrix (Fin q) (Fin q) Ω := fun j => (SL j).map φ
  have hST : ∀ j, EntriesNormLe (SΩ j - Tm j) η := fun j i l => by
    show ‖((Sfl j i l : L) : Ω) - Tm j i l‖ ≤ η
    rw [norm_sub_rev]; exact hSfl j i l
  have hpert : ∀ j, IsUnit (SΩ j).det ∧ EntriesNormLe (SΩ j)⁻¹ A ∧ EntriesNormLe ((SΩ j)⁻¹ - (Tm j)⁻¹) (A * η * A) := fun j =>
    isUnit_det_and_inv_bound_of_near (Tm j) (SΩ j) (hTu j) (by positivity) hη0.le (hTib j) (hST j)
      (by rw [mul_comm]; exact (hηk a (by omega)).trans_lt hθ1)
  let UL : Fin ρ → Matrix (Fin q) (Fin q) L := fun j => (SL j)⁻¹
  have hUmap : ∀ j, (UL j).map φ = (SΩ j)⁻¹ := fun j => matrix_inv_map_of_isUnit_det φ (SL j) (hpert j).1
  have hSb : ∀ j, EntriesNormLe (SΩ j) A := fun j => entriesNormLe_of_near (hTb j) (hST j) (hη1.trans hA1)
  have hBflb : ∀ j, EntriesNormLe ((BL j).map φ - B j) η := fun j s t => by
    show ‖((Bfl j s t : L) : Ω) - B j s t‖ ≤ η
    rw [norm_sub_rev]; exact hBfl j s t
  have hBfb : ∀ j, EntriesNormLe ((BL j).map φ) Bb := fun j => entriesNormLe_of_near (hBbd j) (hBflb j) (hη1.trans hBb1)

  let B'L : Fin ρ → Matrix (Fin q) (Fin q) L := fun j => (entrywiseDerivMatrix (Dfl j) (SL j) + SL j * BL j) * UL j
  have hB'int : ∀ j, IsIntegralMatrix ((B'L j).map φ) := by
    intro j
    have hmap : (B'L j).map φ = ((entrywiseDerivMatrix (Dfl j) (SL j)).map φ + SΩ j * (BL j).map φ) * (SΩ j)⁻¹ := by
      simp only [B'L, Matrix.map_mul, hUmap]
      rw [Matrix.map_add _ (_root_.map_add φ), Matrix.map_mul]
    rw [hmap]
    refine isIntegralMatrix_connectionMatrix_of_approx (hδn j) (Tm j) (SΩ j) (SΩ j)⁻¹ (B j) ((BL j).map φ) _ hA1 hBb1 hη0.le hη1
      (hTb j) (hTib j) (hBbd j) (hTg j) (hST j) (hpert j).2.1 (hpert j).2.2 (hBflb j) ?_ ?_
    · intro i l
      show ‖((Dfl j (Sfl j i l) : L) : Ω) - δ j ((Sfl j i l : L) : Ω)‖ ≤ η * A
      rw [norm_sub_rev]
      exact (hDfl j _).trans (mul_le_mul_of_nonneg_left (hSb j i l) hη0.le)
    · have : A * A * A * Bb = Cω ^ (3 * a + b) := by rw [hA, hBbdef, ← pow_add, ← pow_add, ← pow_add]; ring_nf
      rw [this]; exact (hηk _ (by omega)).trans_lt hθ1

  have hωmem : F.valuePow μ ∈ L := hL0L (hBas.1 μ hμΓ)
  set ωL : L := ⟨F.valuePow μ, hωmem⟩ with hωLdef
  have hωΩ0 : F.valuePow μ ≠ 0 := hF.valuePow_ne_zero μ hμΓ
  have hωL0 : ωL ≠ 0 := fun h => hωΩ0 (congrArg Subtype.val h)
  have hωpow : ∀ n : ℕ, ‖(((ωL ^ n)⁻¹ : L) : Ω)‖ = Cω ^ n := by
    intro n
    rw [IntermediateField.coe_inv, IntermediateField.coe_pow, norm_inv, norm_pow, ← inv_pow]
    exact congrArg (· ^ n) hωinv

  let DmL : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L := fun i j =>
    entrywiseDerivMatrix (Dfl i) (BL j) - entrywiseDerivMatrix (Dfl j) (BL i) + BL j * BL i - BL i * BL j - ∑ l, cfl i j l • BL l
  let EmL : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L := fun i j => (ωL ^ N')⁻¹ • DmL i j
  have hDmb : ∀ i j, EntriesNormLe ((DmL i j).map φ) (η * Bb) := by
    intro i j
    have hmap : (DmL i j).map φ = (entrywiseDerivMatrix (Dfl i) (BL j)).map φ - (entrywiseDerivMatrix (Dfl j) (BL i)).map φ +
        (BL j).map φ * (BL i).map φ - (BL i).map φ * (BL j).map φ -
        ∑ l, ((cfl i j l : L) : Ω) • (BL l).map φ := by
      ext s t
      simp [DmL, Matrix.mul_apply, Matrix.sum_apply, φ, IntermediateField.coe_sum]
    rw [hmap]
    refine entriesNormLe_curvature_defect_of_approx δ hδn B (fun l => (BL l).map φ) c (fun i j l => ((cfl i j l : L) : Ω)) i j _ _
      hη0.le hη1 hBb1 (h5 i j) hBbd hBflb (h3 i j) (fun l => norm_sub_comm_le (hcfl i j l)) ?_ ?_
    · intro s t
      show ‖((Dfl i (Bfl j s t) : L) : Ω) - δ i ((Bfl j s t : L) : Ω)‖ ≤ η * Bb
      rw [norm_sub_rev]; exact (hDfl i _).trans (mul_le_mul_of_nonneg_left (hBfb j s t) hη0.le)
    · intro s t
      show ‖((Dfl j (Bfl i s t) : L) : Ω) - δ j ((Bfl i s t : L) : Ω)‖ ≤ η * Bb
      rw [norm_sub_rev]; exact (hDfl j _).trans (mul_le_mul_of_nonneg_left (hBfb i s t) hη0.le)
  have hEmb : ∀ i j s t, ‖((EmL i j s t : L) : Ω)‖ ≤ 1 := by
    intro i j s t
    show ‖((((ωL ^ N')⁻¹ • DmL i j) s t : L) : Ω)‖ ≤ 1
    rw [Matrix.smul_apply, smul_eq_mul, IntermediateField.coe_mul, norm_mul, hωpow]
    have h1 : ‖((DmL i j s t : L) : Ω)‖ ≤ η * Bb := hDmb i j s t
    calc Cω ^ N' * ‖((DmL i j s t : L) : Ω)‖ ≤ Cω ^ N' * (η * Bb) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * Cω ^ (N' + b) := by rw [hBbdef, pow_add]; ring
      _ ≤ θ := hηk _ (by omega)
      _ ≤ 1 := hθ1.le

  let V : Fin ρ → Fin ρ → Derivation k L L := fun i j =>
    (ωL ^ N')⁻¹ • (⁅Dfl i, Dfl j⁆ - ∑ l, cfl i j l • Dfl l)
  have hVapp : ∀ i j (y : L), ((V i j y : L) : Ω) = (((ωL ^ N')⁻¹ : L) : Ω) *
      (((Dfl i (Dfl j y) : L) : Ω) - ((Dfl j (Dfl i y) : L) : Ω) - ∑ l, ((cfl i j l : L) : Ω) * ((Dfl l y : L) : Ω)) := by
    intro i j y
    simp only [V, Derivation.smul_apply, Derivation.sub_apply, Derivation.commutator_apply, derivation_finsetSum_apply',
      smul_eq_mul, IntermediateField.coe_mul]
    push_cast; ring
  have hVb : ∀ i j (y : L), ‖((V i j y : L) : Ω)‖ ≤ θ * ‖(y : Ω)‖ := by
    intro i j y
    rw [hVapp, norm_mul, hωpow]
    have h1 := norm_bracket_defect_le_of_approx δ hδn Dfl c (fun i j l => ((cfl i j l : L) : Ω)) hη0.le hη1 hcomm hDfl h3
      (fun i j l => norm_sub_comm_le (hcfl i j l)) i j y
    calc Cω ^ N' * _ ≤ Cω ^ N' * (η * ‖(y : Ω)‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (η * Cω ^ N') * ‖(y : Ω)‖ := by ring
      _ ≤ θ * ‖(y : Ω)‖ := mul_le_mul_of_nonneg_right (hηk _ (by omega)) (norm_nonneg _)

  let Dsh : Fin (ρ + ρ * ρ) → Derivation k L L :=
    Fin.append Dfl (fun p => V (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  have hDsh : ∀ i, ((τ₀ + 1 : ℝ) : EReal) ≤
      derivationOrderOn L (fun h => F.valuePow (gam' i) * D0' i h - ((Dsh i h : L) : Ω)) := by
    refine Fin.addCases (fun j => ?_) (fun p => ?_)
    · simp only [hgam', hD0', Dsh, Fin.append_left]
      refine le_derivationOrderOn_of_norm_le_exp_mul hNu fun y => ?_
      have e : F.valuePow (gam j) * D0 j y = δ j y := by simp [hδdef, Derivation.smul_apply]
      rw [e]
      calc ‖δ j y - ((Dfl j y : L) : Ω)‖ ≤ η * ‖(y : Ω)‖ := hDfl j y
        _ ≤ Real.exp (-(τ₀ + 1)) * ‖(y : Ω)‖ := mul_le_mul_of_nonneg_right hηθ (norm_nonneg _)
    · simp only [hgam', hD0', Dsh, Fin.append_right, Derivation.zero_apply, MulZeroClass.mul_zero, zero_sub]
      refine le_derivationOrderOn_of_norm_le_exp_mul hNu fun y => ?_
      rw [norm_neg]; exact hVb _ _ y

  let r1 : Fin ρ × Fin q × Fin q → Ω := fun p => ((ωL ^ a * SL p.1 p.2.1 p.2.2 : L) : Ω)
  let r2 : Fin ρ × Fin q × Fin q → Ω := fun p => ((ωL ^ a * UL p.1 p.2.1 p.2.2 : L) : Ω)
  let r3 : Fin ρ × Fin q × Fin q → Ω := fun p => ((B'L p.1 p.2.1 p.2.2 : L) : Ω)
  let r4 : Fin ρ × Fin ρ × Fin ρ → Ω := fun p => ((cfl p.1 p.2.1 p.2.2 : L) : Ω)
  let r5 : Fin ρ × Fin ρ × Fin q × Fin q → Ω := fun p => ((EmL p.1 p.2.1 p.2.2.1 p.2.2.2 : L) : Ω)
  let ReqSet : Finset Ω := Finset.univ.image r1 ∪ Finset.univ.image r2 ∪ Finset.univ.image r3 ∪
    Finset.univ.image r4 ∪ Finset.univ.image r5
  have hωnorm : ‖((ωL : L) : Ω)‖ = Cω⁻¹ := by
    show ‖F.valuePow μ‖ = Cω⁻¹
    rw [← hωinv, inv_inv]
  have hωa : ∀ x : Ω, ‖x‖ ≤ A → ‖((ωL ^ a : L) : Ω) * x‖ ≤ 1 := by
    intro x hx
    rw [norm_mul, IntermediateField.coe_pow, norm_pow, hωnorm]
    calc Cω⁻¹ ^ a * ‖x‖ ≤ Cω⁻¹ ^ a * A := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by rw [hA, ← mul_pow, inv_mul_cancel₀ hC0.ne', one_pow]
  have hReqOL : ∀ x ∈ ReqSet, x ∈ normLeOneIn L := by
    intro x hx
    simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · refine ⟨(_ : L).2, ?_⟩
      show ‖((ωL ^ a * SL p.1 p.2.1 p.2.2 : L) : Ω)‖ ≤ 1
      rw [IntermediateField.coe_mul]; exact hωa _ (hSb p.1 p.2.1 p.2.2)
    · refine ⟨(_ : L).2, ?_⟩
      show ‖((ωL ^ a * UL p.1 p.2.1 p.2.2 : L) : Ω)‖ ≤ 1
      rw [IntermediateField.coe_mul]
      refine hωa _ ?_
      have := (hpert p.1).2.1 p.2.1 p.2.2
      rw [← hUmap] at this; exact this
    · exact ⟨(_ : L).2, hB'int p.1 p.2.1 p.2.2⟩
    · refine ⟨(_ : L).2, ?_⟩
      show ‖((cfl p.1 p.2.1 p.2.2 : L) : Ω)‖ ≤ 1
      have e : ((cfl p.1 p.2.1 p.2.2 : L) : Ω) = c p.1 p.2.1 p.2.2 - (c p.1 p.2.1 p.2.2 - cfl p.1 p.2.1 p.2.2) := by ring
      rw [e]
      exact (norm_sub_le_max_of_ultrametric _ _).trans (max_le (h3 _ _ _) ((hcfl _ _ _).trans hη1))
    · exact ⟨(_ : L).2, hEmb _ _ _ _⟩
  let Q : RequirementRules T := ⟨fun j _ => if j = T.numBlocks then ReqSet else ∅, fun j _ => if j = 0 then {μ} else ∅,
    fun j _ => if j = 0 then {μ} else ∅, fun _ _ => ∅⟩
  have hQ : Q.IsAdmissible F := by
    refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro j d x hx
      by_cases hj : j = T.numBlocks
      · subst hj; simp only [Q, if_pos rfl, Finset.mem_coe] at hx; exact hReqOL x hx
      · simp [Q, hj] at hx
    · intro j d e he
      by_cases hj : j = 0
      · simp only [Q, hj, if_true, Finset.mem_singleton] at he; rw [he]; exact hμΓ
      · simp [Q, hj] at he
    · intro j d e he
      by_cases hj : j = 0
      · simp only [Q, hj, if_true, Finset.mem_singleton] at he; rw [he]; exact ⟨hμΓ, hμ0⟩
      · simp [Q, hj] at he
    · intro j d x hx; simp [Q] at hx
  obtain ⟨R, hR, hQR, -, -, -, -, hDR⟩ := hmain R0 hR0 hR0eta Dsh hDsh Q hQ
  have hReqR : ∀ x ∈ ReqSet, x ∈ R.stageRing T.numBlocks := fun x hx =>
    (hQR T.numBlocks le_rfl).1 (by simp only [Q, if_pos rfl, Finset.mem_coe]; exact hx)
  have hμLat : μ ∈ R.lattice := (hQR 0 (Nat.zero_le _)).2.1 μ (by simp [Q])
  have hωmax : F.valuePow μ ∈ normLtOneInSubalgebra (R.stageRing 0) := (hQR 0 (Nat.zero_le _)).2.2.1 μ (by simp [Q])
  have hL7' := (hL7 T hT.1 R hR).2 T.numBlocks le_rfl
  have hRsub : ∀ x ∈ R.stageRing T.numBlocks, x ∈ L ∧ ‖x‖ ≤ 1 := fun x hx => hL7'.1 hx
  have hR0J : ∀ x ∈ R.stageRing 0, x ∈ R.stageRing T.numBlocks := by
    intro x hx
    have := (hL9.1 T hT.1 R hR).2 0 (Nat.zero_le _)
    have hx' : x ∈ ((R.stageRing T.numBlocks : Set Ω) ∩ T.stageField F 0) := by rw [this]; exact hx
    exact hx'.1

  let R'' : Subring L := (R.stageRing T.numBlocks).toSubring.comap φ
  have hmemR : ∀ x : L, x ∈ R'' ↔ ((x : L) : Ω) ∈ R.stageRing T.numBlocks := fun x => Iff.rfl
  haveI : IsNoetherianRing (R.stageRing T.numBlocks) := hL7'.2.2.2.1
  let eR : R'' ≃+* (R.stageRing T.numBlocks) :=
    { toFun := fun x => ⟨((x : L) : Ω), x.2⟩
      invFun := fun y => ⟨⟨(y : Ω), (hRsub _ y.2).1⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  haveI : IsNoetherianRing R'' := isNoetherianRing_of_ringEquiv _ eR.symm
  have hRO : ∀ x ∈ R'', ‖((x : L) : Ω)‖ ≤ 1 := fun x hx => (hRsub _ hx).2
  have hReq' : ∀ x : L, ((x : L) : Ω) ∈ ReqSet → x ∈ R'' := fun x hx => hReqR _ hx

  have hmono : R.IsMonomialTimesUnit T.numBlocks (addValReal ((ωL : L) : Ω)) ((ωL : L) : Ω) := by
    have hv : addValReal ((ωL : L) : Ω) = μ := hF.addValReal_valuePow μ hμΓ
    rw [hv]
    refine ⟨hωΩ0, hμLat, ?_, ?_, ?_⟩
    · show F.valuePow (-μ) * F.valuePow μ ∈ R.stageRing T.numBlocks
      rw [mul_comm, xpow_mul_xpow_neg_of_isMonomialFrame hF hμΓ]; exact (R.stageRing T.numBlocks).one_mem
    · show F.valuePow μ * (F.valuePow μ)⁻¹ ∈ R.stageRing T.numBlocks
      rw [mul_inv_cancel₀ hωΩ0]; exact (R.stageRing T.numBlocks).one_mem
    · rw [abs_of_pos hμ0]; exact hωmax.1
  have hMON : ∀ θ' ∈ R.logDerivations, ∃ g ∈ R'', θ' ωL = ωL * g := by
    intro θ' hθ'
    obtain ⟨g, hgR, hg⟩ := hL14.1 T hT.1 R hR ωL hωL0 hmono θ' hθ'
    exact ⟨⟨g, (hRsub g hgR).1⟩, hgR, Subtype.ext hg⟩
  have hDj : ∀ j : Fin ρ, Dsh (Fin.castAdd (ρ * ρ) j) = Dfl j := fun j => Fin.append_left _ _ _
  have hDij : ∀ i j : Fin ρ, Dsh (Fin.natAdd ρ (finProdFinEquiv (i, j))) = V i j := by
    intro i j
    simp only [Dsh, Fin.append_right, Equiv.symm_apply_apply]
  have hLamD : ∀ j, Dfl j ∈ R.logDerivations := fun j => by rw [← hDj j]; exact (hDR _).1
  have hLamV : ∀ i j, V i j ∈ R.logDerivations := fun i j => by rw [← hDij i j]; exact (hDR _).1
  have hdetS : ∀ j, IsUnit (SL j).det := by
    intro j
    have h := (hpert j).1
    have e : (SΩ j).det = φ (SL j).det := by rw [RingHom.map_det]; rfl
    rw [e] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, _root_.map_zero] at h; exact not_isUnit_zero h
  have H : AlmostFlatConnectionData a N' R'' ωL Dfl BL SL UL cfl V EmL :=
    { ω0 := hωL0
      ωR := hR0J _ hωmax.1
      δR := fun j r hr => (hLamD j).1 r hr
      δω := fun j => hMON _ (hLamD j)
      basisChangeInv_mul_basisChange_eq_one := fun j => Matrix.nonsing_inv_mul _ (hdetS j)
      pow_mul_basisChange_mem := fun j i l => hReq' _ (by
                             simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                             exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(j, i, l), rfl⟩))))
      pow_mul_basisChangeInv_mem := fun j i l => hReq' _ (by
                                simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                                exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(j, i, l), rfl⟩))))
      transformedConnection_mem := fun j i l => hReq' _ (by
        simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨(j, i, l), rfl⟩)))
      structureConst_mem := fun i j l => hReq' _ (by
                        simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                        exact Or.inl (Or.inr ⟨(i, j, l), rfl⟩))
      defectDerivation_mem := fun i j r hr => (hLamV i j).1 r hr
      Vω := fun i j => hMON _ (hLamV i j)
      defectMatrix_mem := fun i j s t => hReq' _ (by
        simp only [ReqSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨(i, j, s, t), rfl⟩)
      bracket_eq := by
        intro i j x
        simp only [V, Derivation.smul_apply, Derivation.sub_apply, Derivation.commutator_apply,
          derivation_finsetSum_apply', smul_eq_mul]
        rw [← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hωL0), _root_.one_mul]
        ring
      curvature_eq := by
        intro i j
        simp only [EmL, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hωL0), one_smul, DmL]
        abel
      two_mul_rank_mul_le_exponent := le_rfl }
  refine exists_connectionStable_generators_of_approximation hLKa R'' hRO H δ hδn B hη0.le hDfl (fun j s t => hBfl j s t) ?_
  rw [show ‖((ωL : L) : Ω)‖⁻¹ = Cω by rw [hωnorm, inv_inv]]
  exact (hηk _ (by omega)).trans hθ1.le

end Foliation.AllRanks.Local.TerminalCase
