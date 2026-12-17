import Foliation.AllRanks.Local.SplittingOperator.IterativeSolution
import Foliation.AllRanks.Local.SplittingOperator.ApproximatingDerivation
import Foliation.AllRanks.Local.Statement.ValuativeDerivations

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Curves.Local.ThickTowers Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def scaledDerivation {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) (s : ℝ)
    (h : Ω) : Ω :=
  F.valuePow (-s) * D h

theorem norm_xpow {K : IntermediateField k Ω} {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  have h2 := hF.valuePow_ne_zero γ hγ
  unfold addValReal at h1
  have hp : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 h2
  rw [← Real.exp_log hp]; congr 1; linarith

theorem norm_le_of_derivationOrderOn {L : IntermediateField k Ω} {θ : L → Ω} {M : ℝ}
    (hM : ((M : ℝ) : EReal) ≤ derivationOrderOn L θ) (h : L) (hh : (h : Ω) ≠ 0) :
    ‖θ h‖ ≤ Real.exp (-M) * ‖(h : Ω)‖ := by
  have h1 := (le_derivationOrderOn_iff' L θ _).1 hM h (by intro h0; apply hh; rw [h0]; rfl)
  rw [nu_of_ne hh, ← EReal.coe_add, coe_le_nu_iff'] at h1
  have hp : 0 < ‖(h : Ω)‖ := norm_pos_iff.2 hh
  calc ‖θ h‖ ≤ Real.exp (-(M + addValReal (h : Ω))) := h1
    _ = Real.exp (-M) * ‖(h : Ω)‖ := by rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]

section
variable {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]

theorem sylv_of_isSmallMatrix_sub {A₁ a₁ : Matrix d₁ d₁ Ω} {A₂ a₂ : Matrix d₂ d₂ Ω} (hS : ResidualSylvesterInjective A₁ A₂)
    (h₁ : IsSmallMatrix (A₁ - a₁)) (h₂ : IsSmallMatrix (A₂ - a₂)) : ResidualSylvesterInjective a₁ a₂ := by
  intro C hC hs
  apply hS C hC
  have e : C * A₁ - A₂ * C = (C * a₁ - a₂ * C) + (C * (A₁ - a₁) - (A₂ - a₂) * C) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  have hm : max (maxNorm (C * a₁ - a₂ * C)) (max (maxNorm (A₁ - a₁)) (maxNorm (A₂ - a₂))) < 1 :=
    max_lt (maxNorm_lt_one_of_isSmallMatrix hs) (max_lt (maxNorm_lt_one_of_isSmallMatrix h₁) (maxNorm_lt_one_of_isSmallMatrix h₂))
  apply isSmallMatrix_of_entrywiseNormLE _ hm
  have t1 : EntrywiseNormLE (C * (A₁ - a₁)) (1 * maxNorm (A₁ - a₁)) :=
    EntrywiseNormLE.mul hC (entrywiseNormLE_maxNorm _) zero_le_one (maxNorm_nonneg _)
  have t2 : EntrywiseNormLE ((A₂ - a₂) * C) (maxNorm (A₂ - a₂) * 1) :=
    EntrywiseNormLE.mul (entrywiseNormLE_maxNorm _) hC (maxNorm_nonneg _) zero_le_one
  exact ((entrywiseNormLE_maxNorm _).add (t1.sub t2)).mono
    (max_le_max le_rfl (max_le_max (by rw [one_mul]) (by rw [mul_one])))

theorem sylvester_injective_of_sylv {a₁ : Matrix d₁ d₁ Ω} {a₂ : Matrix d₂ d₂ Ω} (hS : ResidualSylvesterInjective a₁ a₂) :
    ∀ C : Matrix d₂ d₁ Ω, C * a₁ - a₂ * C = 0 → C = 0 := by
  intro C hC
  have h := twistedSylvesterOp_lower_bound (φ := fun _ => (0 : Ω)) (fun h hh => by simpa using norm_pos_iff.2 hh) rfl hS C 0
    (by intro i j; simp [twistedSylvesterOp, hC])
  exact EntrywiseNormLE.eq_zero fun ε hε => h.mono hε.le

end

theorem exists_contracting_approx_boundaryLevel {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hP1 : ExistsChartRescalingDerivation K F)
    {D : Derivation k Ω Ω} (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) {s : ℝ} (hsG : s ∈ divisibleValueGroup K)
    (hphi : derivationOrder D = (s : EReal)) (hlt : derivationOrder D < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a)) {d₁ d₂ : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω) (h₁ : IsIntegralMatrix A₁)
    (h₂ : IsIntegralMatrix A₂) (hS : ResidualSylvesterInjective A₁ A₂) :
    ∃ q₀ : ℝ, 0 ≤ q₀ ∧ q₀ < 1 ∧ ∀ B : Matrix (Fin d₂) (Fin d₁) Ω, EntrywiseNormLE B 1 → ∀ ε : ℝ, 0 < ε →
      ∃ C, EntrywiseNormLE C 1 ∧ EntrywiseNormLE (twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ C - B) (max (q₀ * maxNorm C) ε) := by
  classical
  haveI : CharZero k := hStd.1.1
  have hF := hStd.2
  have hSet : IsCompletedAlgClosureSetup K := hStd.1.2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hD5, -, -, -, -, -, -, -, -, -,
    hL15, -⟩ := allStatements_of_std K F hStd
  have hlt' : ((s : ℝ) : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) := by rw [← hphi]; exact hlt
  obtain ⟨T, i₀, hi₀, τ, hTmax, _, _, hτ, hmain⟩ := hP1 hStd D hD s hphi hlt'
  obtain ⟨Dsh, hDsh⟩ := exists_derivation_approx_topField hStd hTmax hD (s + τ + 1)
  have hTw : T.IsBlockTower F := hTmax.1

  choose a₁ ha₁ using fun i j => exists_residueCoordAlgClosure_near hSet hF (h₁ i j)
  choose a₂ ha₂ using fun i j => exists_residueCoordAlgClosure_near hSet hF (h₂ i j)
  let ā₁ : Matrix (Fin d₁) (Fin d₁) Ω := Matrix.of a₁
  let ā₂ : Matrix (Fin d₂) (Fin d₂) Ω := Matrix.of a₂
  have hs₁ : IsSmallMatrix (A₁ - ā₁) := fun i j => (ha₁ i j).2
  have hs₂ : IsSmallMatrix (A₂ - ā₂) := fun i j => (ha₂ i j).2
  set ρ := max (maxNorm (A₁ - ā₁)) (maxNorm (A₂ - ā₂)) with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (maxNorm_nonneg _)
  have hρ1 : ρ < 1 := max_lt (maxNorm_lt_one_of_isSmallMatrix hs₁) (maxNorm_lt_one_of_isSmallMatrix hs₂)
  set q₀ := max (Real.exp (-(τ + 1))) ρ with hq₀
  have hτ1 : Real.exp (-(τ + 1)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(τ + 1) < 0 by linarith); rwa [Real.exp_zero] at this
  refine ⟨q₀, le_max_of_le_left (Real.exp_pos _).le, max_lt hτ1 hρ1, ?_⟩
  intro B hB ε hε

  have hdense : Dense ((T.stageField F T.numBlocks) : Set Ω) := hL15.2.1 T hTmax
  have hBapp : ∀ i j, ∃ v ∈ (T.stageField F T.numBlocks), ‖B i j - v‖ < min ε 1 := fun i j => by
    obtain ⟨v, hv, hd⟩ := Metric.dense_iff.1 hdense (B i j) (min ε 1) (lt_min hε one_pos)
    refine ⟨v, hd, ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hv; exact hv
  choose bf hbfL hbf using hBapp
  have hbf1 : ∀ i j, ‖bf i j‖ ≤ 1 := by
    intro i j
    have e : bf i j = B i j + -(B i j - bf i j) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB i j) ?_)
    rw [norm_neg]; exact (lt_of_lt_of_le (hbf i j) (min_le_right _ _)).le
  let Bf : Matrix (Fin d₂) (Fin d₁) Ω := Matrix.of bf

  let SB : Finset Ω := Finset.univ.image fun p : Fin d₂ × Fin d₁ => bf p.1 p.2
  let SA : Finset Ω := (Finset.univ.image fun p : Fin d₁ × Fin d₁ => a₁ p.1 p.2) ∪
    (Finset.univ.image fun p : Fin d₂ × Fin d₂ => a₂ p.1 p.2)
  let Q : ℝ → RequirementRules T := fun γ =>
    { required := fun j _ => if j = T.numBlocks then SB else ∅
      latticeExponents := fun _ _ => ∅
      maxIdealExponents := fun j _ => if j = 0 ∧ γ ∈ divisibleValueGroup K ∧ s < γ then {γ - s} else ∅
      residueConstants := fun j _ => if j = T.numBlocks then SA else ∅ }
  have hQ : ∀ γ, (Q γ).IsAdmissible F := by
    intro γ
    refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · intro j d x hx
      simp only [Q, Finset.mem_coe] at hx
      split_ifs at hx with hj
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
        rw [hj]; exact ⟨hbfL p.1 p.2, hbf1 p.1 p.2⟩
      · simp at hx
    · intro j d e he; simp [Q] at he
    · intro j d e he
      simp only [Q] at he
      split_ifs at he with hc
      · rw [Finset.mem_singleton] at he; subst he
        exact ⟨Submodule.sub_mem _ hc.2.1 hsG, by linarith [hc.2.2]⟩
      · simp at he
    · intro j d x hx
      simp only [Q, Finset.mem_coe] at hx
      split_ifs at hx with hj
      · rcases Finset.mem_union.1 hx with h | h
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h; exact (ha₁ p.1 p.2).1
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h; exact (ha₂ p.1 p.2).1
      · simp at hx
  have hQind : ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j := by
    intro γ γ' j hj
    have hj0 : j ≠ 0 := by omega
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext d; simp [Q, hj0]
  obtain ⟨R, γ, hRc, hmeet, -, hγG, -, hsγ, -, V, hVLam, hV, -⟩ :=
    hmain Dsh hDsh 1 one_pos 1 one_pos Q hQ hQind

  have hRsub : (R.stageRing T.numBlocks : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) := TowerChart.R_subset_normLeOneIn hL7 hTw hRc le_rfl
  have hRle : ∀ h ∈ R.stageRing T.numBlocks, ‖h‖ ≤ 1 := fun h hh => (hRsub hh).2
  have hRL : ∀ h ∈ R.stageRing T.numBlocks, h ∈ (T.stageField F T.numBlocks) := fun h hh => (hRsub hh).1
  obtain ⟨hReqJ, -, -, hcsJ⟩ := hmeet T.numBlocks le_rfl
  obtain ⟨-, -, hEp0, -⟩ := hmeet 0 (Nat.zero_le _)
  have hw : F.valuePow (γ - s) ∈ normLtOneInSubalgebra (R.stageRing 0) := by
    apply hEp0
    show γ - s ∈ (if (0 : ℕ) = 0 ∧ γ ∈ divisibleValueGroup K ∧ s < γ then ({γ - s} : Finset ℝ) else ∅)
    rw [if_pos ⟨rfl, hγG, hsγ⟩]; exact Finset.mem_singleton_self _
  set w := F.valuePow (γ - s) with hwdef
  have hwR : w ∈ R.stageRing T.numBlocks := R.R_mono (Nat.zero_le _) hw.1
  have hwlt : ‖w‖ < 1 := hw.2
  have hBfR : ∀ i j, Bf i j ∈ R.stageRing T.numBlocks := by
    intro i j
    apply hReqJ
    show Bf i j ∈ ((if T.numBlocks = T.numBlocks then SB else ∅ : Finset Ω) : Set Ω)
    rw [if_pos rfl, Finset.mem_coe, Finset.mem_image]; exact ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hāκ₁ : ∀ i j, ā₁ i j ∈ R.residueField := by
    intro i j; apply hcsJ
    show ā₁ i j ∈ ((if T.numBlocks = T.numBlocks then SA else ∅ : Finset Ω) : Set Ω)
    rw [if_pos rfl, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hāκ₂ : ∀ i j, ā₂ i j ∈ R.residueField := by
    intro i j; apply hcsJ
    show ā₂ i j ∈ ((if T.numBlocks = T.numBlocks then SA else ∅ : Finset Ω) : Set Ω)
    rw [if_pos rfl, Finset.mem_coe, Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)

  let Vf : Ω → Ω := fun h => if hh : h ∈ (T.stageField F T.numBlocks) then ((V ⟨h, hh⟩ : (T.stageField F T.numBlocks)) : Ω) else 0
  have hVf : ∀ h (hh : h ∈ (T.stageField F T.numBlocks)), Vf h = ((V ⟨h, hh⟩ : (T.stageField F T.numBlocks)) : Ω) := fun h hh => dif_pos hh
  have hVadd : ∀ a ∈ R.stageRing T.numBlocks, ∀ b ∈ R.stageRing T.numBlocks, Vf (a + b) = Vf a + Vf b := by
    intro a ha b hb
    rw [hVf _ ((T.stageField F T.numBlocks).add_mem (hRL a ha) (hRL b hb)), hVf _ (hRL a ha), hVf _ (hRL b hb)]
    have : (⟨a + b, (T.stageField F T.numBlocks).add_mem (hRL a ha) (hRL b hb)⟩ : (T.stageField F T.numBlocks)) = ⟨a, hRL a ha⟩ + ⟨b, hRL b hb⟩ := rfl
    rw [this, map_add]; rfl
  have hVmul : ∀ a ∈ R.stageRing T.numBlocks, ∀ b ∈ R.stageRing T.numBlocks, Vf (a * b) = a * Vf b + b * Vf a := by
    intro a ha b hb
    rw [hVf _ ((T.stageField F T.numBlocks).mul_mem (hRL a ha) (hRL b hb)), hVf _ (hRL a ha), hVf _ (hRL b hb)]
    have : (⟨a * b, (T.stageField F T.numBlocks).mul_mem (hRL a ha) (hRL b hb)⟩ : (T.stageField F T.numBlocks)) = ⟨a, hRL a ha⟩ * ⟨b, hRL b hb⟩ := rfl
    rw [this, Derivation.leibniz]; rfl
  have hVR : ∀ a ∈ R.stageRing T.numBlocks, Vf a ∈ R.stageRing T.numBlocks := by
    intro a ha
    rw [hVf _ (hRL a ha)]; exact hVLam.1 ⟨a, hRL a ha⟩ ha
  have hV1 : Vf 1 = 0 := by
    rw [hVf _ (T.stageField F T.numBlocks).one_mem]
    have : (⟨1, (T.stageField F T.numBlocks).one_mem⟩ : (T.stageField F T.numBlocks)) = 1 := rfl
    rw [this, Derivation.map_one_eq_zero]; rfl

  have hclG : AddSubmonoid.closure (Set.range R.exponent) ≤ (divisibleValueGroup K).toAddSubmonoid :=
    AddSubmonoid.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hRc.isBaseChart.exponent_mem i)
  have hmono : ∀ δ ∈ AddSubmonoid.closure (Set.range R.exponent),
      F.valuePow δ ∈ R.stageRing T.numBlocks ∧ ∃ g ∈ R.stageRing T.numBlocks, Vf (F.valuePow δ) = F.valuePow δ * g := by
    intro δ hδ
    induction hδ using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hxp : F.valuePow (R.exponent i) = R.monomial i := rfl
      rw [hxp]
      refine ⟨R.xp_mem_R i T.numBlocks, ?_⟩
      obtain ⟨g, hg, hg'⟩ := hVLam.2 i ⟨R.monomial i, hRL _ (R.xp_mem_R i T.numBlocks)⟩ rfl
      exact ⟨g, hg, by rw [hVf _ (hRL _ (R.xp_mem_R i T.numBlocks))]; exact hg'⟩
    | zero =>
      rw [xpow_zero hF]; exact ⟨Subalgebra.one_mem _, 0, Subalgebra.zero_mem _, by rw [hV1, mul_zero]⟩
    | add x y hx hy ihx ihy =>
      rw [hF.valuePow_add x (hclG hx) y (hclG hy)]
      obtain ⟨hxR, gx, hgx, ex⟩ := ihx
      obtain ⟨hyR, gy, hgy, ey⟩ := ihy
      refine ⟨Subalgebra.mul_mem _ hxR hyR, gx + gy, Subalgebra.add_mem _ hgx hgy, ?_⟩
      rw [hVmul _ hxR _ hyR, ex, ey]; ring
  have hγs : γ - s ∈ divisibleValueGroup K := Submodule.sub_mem _ hγG hsG
  have hcl : γ - s ∈ AddSubmonoid.closure (Set.range R.exponent) :=
    ((hD5 R.toBaseChart hRc.isBaseChart (γ - s) hγs).1).1 hw.1
  have hVw : ∃ g ∈ R.stageRing T.numBlocks, Vf w = w * g := (hmono _ hcl).2

  have hinj := sylvester_injective_of_sylv (sylv_of_isSmallMatrix_sub hS hs₁ hs₂)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hwlt
  obtain ⟨C, hCR, hCerr⟩ := exists_twistedSylvester_solution_mod_pow (R.stageRing T.numBlocks) R.residueField (R.kap_subset_R T.numBlocks) hRle Vf hVadd hVmul hVR
    hwR hVw ā₁ ā₂ hāκ₁ hāκ₂ hinj Bf hBfR N
  refine ⟨C, fun i j => hRle _ (hCR i j), ?_⟩

  have e : twistedSylvesterOp (scaledDerivation F D s) A₁ A₂ C - B = (C.map (scaledDerivation F D s) - w • C.map Vf) +
      (C * (A₁ - ā₁) - (A₂ - ā₂) * C) + (w • C.map Vf + (C * ā₁ - ā₂ * C) - Bf) + (Bf - B) := by
    simp only [twistedSylvesterOp, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  have hmC := maxNorm_nonneg C
  have hxs : ‖F.valuePow (-s)‖ = Real.exp s := by
    rw [norm_xpow hF (Submodule.neg_mem _ hsG), neg_neg]
  have hwγ : w * F.valuePow (-γ) = F.valuePow (-s) := by
    rw [hwdef, ← hF.valuePow_add _ hγs _ (Submodule.neg_mem _ hγG)]; congr 1; ring
  have t1 : EntrywiseNormLE (C.map (scaledDerivation F D s) - w • C.map Vf) (Real.exp (-(τ + 1)) * maxNorm C) := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, scaledDerivation]
    have hL : C a b ∈ (T.stageField F T.numBlocks) := hRL _ (hCR a b)
    rw [hVf _ hL, hV, ← mul_assoc, hwγ, ← mul_sub, norm_mul, hxs]
    have hb : ‖D (C a b) - ((Dsh ⟨C a b, hL⟩ : (T.stageField F T.numBlocks)) : Ω)‖ ≤ Real.exp (-(s + τ + 1)) * ‖C a b‖ := by
      by_cases h0 : C a b = 0
      · have : (⟨C a b, hL⟩ : (T.stageField F T.numBlocks)) = 0 := Subtype.ext h0
        rw [this, map_zero, h0, map_zero]; simp
      · exact norm_le_of_derivationOrderOn hDsh ⟨C a b, hL⟩ h0
    calc Real.exp s * ‖D (C a b) - ((Dsh ⟨C a b, hL⟩ : (T.stageField F T.numBlocks)) : Ω)‖
        ≤ Real.exp s * (Real.exp (-(s + τ + 1)) * ‖C a b‖) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = Real.exp (-(τ + 1)) * ‖C a b‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(τ + 1)) * maxNorm C := mul_le_mul_of_nonneg_left (entrywiseNormLE_maxNorm C a b) (Real.exp_pos _).le
  have t2 : EntrywiseNormLE (C * (A₁ - ā₁) - (A₂ - ā₂) * C) (max (maxNorm C * ρ) (ρ * maxNorm C)) :=
    (EntrywiseNormLE.mul (entrywiseNormLE_maxNorm C) ((entrywiseNormLE_maxNorm _).mono (le_max_left _ _)) hmC hρ0).sub
      (EntrywiseNormLE.mul ((entrywiseNormLE_maxNorm _).mono (le_max_right _ _)) (entrywiseNormLE_maxNorm C) hρ0 hmC)
  have t3 : EntrywiseNormLE (w • C.map Vf + (C * ā₁ - ā₂ * C) - Bf) ε := by
    refine hCerr.mono ?_
    calc ‖w‖ ^ (N + 1) = ‖w‖ ^ N * ‖w‖ := pow_succ _ _
      _ ≤ ‖w‖ ^ N * 1 := mul_le_mul_of_nonneg_left hwlt.le (pow_nonneg (norm_nonneg _) _)
      _ ≤ ε := by rw [mul_one]; exact hN.le
  have t4 : EntrywiseNormLE (Bf - B) ε := by
    intro i j
    simp only [Bf, Matrix.sub_apply, Matrix.of_apply]
    rw [norm_sub_rev]; exact (lt_of_lt_of_le (hbf i j) (min_le_left _ _)).le
  refine (((t1.add t2).add t3).add t4).mono ?_
  have hq1 : Real.exp (-(τ + 1)) * maxNorm C ≤ q₀ * maxNorm C :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hmC
  have hq2 : max (maxNorm C * ρ) (ρ * maxNorm C) ≤ q₀ * maxNorm C := by
    rw [mul_comm (maxNorm C) ρ, max_self]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hmC
  exact max_le (max_le (max_le (le_max_of_le_left hq1) (le_max_of_le_left hq2)) (le_max_right _ _))
    (le_max_right _ _)

end Foliation.AllRanks.Local.SplittingOperator
