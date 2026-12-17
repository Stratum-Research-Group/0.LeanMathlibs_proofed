import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.PBasisDistance
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

private lemma map_sub_smul_single_eq_vecMul_map {E H : Type u} [NormedField E] [NormedField H] (T : E →+* H) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) E) (v z : Fin m → E) (sg : E) (i0 : Fin m)
    (h : v - sg • (Pi.single i0 1 : Fin m → E) = Matrix.vecMul z M) :
    (fun l => T (v l)) - T sg • (Pi.single i0 1 : Fin m → H) = Matrix.vecMul (fun i => T (z i)) (M.map T) := by
  funext l
  have hl := congrFun h l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.map_apply] at hl ⊢
  have := congrArg T hl
  rw [map_sub, map_mul, map_sum] at this
  simp only [map_mul] at this
  rw [← this]
  congr 2
  by_cases hi : l = i0
  · subst hi; simp
  · simp [Pi.single_apply, hi]

theorem anchorDist_le_of_rowIdentity (p : ℕ) : AnchorDistLEOfRowIdentity.{u} p := by
  intro E _ _ κ _ F H _ _ T₁ T₂ c ze hT₁ hT₂ ha hc hN hze hrow b
  set i0 : Fin F.m := ⟨0, F.m_pos⟩ with hi0
  set v : Fin F.m → E := Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) with hv
  have hvT : ∀ l, T₁ (v l) = T₂ (v l) := by
    intro l
    rcases hsb : F.ssIdx b with l' | r
    · simp only [hv, hsb, Sum.elim_inl]
      by_cases h : l = l'
      · subst h; simp
      · simp [Pi.single_apply, h]
    · simp only [hv, hsb, Sum.elim_inr]; exact ha r l
  have h1 := map_sub_smul_single_eq_vecMul_map T₁ F.M v (ze b) (F.al (F.ss b)) i0 (hrow b)
  have h2 := map_sub_smul_single_eq_vecMul_map T₂ F.M v (ze b) (F.al (F.ss b)) i0 (hrow b)
  set M₁ := F.M.map T₁
  set M₂ := F.M.map T₂
  set z₁ : Fin F.m → H := fun i => T₁ (ze b i)
  set z₂ : Fin F.m → H := fun i => T₂ (ze b i)
  set e0 : Fin F.m → H := Pi.single i0 1
  have hdet : F.M.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular F.M (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.blockTriangular_of_isLowerTriangular (fun a c h => F.tri a c h))]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => (F.diag a).2
  have hdet2 : M₂.det ≠ 0 := by
    rw [show M₂.det = T₂ F.M.det from (RingHom.map_det T₂ F.M).symm]; exact (map_ne_zero T₂).mpr hdet
  have hu2 : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hdet2
  have he0M : Matrix.vecMul e0 M₂ = e0 := by
    simp only [e0]
    rw [Matrix.single_one_vecMul]
    funext l
    change T₂ (F.M i0 l) = (Pi.single i0 1 : Fin F.m → H) l
    by_cases h : l = i0
    · subst h; rw [F.M00]; simp
    · have hlt : i0 < l := by
        rcases lt_or_gt_of_ne h with h' | h'
        · exact absurd h' (by simp [Fin.lt_def, hi0])
        · exact h'
      rw [F.tri i0 l hlt, map_zero, Pi.single_apply, if_neg h]
  have he0I : Matrix.vecMul e0 M₂⁻¹ = e0 := by
    conv_lhs => rw [← he0M]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu2, Matrix.vecMul_one]
  have hdiff : (T₂ (F.al (F.ss b)) - T₁ (F.al (F.ss b))) • e0 = Matrix.vecMul z₁ M₁ - Matrix.vecMul z₂ M₂ := by
    rw [← h1, ← h2]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvT l]
    ring
  have hfin := congrArg (fun w => Matrix.vecMul w M₂⁻¹) hdiff
  rw [Matrix.smul_vecMul, he0I, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hu2, Matrix.vecMul_one] at hfin
  have h0 := congrFun hfin i0
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e0, Pi.single_eq_same, mul_one] at h0
  rw [h0]
  have hρ0 : 0 ≤ F.ρ := (norm_nonneg _).trans (hze b i0)
  have hzle : ∀ (T : E →+* H), (∀ x, ‖T x‖ = ‖x‖) → ∀ i, ‖T (ze b i)‖ ≤ F.ρ := fun T hT i => by
    rw [hT]; exact hze b i
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simp only [Matrix.vecMul, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hzle T₁ hT₁ l) (hN l i0) (norm_nonneg _) hρ0
  · rw [norm_neg]
    calc ‖z₂ i0‖ ≤ F.ρ := hzle T₂ hT₂ i0
      _ = F.ρ * 1 := (mul_one _).symm
      _ ≤ F.ρ * c := mul_le_mul_of_nonneg_left hc hρ0

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {m₀ r : ℕ}
  {M : Matrix (Fin m₀) (Fin m₀) G.E}

private lemma det_ne_zero_of_isFramed (hF : IsFramed G M) : M.det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular M (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.blockTriangular_of_isLowerTriangular (fun a c h => hF.1 a c h))]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  obtain ⟨c, hc, hM⟩ := hF.2 a
  rw [hM]; exact (map_ne_zero (G.ψ.comp (algebraMap P G.O))).mpr hc

private lemma hasPowerBoundedTransition_of_isFramed {s : ℝ} (hF : IsFramed G M) {H : Type u} [NormedField H]
    {S T : G.E →+* H} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β S T) {c : ℝ} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M S T c) (hcs : c ≤ s) (hs : 1 ≤ s) :
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.HasPowerBoundedTransition G M s S T ∧ Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.HasPowerBoundedTransition G M s T S := by
  have hlow : ∀ R : G.E →+* H, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsLowerTriangular (M.map R) := fun R a c h => by simp [hF.1 a c h]
  have hd : ∀ (R : G.E →+* H), (M.map R).det ≠ 0 := fun R => by
    rw [show (M.map R).det = R M.det from (RingHom.map_det R M).symm]
    exact (map_ne_zero R).mpr (det_ne_zero_of_isFramed hF)
  have hdiag : ∀ a, T (M a a) = S (M a a) := fun a => by
    obtain ⟨c, _, hM⟩ := hF.2 a; rw [hM]; exact (hA.2.1 c).symm
  exact ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_mul_inv_le_pow_of_isLowerTriangular (hlow T) (hlow S) (hd S) (fun a => hdiag a) (fun a c' => (hc.2 a c').1) hcs hs,
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_mul_inv_le_pow_of_isLowerTriangular (hlow S) (hlow T) (hd T) (fun a => (hdiag a).symm) (fun a c' => (hc.2 a c').2) hcs hs⟩

private lemma isAnchorLinked_of_isAdmissiblePair {b : Fin r → G.E} {s : ℝ} (An : GenericAnchor (p := p) G β) {H : Type u} [NormedField H]
    {S T : G.E →+* H} (h : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsAdmissiblePair G β M b s S T) : IsAnchorLinked An S T := by
  obtain ⟨d, hd0, hd1, hd⟩ := h.2.1
  refine ⟨fun i => by rw [An.al_s0]; exact h.1.2.2 (An.io i), d, hd1, fun c => ?_⟩
  calc ‖T (An.al c) - S (An.al c)‖ ≤ d * ‖An.al c‖ := hd _
    _ ≤ d * 1 := mul_le_mul_of_nonneg_left (An.al_le c) hd0
    _ = d := mul_one d

end

theorem separatedOfSeparatedAtOne_of_finiteSeparableCommonZeros {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) : SeparatedOfSeparatedAtOne k p := by
  intro j P _ _ _ G β hH An m₀ r M b hFr hWin _hRel hSep1
  have hbig := hH.big
  haveI : IsAlgClosed P := hbig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hon := hbig.onto
  have hM : M.det ≠ 0 := det_ne_zero_of_isFramed hFr
  obtain ⟨a₀, C₀, t₀, hC₀, ht₀, hW⟩ := hWin
  set s := Real.exp (t₀ / (m₀ + 1)) with hs_def
  have hs1 : 1 < s := by
    rw [hs_def, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have hsm : s ^ m₀ < Real.exp t₀ := by
    rw [hs_def, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, hs1, ?_⟩
  intro H _ _ _ T₁ T₂ d hd hPart hb hDl
  by_contra hne
  have hd0 : 0 ≤ d := by have := hPart.2 1; simpa using this
  have hT₁ : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hPart.1.1 x).1
  have hT₂ : ∀ x, ‖T₂ x‖ = ‖x‖ := fun x => (hPart.1.1 x).2
  have hE := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.charP_field G
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    exact hne (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_norm_sub_le_of_eq_on_basis G.opb T₂ T₁ (fun x => (hT₂ x).le) hd0 hd hPart.2 (fun m => m.elim0)).symm
  haveI : Nonempty (Fin j) := ⟨⟨0, hj0⟩⟩
  have h12 : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsAdmissiblePair G β M b s T₁ T₂ :=
    ⟨hPart.1, ⟨d, hd0, hd, hPart.2⟩, hb, hasPowerBoundedTransition_of_isFramed (s := s) hFr hPart.1 hDl le_rfl hs1.le⟩
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, -⟩ := hH.gen
  haveI : IsAlgClosed Q := hQ.ac
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.completeSpace_of_sphericallyComplete hQ.sph
  have hAdmissiblePairClosed : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsAdmissiblePair G β M b s A B →
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => A (G.ψ (G.u m))) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => B (G.ψ (G.u m))) → A = B := by
    intro L hcl A B hAB hoA hoB
    haveI : CompleteSpace L := hcl.completeSpace_coe
    haveI : CharP L p := charP_of_injective_ringHom A.injective p
    have hDl1 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M A B (Real.exp (C₀ * 0)) :=
      hW L A B 0 hAB.1 (isAnchorLinked_of_isAdmissiblePair An hAB) hAB.2.2.1 le_rfl
        (fun T hT x => by
          rcases hT with rfl | rfl
          · exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.existsUnique_pBasis_expansion hoA a₀ x
          · exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.existsUnique_pBasis_expansion hoB a₀ x)
        (s ^ m₀) hsm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.matrixDistanceLE_of_isAdmissiblePair hAB hs1.le)
    rw [mul_zero, Real.exp_zero] at hDl1
    obtain ⟨d', -, hd1', hd'⟩ := hAB.2.1
    exact hSep1 L A B d' hd1' ⟨hAB.1, hd'⟩ hAB.2.2.1 hDl1
  have hρ₀pos : 0 < Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.pBasisDist T₁ T₂ := by
    by_contra h; push Not at h; exact hne (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_pBasisDist_nonpos hT₂ h12 h)
  have hρ₀1 : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.pBasisDist T₁ T₂ < 1 := by
    refine Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.pBasisDist_lt fun m => (hPart.2 _).trans_lt ?_
    have := (G.opb.2 (fun _ => 0) (fun _ => 0)).2 m
    calc d * ‖G.ψ (G.u m)‖ ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
      _ < 1 := by linarith
  obtain ⟨π₀, hπ₀, -⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_norm_eq_embedding_algebraMap (G := G) hon hρ₀pos.le
  have hπ0 : 0 < ‖π₀‖ := by rw [hπ₀]; exact hρ₀pos
  have hπ1 : ‖π₀‖ < 1 := by rw [hπ₀]; exact hρ₀1
  letI nnf : NontriviallyNormedField G.E :=
    NontriviallyNormedField.ofNormNeOne ⟨π₀, norm_pos_iff.mp hπ0, hπ1.ne⟩
  have hβ21 : ∀ i, T₂ (G.ψ (β i)) = T₁ (G.ψ (β i)) := fun i => (hPart.1.2.2 i).symm
  have hzz := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.zero_differenceSystem_of_close β hT₁ π₀ hπ0 T₂ (fun x => (hT₂ x).le) hd0 hd hPart.2 hβ21
    (fun m => by rw [hπ₀]; exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_sub_le_pBasisDist T₁ T₂ m)
  set z : Fin j → H := fun m => (T₂ (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))) / T₁ π₀ with hz
  have hsep := (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.zeros_differenceSystem_finite_and_isSeparable β hT₁ hFZ hH.jc π₀ hπ0 hπ1).2 z hzz.1 hzz.2
  letI : Algebra G.E H := T₁.toAlgebra
  have hint : ∀ m, IsIntegral G.E (z m) := fun m => (hsep m).isIntegral
  obtain ⟨hcl, -⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.isClosed_and_isIntegral_subfieldAdjoin T₁ hT₁ z hint
  have hT₁π : T₁ π₀ ≠ 0 := by rw [← norm_pos_iff, hT₁]; exact hπ0
  have mem1 : ∀ x, T₁ x ∈ Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin T₁ z := fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
  have hT₂u : ∀ m, T₂ (G.ψ (G.u m)) ∈ Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin T₁ z := fun m => by
    have e : T₂ (G.ψ (G.u m)) = T₁ (G.ψ (G.u m)) + T₁ π₀ * z m := by
      simp only [hz]; field_simp; ring
    rw [e]
    exact Subfield.add_mem _ (mem1 _) (Subfield.mul_mem _ (mem1 _)
      (Subfield.subset_closure (Or.inr ⟨m, rfl⟩)))
  have hT₂L : ∀ x, T₂ x ∈ Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin T₁ z := fun x =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.mem_of_isClosed_of_norm_sub_le G.opb T₂ T₁ (fun x => (hT₂ x).le) hd0 hd hPart.2 (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin T₁ z) hcl mem1 hT₂u x
  obtain ⟨σ, hσ, -⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_isometric_lift_subfieldAdjoin T₁ hT₁ z ξ hξ hint
  have hL : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsAdmissiblePair G β M b s (T₁.codRestrict _ mem1) (T₂.codRestrict _ hT₂L) :=
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.isAdmissiblePair_of_comp_isometry_eq (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin T₁ z).subtype (fun y => rfl) hM h12 rfl rfl
  have hQrel := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.isAdmissiblePair_comp_isometry σ hσ hM hL
  have hneQ : σ.comp (T₁.codRestrict _ mem1) ≠ σ.comp (T₂.codRestrict _ hT₂L) := by
    intro h
    apply hne
    refine RingHom.ext fun x => ?_
    have := σ.injective (RingHom.congr_fun h x)
    exact congrArg Subtype.val this
  exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_isAdmissiblePair_of_isAlgClosed (G := G) (β := β) hFB hFZ hH.jc hon hM (by linarith) hAdmissiblePairClosed hQrel hneQ

theorem separated_of_separatedAtOne {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : SeparatedOfSeparatedAtOne k p :=
  separatedOfSeparatedAtOne_of_finiteSeparableCommonZeros Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.finiteSeparableCommonZeros (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.orthoPBasisPreservedBySeparableAdjoin p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
