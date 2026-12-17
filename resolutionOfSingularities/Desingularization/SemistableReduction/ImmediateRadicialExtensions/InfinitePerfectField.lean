import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.PBasisDistance
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus
open Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

theorem of_infinite_perfectField_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparationExtendsBeyondOne k p := by
  intro j P _ _ _ G β hH m₀ r M b hFr hWin hSep1
  have hbig := hH.big
  haveI : IsAlgClosed P := hbig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hon := hbig.onto
  have hM : M.det ≠ 0 := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.det_ne_zero_of_isSeparableTriangularFrame k hFr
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
    ⟨hPart.1, ⟨d, hd0, hd, hPart.2⟩, hb, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasPowerBoundedTransition_of_isSeparableTriangularFrame (s := s) k hFr hPart.1 hDl le_rfl hs1.le⟩
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, -⟩ := hH.gen
  haveI : IsAlgClosed Q := hQ.ac
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.completeSpace_of_sphericallyComplete hQ.sph
  have hAdmissiblePairOnClosed : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.IsAdmissiblePair G β M b s A B →
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => A (G.ψ (G.u m))) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => B (G.ψ (G.u m))) → A = B := by
    intro L hcl A B hAB hoA hoB
    haveI : CompleteSpace L := hcl.completeSpace_coe
    haveI : CharP L p := charP_of_injective_ringHom A.injective p
    have hDl1 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M A B (Real.exp (C₀ * 0)) :=
      hW L A B 0 hAB.1 hAB.2.2.1 le_rfl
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
  exact Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_isAdmissiblePair_of_isAlgClosed (G := G) (β := β) hFB hFZ hH.jc hon hM (by linarith) hAdmissiblePairOnClosed hQrel hneQ

end Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus
