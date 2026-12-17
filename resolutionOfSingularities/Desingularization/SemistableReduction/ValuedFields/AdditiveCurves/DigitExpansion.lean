import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SphericalCompleteness
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

theorem exists_digit_expansion {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : FiniteZeros.{u}) (hFB : firstBreak.{u} p) : ExistsReduction k p := by
  intro j P _ _ _ G β hH m₀ r M b hFr hWin hSep1
  have hbig := hH.big
  haveI : IsAlgClosed P := hbig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hon := hbig.onto
  have hM : M.det ≠ 0 := isFramed_det k hFr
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
  have hE := charP_residueField G
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    exact hne (unique G.opb T₂ T₁ (fun x => (hT₂ x).le) hd0 hd hPart.2 (fun m => m.elim0)).symm
  haveI : Nonempty (Fin j) := ⟨⟨0, hj0⟩⟩
  have h12 : Relation G β M b s T₁ T₂ :=
    ⟨hPart.1, ⟨d, hd0, hd, hPart.2⟩, hb, isFramed_nearby (s := s) k hFr hPart.1 hDl le_rfl hs1.le⟩
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, -⟩ := hH.gen
  haveI : IsAlgClosed Q := hQ.ac
  haveI : CompleteSpace Q := complete_of_sphericallyComplete hQ.sph
  have hRelationClosedSubfield : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, Relation G β M b s A B →
      IsOrthogonalBasis p (fun m => A (G.ψ (G.u m))) → IsOrthogonalBasis p (fun m => B (G.ψ (G.u m))) → A = B := by
    intro L hcl A B hAB hoA hoB
    haveI : CompleteSpace L := hcl.completeSpace_coe
    haveI : CharP L p := charP_of_injective_ringHom A.injective p
    have hDl1 : LengthLe G M A B (Real.exp (C₀ * 0)) :=
      hW L A B 0 hAB.1 hAB.2.2.1 le_rfl
        (fun T hT x => by
          rcases hT with rfl | rfl
          · exact exponent_mem_interval hoA a₀ x
          · exact exponent_mem_interval hoB a₀ x)
        (s ^ m₀) hsm (relation_of_le hAB hs1.le)
    rw [mul_zero, Real.exp_zero] at hDl1
    obtain ⟨d', -, hd1', hd'⟩ := hAB.2.1
    exact hSep1 L A B d' hd1' ⟨hAB.1, hd'⟩ hAB.2.2.1 hDl1
  have hρ₀pos : 0 < finiteDifference T₁ T₂ := by
    by_contra h; push Not at h; exact hne (eq_of_distance hT₂ h12 h)
  have hρ₀1 : finiteDifference T₁ T₂ < 1 := by
    refine distance_lt fun m => (hPart.2 _).trans_lt ?_
    have := (G.opb.2 (fun _ => 0) (fun _ => 0)).2 m
    calc d * ‖G.ψ (G.u m)‖ ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
      _ < 1 := by linarith
  obtain ⟨π₀, hπ₀, -⟩ := exists_uniformizer (G := G) hon hρ₀pos.le
  have hπ0 : 0 < ‖π₀‖ := by rw [hπ₀]; exact hρ₀pos
  have hπ1 : ‖π₀‖ < 1 := by rw [hπ₀]; exact hρ₀1
  letI nnf : NontriviallyNormedField G.E :=
    NontriviallyNormedField.ofNormNeOne ⟨π₀, norm_pos_iff.mp hπ0, hπ1.ne⟩
  have hβ21 : ∀ i, T₂ (G.ψ (β i)) = T₁ (G.ψ (β i)) := fun i => (hPart.1.2.2 i).symm
  have hzz := point_zero β hT₁ π₀ hπ0 T₂ (fun x => (hT₂ x).le) hd0 hd hPart.2 hβ21
    (fun m => by rw [hπ₀]; exact le_distance T₁ T₂ m)
  set z : Fin j → H := fun m => (T₂ (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))) / T₁ π₀ with hz
  have hsep := (finite_of_separable β hT₁ hFZ hH.jc π₀ hπ0 hπ1).2 z hzz.1 hzz.2
  letI : Algebra G.E H := T₁.toAlgebra
  have hint : ∀ m, _root_.IsIntegral G.E (z m) := fun m => (hsep m).isIntegral
  obtain ⟨hcl, -⟩ := adjoin_integrallyClosed T₁ hT₁ z hint
  have hT₁π : T₁ π₀ ≠ 0 := by rw [← norm_pos_iff, hT₁]; exact hπ0
  have mem1 : ∀ x, T₁ x ∈ adjoin T₁ z := fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
  have hT₂u : ∀ m, T₂ (G.ψ (G.u m)) ∈ adjoin T₁ z := fun m => by
    have e : T₂ (G.ψ (G.u m)) = T₁ (G.ψ (G.u m)) + T₁ π₀ * z m := by
      simp only [hz]; field_simp; ring
    rw [e]
    exact Subfield.add_mem _ (mem1 _) (Subfield.mul_mem _ (mem1 _)
      (Subfield.subset_closure (Or.inr ⟨m, rfl⟩)))
  have hT₂L : ∀ x, T₂ x ∈ adjoin T₁ z := fun x =>
    mem_of_close G.opb T₂ T₁ (fun x => (hT₂ x).le) hd0 hd hPart.2 (adjoin T₁ z) hcl mem1 hT₂u x
  obtain ⟨σ, hσ, -⟩ := adjoin_lift T₁ hT₁ z ξ hξ hint
  have hL : Relation G β M b s (T₁.codRestrict _ mem1) (T₂.codRestrict _ hT₂L) :=
    relation_comap_iff (adjoin T₁ z).subtype (fun y => rfl) hM h12 rfl rfl
  have hQrel := relation_map σ hσ hM hL
  have hneQ : σ.comp (T₁.codRestrict _ mem1) ≠ σ.comp (T₂.codRestrict _ hT₂L) := by
    intro h
    apply hne
    refine RingHom.ext fun x => ?_
    have := σ.injective (RingHom.congr_fun h x)
    exact congrArg Subtype.val this
  exact decomposition_quotient (G := G) (β := β) hFB hFZ hH.jc hon hM (by linarith) hRelationClosedSubfield hQrel hneQ

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
