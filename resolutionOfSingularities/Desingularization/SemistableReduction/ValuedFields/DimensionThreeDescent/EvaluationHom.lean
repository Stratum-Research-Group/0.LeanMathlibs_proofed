import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DistinguishedSubmodule
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice

variable {p : ℕ}

theorem mvPolynomial_eval₂Hom_eq {K R : Type u} [CommRing K] [CommRing R] (k : K →+* R) {e : ℕ} (s₁ : Fin e → K)
    (G : MvPolynomial (Fin e) K) :
    MvPolynomial.eval (fun i => k (s₁ i)) (MvPolynomial.map k G) = k (MvPolynomial.eval s₁ G) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem polynomial_eval₂Hom_eq {K R : Type u} [CommRing K] [CommRing R] (k : K →+* R) (x : K)
    (q : Polynomial K) : (q.map k).eval (k x) = k (q.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem not_within_of (hNW : WindowCondition.{u} p) {Kb M1 : Type u} [NormedField Kb] [IsUltrametricDist Kb]
    [NormedField M1] [IsUltrametricDist M1] [CharP M1 p]
    (K'' K1 : Subfield Kb) (f : K1 →+* M1) (hf : ∀ x, ‖f x‖ = ‖x‖) (hclo : IsClosed (Set.range f))
    (j e : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (θ : Kb) (g : Polynomial Kb)
    (hK'' : K'' ≤ K1) (hs : ∀ i, s i ∈ K1) (hθ : θ ∈ K1)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'')
    (hvals : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'', y ^ p ^ e = x)
    (hu : IsOrthogonalBasis p u'')
    (hG : ∀ G : MvPolynomial (Fin e) Kb, (∀ I, G.coeff I ∈ K'') → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hopb : IsOrthogonalBasis p (Sum.elim (fun a => f ⟨u'' a, hK'' (u'' a).2⟩) (fun i => f ⟨s i, hs i⟩)))
    (hmon : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K'' ⊔ Subfield.closure (Set.range s) ∧ ‖g.coeff i‖ ≤ 1)
    (hev : g.eval θ = 0) (hder : ‖(Polynomial.derivative g).eval θ‖ = 1)
    (hK1 : (K1 : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield Kb) : Set Kb))
    (himm : ∀ x : M1, x ≠ 0 → ∃ c ∈ f.fieldRange, ‖x - c‖ < ‖x‖) :
    numWindows p f.fieldRange := by
  set K'M := sublattice K1 f K'' with hK'M
  let φ : K'' →+* K'M := (f.comp (Subfield.inclusion hK'')).codRestrict K'M
    (fun x => mem_lattice x.2 (hK'' x.2))
  have hφs : Function.Surjective φ := by
    rintro ⟨y, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => hf _
  have hsphM : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K'M := sphericallyComplete_of_equiv φ hφs
    (fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφn]) hsph
  have hvalsM : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'M, ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K'M, y ^ p ^ e = x := by
    intro r hr
    obtain ⟨x, hx, hxr, hroot⟩ := hvals r hr
    refine ⟨f ⟨x, hK'' hx⟩, mem_lattice hx _, by rw [hf]; exact hxr, fun e' => ?_⟩
    obtain ⟨y, hy, hye⟩ := hroot e'
    exact ⟨f ⟨y, hK'' hy⟩, mem_lattice hy _, by rw [← map_pow]; congr 1; exact Subtype.ext hye⟩
  let uM : Fin j → K'M := fun a => φ (u'' a)
  have huM : IsOrthogonalBasis p uM := isOrthonormalBasis_map φ hφs hφn u'' hu
  let sM : Fin e → M1 := fun i => f ⟨s i, hs i⟩
  let θM : M1 := f ⟨θ, hθ⟩
  have hCoeffMemFieldRange : ∀ G : MvPolynomial (Fin e) M1, (∀ I, G.coeff I ∈ K'M) → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval sM G‖ := by
    intro G hGc I
    have hr : G ∈ Set.range (MvPolynomial.map f) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact lattice_le_range K'' (hGc n)
    obtain ⟨G₁, rfl⟩ := hr
    have h0 := hG (MvPolynomial.map K1.subtype G₁) (fun I' => by
      rw [MvPolynomial.coeff_map]
      have := hGc I'
      rw [MvPolynomial.coeff_map] at this
      exact (lattice_iff _).1 this) I
    rw [MvPolynomial.coeff_map, hf]
    rw [MvPolynomial.coeff_map] at h0
    have e1 : MvPolynomial.eval sM (MvPolynomial.map f G₁) =
        f (MvPolynomial.eval (fun i => (⟨s i, hs i⟩ : K1)) G₁) := mvPolynomial_eval₂Hom_eq f _ G₁
    have e2 := mvPolynomial_eval₂Hom_eq K1.subtype (fun i => (⟨s i, hs i⟩ : K1)) G₁
    have hs' : (fun i => K1.subtype (⟨s i, hs i⟩ : K1)) = s := funext fun i => rfl
    rw [hs'] at e2
    rw [e1, hf]; rw [e2] at h0; exact h0
  have hlift : g ∈ Polynomial.lifts K1.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn : g.coeff n ∈ K1 := by
      refine (sup_le hK'' ?_ : K'' ⊔ Subfield.closure (Set.range s) ≤ K1) (hco n).1
      rw [Subfield.closure_le]; rintro _ ⟨i, rfl⟩; exact hs i
    exact ⟨⟨g.coeff n, hn⟩, rfl⟩
  obtain ⟨g₁, hg₁, -, hm₁⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  have hc₁ : ∀ i, ((g₁.coeff i : K1) : Kb) = g.coeff i := fun i => by
    rw [← hg₁, Polynomial.coeff_map]; rfl
  have hev₁ : ∀ q : Polynomial K1, ((q.eval ⟨θ, hθ⟩ : K1) : Kb) = (q.map K1.subtype).eval θ :=
    fun q => (polynomial_eval₂Hom_eq K1.subtype ⟨θ, hθ⟩ q).symm
  have hW1 : K'' ⊔ Subfield.closure (Set.range s) ≤ distinguishedSubmodule K1 f (K'M ⊔ Subfield.closure (Set.range sM)) := by
    refine sup_le (fun x hx => mem_reductionSubmodule.2 ⟨hK'' hx, (le_sup_left : K'M ≤ _) (mem_lattice hx _)⟩) ?_
    rw [Subfield.closure_le]; rintro _ ⟨i, rfl⟩
    exact mem_reductionSubmodule.2 ⟨hs i, (le_sup_right : Subfield.closure _ ≤ _) (Subfield.subset_closure ⟨i, rfl⟩)⟩
  have hW2 : K'' ⊔ Subfield.closure (insert θ (Set.range s)) ≤
      distinguishedSubmodule K1 f (K'M ⊔ Subfield.closure (insert θM (Set.range sM))) := by
    refine sup_le (fun x hx => mem_reductionSubmodule.2 ⟨hK'' hx, (le_sup_left : K'M ≤ _) (mem_lattice hx _)⟩) ?_
    rw [Subfield.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact mem_reductionSubmodule.2 ⟨hθ, (le_sup_right : Subfield.closure _ ≤ _)
        (Subfield.subset_closure (Set.mem_insert _ _))⟩
    · exact mem_reductionSubmodule.2 ⟨hs i, (le_sup_right : Subfield.closure _ ≤ _)
        (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩
  have hY : K'M ⊔ Subfield.closure (insert θM (Set.range sM)) ≤ f.fieldRange := by
    refine sup_le (lattice_le_range K'') ?_
    rw [Subfield.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hclM := range_eq_closure hf hclo _ hK1 _ hW2 hY
  have hDistReductionFieldRange := hNW M1 K'M f.fieldRange hsphM hvalsM j e uM sM θM (g₁.map f) huM hCoeffMemFieldRange hopb
    (hm₁.map f)
    (fun i => by
      rw [Polynomial.coeff_map, hf]
      refine ⟨?_, by show ‖((g₁.coeff i : K1) : Kb)‖ ≤ 1; rw [hc₁]; exact (hco i).2⟩
      obtain ⟨h, hYi⟩ := mem_reductionSubmodule.1 (hW1 (hco i).1)
      have : (⟨g.coeff i, h⟩ : K1) = g₁.coeff i := Subtype.ext (hc₁ i).symm
      rw [← this]; exact hYi)
    (by
      show (g₁.map f).eval (f ⟨θ, hθ⟩) = 0
      rw [polynomial_eval₂Hom_eq]
      have : (g₁.eval ⟨θ, hθ⟩ : K1) = 0 := Subtype.ext (by rw [hev₁, hg₁, hev]; rfl)
      rw [this, map_zero])
    (by
      show ‖(Polynomial.derivative (g₁.map f)).eval (f ⟨θ, hθ⟩)‖ = 1
      rw [Polynomial.derivative_map, polynomial_eval₂Hom_eq, hf]
      show ‖(((Polynomial.derivative g₁).eval ⟨θ, hθ⟩ : K1) : Kb)‖ = 1
      rw [hev₁, ← Polynomial.derivative_map, hg₁]; exact hder)
    hclM himm
  intro N c d α h1 h2 ξ h3 h4
  exact hDistReductionFieldRange N c d α h1 h2 ξ h3 h4

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice
