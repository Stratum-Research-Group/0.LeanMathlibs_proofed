import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F]

theorem exists_finite_isPresentedFunctionWithResidue_comap {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) :
    ∃ S : Set A, S.Finite ∧ ∀ (B : Type u) [CommRing B] [Algebra κ B] (ev : B →+* A),
      (∀ c, ev (algebraMap κ B c) = algebraMap κ A c) → (S ⊆ Set.range ev) →
      ∃ (f' : (B →+* F) → F) (b : B), IsPresentedFunctionWithResidue κ (I.comap ev) f' b ∧ ev b = a ∧
        ∀ π, IsAdmissible I π → f' (π.comp ev) = f π := by
  classical
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := P.hJ
  refine ⟨{a, u} ∪ Set.range P.y₀ ∪ (⋃ j, ((P.G j).coeffs : Set A)) ∪ (z.coeffs : Set A), ?_, ?_⟩
  · refine ((((Set.toFinite _).union (Set.finite_range _)).union ?_).union (Finset.finite_toSet _))
    exact Set.finite_iUnion fun j => Finset.finite_toSet _
  intro B _ _ ev hc hS
  have hlift : ∀ x ∈ ({a, u} ∪ Set.range P.y₀ ∪ (⋃ j, ((P.G j).coeffs : Set A)) ∪ (z.coeffs : Set A)),
      ∃ b, ev b = x := fun x hx => hS hx
  obtain ⟨b₀, hb₀⟩ := hlift a (by simp)
  obtain ⟨u', hu'⟩ := hlift u (by simp)
  choose y' hy' using fun j => hlift (P.y₀ j) (by simp)
  have hGl : ∀ j, P.G j ∈ Set.range (map ev : MvPolynomial (Fin P.m ⊕ Fin P.r) B → _) := fun j =>
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => hS (by
      refine Or.inl (Or.inr ?_)
      exact Set.mem_iUnion.2 ⟨j, hx⟩)
  choose G' hG' using hGl
  obtain ⟨z', hz'⟩ : z ∈ Set.range (map ev : MvPolynomial (Fin P.m ⊕ Fin P.r) B → _) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => hS (Or.inr hx)
  have hv : (fun i => ev (Sum.elim y' (fun l => algebraMap κ B (P.φ l 0)) i)) =
      Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
    funext i; rcases i with i | l <;> simp [hc, hy']
  have ha : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) B, ev (aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) G) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (map ev G) := fun G => by
    rw [← Desingularization.LogResolution.ThickLocalUniformization.henselValues.aeval_map_apply_eq, hv]
  let P' : ImplicitPresentation κ (I.comap ev) :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := P.φ, G := G', y₀ := y'
      harg := fun l i => by rw [Ideal.mem_comap, hy']; exact P.harg l i
      hG := fun j => by rw [Ideal.mem_comap, ha, hG']; exact P.hG j
      hJ := by
        refine ⟨u', ?_⟩
        rw [Ideal.mem_comap, map_sub, map_mul, map_one, RingHom.map_det, hu']
        convert hu using 4
        ext j c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul, ha,
          ← pderiv_map, hG', apply_ite ev, map_zero, hc] }
  let f' : (B →+* F) → F := fun ρ => if h : IsAdmissible (I.comap ev) ρ then
    eval₂ ρ (Sum.elim (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose (P'.seriesValue ρ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose)) z'
    else 0
  have key : ∀ ρ, IsAdmissible (I.comap ev) ρ → ∀ y, P'.IsSolutionAt ρ y → f' ρ = eval₂ ρ (Sum.elim y (P'.seriesValue ρ y)) z' := by
    intro ρ h y hy
    simp only [f', dif_pos h]
    rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose_spec hy]
  refine ⟨f', b₀, ⟨P', z', ?_, key⟩, hb₀, fun π hπ => ?_⟩
  · show aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) z' - b₀ ∈ I.comap ev
    rw [Ideal.mem_comap, map_sub, ha, hz', hb₀]; exact hz
  · obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
    have hφ : P'.seriesValue (π.comp ev) y = P.seriesValue π y := by
      funext l; simp only [ImplicitPresentation.seriesValue, RingHom.comp_apply, hc]; rfl
    have hy2 : P'.IsSolutionAt (π.comp ev) y := ⟨fun j => by
      rw [hφ, ← eval₂_map]; show eval₂ π _ (map ev (G' j)) = 0; rw [hG']; exact hy.1 j,
      fun c => by show ‖y c - π (ev (y' c))‖ < 1; rw [hy']; exact hy.2 c⟩
    rw [key _ ⟨fun c => hπ.1 _, fun c hc' => hπ.2 _ hc'⟩ y hy2, hφ, ← eval₂_map, hz', hfz π hπ y hy]

end

section
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction
variable {K : Type u} [Field K] {F : Type u} [NormedField F]

theorem isPresentedFunctionWithResidue_mvPolynomial_iff {γ : Subfield K} {R : Subring K} (hγ : IsFFiniteSubfield γ) (h : γ.toSubring ≤ R) {σ : Type}
    [Algebra γ (MvPolynomial σ R)] (ha : ∀ c : γ, algebraMap γ (MvPolynomial σ R) c = C ⟨c, h c.2⟩)
    {I : Ideal (MvPolynomial σ R)} {f : (MvPolynomial σ R →+* F) → F} {a} :
    Desingularization.LogResolution.PushedBall.IsPresentedFunctionWithResidue ((groundIn γ R).map C) I f a ↔ HenselianFunctions.IsPresentedFunctionWithResidue γ I f a :=
  ⟨overField_of_ground_le_range γ (by rintro _ ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, ha _⟩),
    of_overField_of_range_le_ground (κ := γ) ((isGround_map_iff _ (C_injective _ _)).2 ((isGround_groundIn_iff h).2 hγ)) fun c => ⟨⟨c, h c.2⟩, c.2, (ha c).symm⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership
