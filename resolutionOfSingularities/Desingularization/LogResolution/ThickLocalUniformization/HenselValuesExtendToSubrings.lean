import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesTransferDefs
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F]

theorem exists_isPresentedFunctionWithResidue_comap {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) : ∃ U : Finset A, a ∈ U ∧
    ∀ (B : Type u) [CommRing B] [Algebra κ B] (ev : B →+* A), (∀ c, ev (algebraMap κ B c) = algebraMap κ A c) →
      (↑U : Set A) ⊆ Set.range ev → ∀ b, ev b = a →
      ∃ f' : (B →+* F) → F, IsPresentedFunctionWithResidue κ (I.comap ev) f' b ∧ ∀ π, IsAdmissible I π → f' (π.comp ev) = f π := by
  classical
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := P.hJ
  refine ⟨insert a (insert u (z.coeffs ∪ Finset.univ.biUnion (fun j => (P.G j).coeffs) ∪ Finset.univ.image P.y₀)),
    by simp, fun B _ _ ev hc hU b hb => ?_⟩
  have hU' : ∀ x, x ∈ insert a (insert u (z.coeffs ∪ Finset.univ.biUnion (fun j => (P.G j).coeffs) ∪
    Finset.univ.image P.y₀)) → x ∈ Set.range ev := fun x hx => hU hx
  choose G' hG' using fun j => (mem_range_map_iff_coeffs_subset (f := ev) (x := P.G j)).2
    fun x hx => hU' x (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
                          exact Or.inr (Or.inr (Or.inl (Or.inr ⟨j, Finset.mem_univ _, hx⟩))))
  choose y' hy' using fun j => hU' (P.y₀ j) (by simp)
  obtain ⟨z', hz'⟩ := (mem_range_map_iff_coeffs_subset (f := ev) (x := z)).2
    fun x hx => hU' x (by simp only [Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inr (Or.inl (Or.inl hx))))
  obtain ⟨u', rfl⟩ := hU' u (by simp)
  have hv : (fun i => ev (Sum.elim y' (fun l => algebraMap κ B (P.φ l 0)) i)) =
      Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
    funext i; rcases i with i | l <;> simp [hc, hy']
  have ha : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) B, ev (aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) G) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (map ev G) := fun G => by rw [← aeval_map_apply_eq, hv]
  let P' : ImplicitPresentation κ (I.comap ev) :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := P.φ, G := G', y₀ := y'
      harg := fun l i => by rw [Ideal.mem_comap, hy']; exact P.harg l i
      hG := fun j => by rw [Ideal.mem_comap, ha, hG']; exact P.hG j
      hJ := by
        refine ⟨u', ?_⟩
        rw [Ideal.mem_comap, map_sub, map_mul, map_one, RingHom.map_det]
        convert hu using 4
        ext j c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul, ha,
          ← pderiv_map, hG', apply_ite ev, map_zero, hc] }
  let f' : (B →+* F) → F := fun ρ => if h : IsAdmissible (I.comap ev) ρ then
    eval₂ ρ (Sum.elim (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose (P'.seriesValue ρ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose)) z' else 0
  have key : ∀ ρ, IsAdmissible (I.comap ev) ρ → ∀ y, P'.IsSolutionAt ρ y → f' ρ = eval₂ ρ (Sum.elim y (P'.seriesValue ρ y)) z' := by
    intro ρ h y hy
    simp only [f', dif_pos h]
    rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose_spec hy]
  refine ⟨f', ⟨P', z', ?_, key⟩, fun π hπ => ?_⟩
  · show aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) z' - b ∈ I.comap ev
    rw [Ideal.mem_comap, map_sub, ha, hz', hb]; exact hz
  · obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
    have hφ : P'.seriesValue (π.comp ev) y = P.seriesValue π y := by
      funext l; simp only [ImplicitPresentation.seriesValue, RingHom.comp_apply, hc]; rfl
    have hy2 : P'.IsSolutionAt (π.comp ev) y := ⟨fun j => by
      rw [hφ, ← eval₂_map]; show eval₂ π _ (map ev (G' j)) = 0; rw [hG']; exact hy.1 j,
      fun c => by show ‖y c - π (ev (y' c))‖ < 1; rw [hy']; exact hy.2 c⟩
    rw [key _ ⟨fun c => hπ.1 _, fun c hc' => hπ.2 _ hc'⟩ y hy2, hφ, ← eval₂_map, hz', hfz π hπ y hy]

theorem exists_seq_tendsto_of_isHenselFunction [IsNoetherianRing A] {f : (A →+* F) → F} (hf : IsHenselFunction κ I f) :
    ∃ s : ℕ → A, ∀ π, IsAdmissible I π → Tendsto (fun n => π (s n)) atTop (𝓝 (f π)) := by
  obtain ⟨x, hx⟩ := AdicCompleteSolution.existsAdicCompletionRepresentative_of_complete (κ := κ) (F := F) I inferInstance f hf
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  refine ⟨s, fun π hπ => ?_⟩
  have hfg : I.FG := IsNoetherian.noetherian I
  rw [hx π hπ _ (ExtensionToCompletion.isCompletionExtension_extendToCompletion I π hπ hfg)]
  exact ExtensionToCompletion.tendsto_extendToCompletionFun_mk I π hπ hfg s

end Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

theorem henselValuesExtendToSubrings : HenselValuesExtendToSubrings.{u} := by
  classical
  rintro Ω _ _ _ _ κ R hR _ ⟨h, f, a, hf, rfl⟩
  letI := algebraOfLE h
  obtain ⟨U, haU, hU⟩ := LocalHenselization.exists_isPresentedFunctionWithResidue_comap hf
  refine ⟨U.image R.subtype, a, Finset.mem_image_of_mem _ haU, ?_,
    ((henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.2.2.2.1 f a hf _ (isAdmissible_normLtOneIdeal_subtype hR)).1, fun A hA hUA hz => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact y.2
  · letI := algebraOfLE hA
    letI := algebraOfLE (le_inf h hA)
    obtain ⟨f', hf', hff⟩ := hU (R ⊓ A : Subring Ω) (Subring.inclusion inf_le_left) (fun _ => rfl)
      (fun x hx => ⟨⟨x, x.2, hUA (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))⟩, rfl⟩) ⟨a, a.2, hz⟩ rfl
    refine ⟨_, isPresentedFunctionWithResidue_comp (I' := normLtOneIdeal A) (RingHom.id κ) (Subring.inclusion inf_le_right) (fun _ => rfl)
      (fun b hb => Ideal.subset_span ?_) hf', hff _ (isAdmissible_normLtOneIdeal_subtype hR)⟩
    exact (mem_normLtOneIdeal_iff hR _).1 hb

end Desingularization.LogResolution.ThickLocalUniformization
