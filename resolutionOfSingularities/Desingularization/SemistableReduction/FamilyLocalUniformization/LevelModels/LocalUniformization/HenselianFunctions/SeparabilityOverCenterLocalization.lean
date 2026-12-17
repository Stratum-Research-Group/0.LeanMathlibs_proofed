import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.IsometricExtensionOfPointCompFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralityOfEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set Polynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem localizationAtCenter_subset_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hg
  obtain ⟨h1', hh1, h2, hh2, hh21, rfl⟩ := hh
  have h20 : h2 ≠ 0 := by rintro rfl; simp at hh21
  have g20 : g2 ≠ 0 := by rintro rfl; simp at hg21
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω h1' = 1 := by
    have := h1; rw [map_div₀, hh21, div_one] at this; exact this
  have h10 : h1' ≠ 0 := by rintro rfl; simp at hw
  refine ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1', mul_mem hg2 hh1, by rw [map_mul, hg21, hw, one_mul], ?_⟩
  field_simp

theorem eval_map_apply {R S' : Type*} [CommRing R] [CommRing S'] (f : R →+* S') (P : Polynomial R) (x : R) :
    (P.map f).eval (f x) = f (P.eval x) := by rw [eval_map, eval₂_hom]

theorem point_apply_ne_zero_of_valuation_eq_one (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (y : S)
    (hy : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (y : Ω) = 1) : π y ≠ 0 := by
  intro h
  have hy0 : (y : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at hy; exact zero_ne_one hy
  have e : y * ⟨(y : Ω)⁻¹, hSinv _ y.2 hy⟩ = 1 := Subtype.ext (by simp [hy0])
  have := congrArg π e
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem isSeparable_of_mem_localizationAtCenter_sup_adjoin (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (F₀ : IntermediateField k Ω) (θ' : S) (hθsep : IsSeparable F₀ (π θ')) (C0 : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hC0S : C0 ≤ S)
    (hC0 : ∀ f (hf : f ∈ C0), π ⟨f, hC0S hf⟩ ∈ F₀) (z : S)
    (hz : (z : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (C0 ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {(θ' : Ω)})) : IsSeparable F₀ (π z) := by
  let E := IntermediateField.adjoin F₀ {π θ'}
  let U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    { carrier := {w | ∃ hw : w ∈ S, π ⟨w, hw⟩ ∈ E}
      mul_mem' := by
        rintro x y ⟨hx, hxL⟩ ⟨hy, hyL⟩
        refine ⟨S.mul_mem hx hy, ?_⟩
        show π (⟨x, hx⟩ * ⟨y, hy⟩) ∈ E
        rw [map_mul]; exact E.mul_mem hxL hyL
      add_mem' := by
        rintro x y ⟨hx, hxL⟩ ⟨hy, hyL⟩
        refine ⟨S.add_mem hx hy, ?_⟩
        show π (⟨x, hx⟩ + ⟨y, hy⟩) ∈ E
        rw [map_add]; exact E.add_mem hxL hyL
      algebraMap_mem' := fun c => ⟨S.algebraMap_mem c, by
        show π (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c) ∈ E
        rw [AlgHom.commutes]
        exact E.algebraMap_mem (algebraMap k F₀ (c : k))⟩ }
  have hC0U : C0 ≤ U := fun w hw => ⟨hC0S hw, E.algebraMap_mem ⟨_, hC0 w hw⟩⟩
  have hθU : (θ' : Ω) ∈ U := ⟨θ'.2, IntermediateField.subset_adjoin F₀ _ (Set.mem_singleton _)⟩
  have hsupU : C0 ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {(θ' : Ω)} ≤ U :=
    sup_le hC0U (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθU))
  obtain ⟨x, hx, y, hy, hy1, hzxy⟩ := hz
  obtain ⟨hxS, hxL⟩ := hsupU hx
  obtain ⟨hyS, hyL⟩ := hsupU hy
  have hy0 : π ⟨y, hyS⟩ ≠ 0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.point_apply_ne_zero_of_valuation_eq_one S hSinv π _ hy1
  have hy00 : y ≠ 0 := by intro h; rw [h, map_zero] at hy1; exact zero_ne_one hy1
  have e : z * ⟨y, hyS⟩ = ⟨x, hxS⟩ := Subtype.ext (by
    show (z : Ω) * y = x
    rw [hzxy]; field_simp)
  have e2 := congrArg π e
  rw [map_mul] at e2
  have hzE : π z ∈ E := by
    have : π z = π ⟨x, hxS⟩ / π ⟨y, hyS⟩ := by rw [← e2]; field_simp
    rw [this]; exact E.div_mem hxL hyL
  have hsepE : Algebra.IsSeparable F₀ E :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F₀ Ω).2 hθsep
  have h3 := Algebra.IsSeparable.isSeparable F₀ (⟨π z, hzE⟩ : E)
  unfold IsSeparable at h3 ⊢
  rw [show π z = algebraMap E Ω ⟨π z, hzE⟩ from rfl, minpoly.algebraMap_eq (algebraMap E Ω).injective]
  exact h3

theorem isSeparable_point_apply (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B))
    (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (F₀ : IntermediateField k Ω)
    (hB : ∀ (f : S), (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B → π f ∈ F₀) (z : S) : IsSeparable F₀ (π z) := by
  classical
  have hmem : ∀ f, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) → f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; exact hf
  have hz : (z : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) := by rw [← hS]; exact z.2
  obtain ⟨G, θ₀, θ, hm, hc, hθ₀, hGθ, hd, hdist, hzc⟩ := hz
  have hcR : ∀ i, G.coeff i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra B (hc i)
  have hcS : ∀ i, G.coeff i ∈ S := fun i => hmem _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization (hcR i))
  have hθS : θ ∈ S := hmem _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PrimitiveHenselRoot.mem_localHenselization_of_isHenselRoot ⟨hm, hcR, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra B hθ₀, hGθ, hd, hdist⟩)
  have hl : G ∈ Polynomial.lifts (S.val : S →+* Ω) :=
    (lifts_iff_coeff_lifts G).2 fun i => ⟨⟨G.coeff i, hcS i⟩, rfl⟩
  obtain ⟨GS, hGS, -, hGSm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  let θ' : S := ⟨θ, hθS⟩
  have hGS0 : GS.eval θ' = 0 := by
    apply Subtype.ext
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.eval_map_apply (S.val : S →+* Ω) GS θ'
    rw [hGS] at this
    simp only [AlgHom.coe_toRingHom] at this
    rw [show (S.val θ' : Ω) = θ from rfl, hGθ] at this
    exact this.symm
  have hdS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (((derivative GS).eval θ' : S) : Ω) = 1 := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.eval_map_apply (S.val : S →+* Ω) (derivative GS) θ'
    rw [← derivative_map, hGS] at this
    simp only [AlgHom.coe_toRingHom] at this
    rw [show (S.val θ' : Ω) = θ from rfl] at this
    rw [show (((derivative GS).eval θ' : S) : Ω) = S.val ((derivative GS).eval θ') from rfl, ← this]
    exact hd
  let Gπ := GS.map (π : S →+* Ω)
  have hθsep : IsSeparable F₀ (π θ') := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PrimitiveHenselRoot.isSeparable_of_simple_root (G := Gπ) (hGSm.map (π : S →+* Ω)) (fun i => ?_) ?_ ?_
    · rw [coeff_map]
      have h1 : ((GS.coeff i : S) : Ω) = G.coeff i := by rw [← hGS, coeff_map]; rfl
      exact ⟨⟨_, hB (GS.coeff i) (by rw [h1]; exact hcR i)⟩, rfl⟩
    · rw [show (π θ') = (π : S →+* Ω) θ' from rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.eval_map_apply, hGS0, map_zero]
    · rw [derivative_map, show (π θ') = (π : S →+* Ω) θ' from rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.eval_map_apply]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.point_apply_ne_zero_of_valuation_eq_one S hSinv π _ hdS
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isSeparable_of_mem_localizationAtCenter_sup_adjoin S hSinv π F₀ θ' hθsep (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) (fun w hw => hmem _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hw))
    (fun w hw => hB ⟨w, _⟩ hw) z hzc

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
