import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monic_minpoly_map_dvd_of_isIntegral {K : IntermediateField k Ω} (C : ValuationChart w K) {x : Ω} (hx : IsIntegral C.R x) :
    ∃ p : Polynomial C.R, p.Monic ∧ (minpoly K x).map (algebraMap K Ω) ∣ p.map (algebraMap C.R Ω) := by
  obtain ⟨p, hpm, hp⟩ := hx
  set P := p.map (algebraMap C.R Ω) with hP
  have hl : P ∈ lifts (algebraMap K Ω) := by
    rw [lifts_iff_coeff_lifts]; intro n
    have hn : P.coeff n ∈ C.R := by rw [hP, coeff_map]; exact (p.coeff n).2
    exact ⟨⟨P.coeff n, C.mem_field_of_mem_ring hn⟩, rfl⟩
  obtain ⟨PK, hPK⟩ := (mem_lifts P).1 hl
  have hdvd : minpoly K x ∣ PK := minpoly.dvd K x (by rw [aeval_def, ← eval_map, hPK, hP, eval_map]; exact hp)
  have := Polynomial.map_dvd (algebraMap K Ω) hdvd
  rw [hPK, hP] at this
  exact ⟨p, hpm, this⟩

theorem isIntegral_of_aeval_minpoly_eq_zero {K : IntermediateField k Ω} (C : ValuationChart w K) {x y : Ω} (hx : IsIntegral C.R x)
    (hy : aeval y (minpoly K x) = 0) : IsIntegral C.R y := by
  obtain ⟨p, hpm, q, hq⟩ := exists_monic_minpoly_map_dvd_of_isIntegral C hx
  refine ⟨p, hpm, ?_⟩
  have h1 : eval y ((minpoly K x).map (algebraMap K Ω)) = 0 := by rw [eval_map, ← aeval_def, hy]
  have := congrArg (eval y) hq
  rw [eval_mul, h1, zero_mul, eval_map] at this
  exact this

variable [IsAlgClosed Ω]

theorem isHenselRoot_minpoly_and_adjoin_eq (hN : ChartRingsNormal k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    (L : IntermediateField K Ω) [FiniteDimensional K L] [Algebra.IsSeparable K L] (θ : L)
    (hint : IsIntegral C.R (θ : Ω)) (h1 : w ((θ : Ω) - 1) < 1)
    (hσ : ∀ σ : L →ₐ[K] Ω, σ ≠ L.val → w (σ θ) < 1) :
    IsHenselRoot w C.R ((minpoly K (θ : Ω)).map (algebraMap K Ω)) 1 θ ∧ K⟮(θ : Ω)⟯ = L := by
  classical
  have hθ1 : w (θ : Ω) = 1 := by
    have : (θ : Ω) = 1 + ((θ : Ω) - 1) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h1), map_one]
  have hsepL : IsSeparable K θ := Algebra.IsSeparable.isSeparable K θ
  have hmin : minpoly K (θ : Ω) = minpoly K θ := minpoly.algHom_eq L.val L.val.injective θ
  have hsep : IsSeparable K (θ : Ω) := by unfold IsSeparable; rw [hmin]; exact hsepL
  have hintK : IsIntegral K (θ : Ω) := hsep.isIntegral
  have hsplits : ∀ s : L, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K Ω)).Splits :=
    fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩
  have hroot : ∀ β : Ω, aeval β (minpoly K (θ : Ω)) = 0 → β ≠ θ → w β < 1 := by
    intro β hβ hne
    rw [hmin] at hβ
    obtain ⟨σ, hσθ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hsplits hβ
    have : σ ≠ L.val := by rintro rfl; exact hne hσθ.symm
    rw [← hσθ]; exact hσ σ this
  set G := (minpoly K (θ : Ω)).map (algebraMap K Ω) with hG
  have hGm : G.Monic := (minpoly.monic hintK).map _
  have hGc : ∀ i, G.coeff i ∈ C.R := fun i => by
    obtain ⟨p, hpm, hdvd⟩ := exists_monic_minpoly_map_dvd_of_isIntegral C hint
    have := Polynomial.isIntegral_coeff_of_dvd p G hpm hGm hdvd i
    rw [hG, coeff_map] at this ⊢
    exact hN K C _ ((minpoly K (θ : Ω)).coeff i).2 this
  have hGθ : G.eval (θ : Ω) = 0 := by rw [hG, eval_map, ← aeval_def, minpoly.aeval]
  have hGsep : G.Separable := (show (minpoly K (θ : Ω)).Separable from hsep).map
  have hroots : (G.roots.map fun a => X - Polynomial.C a).prod = G :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGm IsAlgClosed.card_roots_eq_natDegree
  have hmem : (θ : Ω) ∈ G.roots := (mem_roots hGm.ne_zero).2 hGθ
  have hd : (derivative G).eval (θ : Ω) = ((G.roots.erase θ).map fun a => (θ : Ω) - a).prod := by
    conv_lhs => rw [← hroots]
    exact eval_multiset_prod_X_sub_C_derivative hmem
  have hnd : G.roots.Nodup := nodup_roots hGsep
  have hd1 : w ((derivative G).eval (θ : Ω)) = 1 := by
    rw [hd, map_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨hne, ha'⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 ha
    have har : aeval a (minpoly K (θ : Ω)) = 0 := by
      have := (mem_roots hGm.ne_zero).1 ha'
      rwa [IsRoot, hG, eval_map, ← aeval_def] at this
    have := hroot a har hne
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hθ1]; exact this), hθ1]
  refine ⟨⟨hGm, hGc, C.R.one_mem, hGθ, hd1, h1⟩, ?_⟩
  have htop : K⟮θ⟯ = (⊤ : IntermediateField K L) := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval K Ω (fun x => IsAlgClosed.splits _) θ L.val).2
      fun ψ hψ => ?_
    by_contra hne
    have := hσ ψ (Ne.symm hne)
    rw [← hψ] at this
    change w (θ : Ω) < 1 at this
    rw [hθ1] at this; exact lt_irrefl _ this
  refine le_antisymm (by rw [adjoin_simple_le_iff]; exact θ.2) fun x hx => ?_
  have h1 : (⟨x, hx⟩ : L) ∈ K⟮θ⟯ := htop ▸ IntermediateField.mem_top
  have h2 : L.val ⟨x, hx⟩ ∈ (K⟮θ⟯).map L.val := by
    rw [← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, h1, rfl⟩
  rw [adjoin_map, Set.image_singleton] at h2
  exact h2

end PrimitiveHenselRoot
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
