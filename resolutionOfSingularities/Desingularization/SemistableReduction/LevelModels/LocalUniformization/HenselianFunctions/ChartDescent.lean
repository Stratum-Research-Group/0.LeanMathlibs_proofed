import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MinDegreeDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialPropertiesOfAdmissibleBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_subalgebra_coe_eq_localHenselization (hL : ChartHenselizationIsLocalIdempotent k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K) :
    ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω, (S : Set Ω) = localHenselization w C.R ∧ C.R ≤ S ∧ ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω, B ≤ S → localizationAtCenterSubalgebra w B ≤ S := by
  obtain ⟨⟨S, hS, hRS, -, hinv⟩, -⟩ := hL K C
  refine ⟨S, hS, hRS, fun B hB => ?_⟩
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hB hg) (hinv _ (hB hh) h1)

noncomputable def imageOfMemGenerators {K : IntermediateField k Ω} (ϑ : K →ₐ[k] Ω) (t : Finset Ω) : Finset Ω := by
  classical exact (t.subtype (· ∈ K)).image ϑ

theorem mem_imageOfMemGenerators {K : IntermediateField k Ω} (ϑ : K →ₐ[k] Ω) (t : Finset Ω) (x : Ω) :
    x ∈ imageOfMemGenerators ϑ t ↔ ∃ y : K, (y : Ω) ∈ t ∧ ϑ y = x := by
  classical
  unfold imageOfMemGenerators
  simp only [Finset.mem_image, Finset.mem_subtype]

theorem map_mem_algebraAdjoin_imageOfMemGenerators {K : IntermediateField k Ω} (ϑ : K →ₐ[k] Ω) (t : Finset Ω) (ht : (t : Set Ω) ⊆ K) (g : K)
    (hg : (g : Ω) ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (t : Set Ω)) :
    ϑ g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) ((imageOfMemGenerators ϑ t : Finset Ω) : Set Ω) := by
  classical
  set T : Set K := {x | (x : Ω) ∈ t} with hT
  have hvT : K.val '' T = t := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, ht hx⟩, hx, rfl⟩
  have h1 : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).map (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) =
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (t : Set Ω) := by
    rw [AlgHom.map_adjoin]
    exact congrArg _ hvT
  rw [← h1] at hg
  obtain ⟨g', hg', hgg'⟩ := Subalgebra.mem_map.1 hg
  have : g' = g := Subtype.ext hgg'
  subst this
  have h2 : ϑ g' ∈ (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) := Subalgebra.mem_map.2 ⟨g', hg', rfl⟩
  rw [AlgHom.map_adjoin] at h2
  refine Algebra.adjoin_mono ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_imageOfMemGenerators ϑ t _).2 ⟨x, hx, rfl⟩

theorem mem_adjoin_of_mem_algebraAdjoin {s : Set Ω} {x : Ω} (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) s) : x ∈ adjoin k s :=
  (Algebra.adjoin_le (S := (adjoin k s).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) fun y hy => subset_adjoin k s hy) hx

theorem adjoin_eq_of_isAffineModel {K : IntermediateField k Ω} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hA : IsAffineModel w K A) {t : Finset Ω}
    (ht : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (t : Set Ω) = A) : adjoin k (t : Set Ω) = K := by
  apply le_antisymm
  · rw [adjoin_le_iff]; intro x hx
    exact hA.le_restrictScalars (ht ▸ Algebra.subset_adjoin hx)
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    have hle : ∀ x ∈ A, x ∈ adjoin k (t : Set Ω) := fun x hx => mem_adjoin_of_mem_algebraAdjoin (w := w) (by rw [ht]; exact hx)
    exact div_mem (hle _ hg) (hle _ hh)

end PrimitiveHenselRoot
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem chartDescendsAlongEmbedding_of_henselization_of_descentChart (hP : HenselizationHasPrimitiveHenselRoot k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w)
    (hD : DescentChartOfMinDegree k Ω w) (hN : ChartRingsNormal k Ω w) : ChartDescendsAlongEmbedding k Ω w := by
  classical
  intro K A₁ A₂ C₂ ϑ C' hA₁ hA₂ hC₂ h1 h2 h3 h4 h5
  obtain ⟨S, hS, hRS, hSc⟩ := exists_subalgebra_coe_eq_localHenselization hL C'
  have hC₂R : C₂.R = localizationAtCenterSubalgebra w A₂ := SetLike.coe_injective hC₂
  obtain ⟨t₁, ht₁⟩ := hA₁.1
  have ht₁K : (t₁ : Set Ω) ⊆ K := fun x hx => hA₁.le_restrictScalars (ht₁ ▸ Algebra.subset_adjoin hx)
  have hs₁ : ((imageOfMemGenerators ϑ t₁ : Finset Ω) : Set Ω) ⊆ localHenselization w C₂.R := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_imageOfMemGenerators ϑ t₁ x).1 hx
    exact h1 y (ht₁ ▸ Algebra.subset_adjoin hy)
  obtain ⟨G, Th₀, Th, hHR, hKs, hdeg, hloc⟩ := hP K C₂ _ hs₁
  set K' : IntermediateField k Ω := K ⊔ k⟮Th⟯ with hK'def
  have hsL : adjoin k ((imageOfMemGenerators ϑ t₁ : Finset Ω) : Set Ω) ≤ ϑ.fieldRange := by
    rw [adjoin_le_iff]; intro x hx
    obtain ⟨y, -, rfl⟩ := (mem_imageOfMemGenerators ϑ t₁ x).1 hx
    exact ⟨y, rfl⟩
  have hLK' : ϑ.fieldRange ≤ K' := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hA₁.2.2 f).1 f.2
    have hgK : g ∈ K := hA₁.le_restrictScalars hg
    have hhK : h ∈ K := hA₁.le_restrictScalars hh
    have e : f = (⟨g, hgK⟩ : K) / ⟨h, hhK⟩ := Subtype.ext (by simpa using hf)
    have hmem : ∀ (x : K), (x : Ω) ∈ A₁ → ϑ x ∈ K' := fun x hx => by
      rw [← hKs]
      exact le_sup_right (a := K) (mem_adjoin_of_mem_algebraAdjoin (w := w) (map_mem_algebraAdjoin_imageOfMemGenerators ϑ t₁ ht₁K x (by rw [ht₁]; exact hx)))
    change ϑ f ∈ K'
    rw [e, map_div₀]
    exact div_mem (hmem _ hg) (hmem _ hh)
  have hK'KL : K' = K ⊔ ϑ.fieldRange := by
    apply le_antisymm
    · rw [← hKs]; exact sup_le_sup_left hsL K
    · exact sup_le le_sup_left hLK'
  obtain ⟨t₂, ht₂⟩ := hA₂.1
  have hs₂ : ((t₂ : Finset Ω) : Set Ω) ⊆ localHenselization w C'.R := fun x hx => h2 x (ht₂ ▸ Algebra.subset_adjoin hx)
  obtain ⟨G', θ₀', θ', hHR', hLs, -, hloc'⟩ := hP ϑ.fieldRange C' t₂ hs₂
  have hK'eq : K' = ϑ.fieldRange ⊔ k⟮θ'⟯ := by
    rw [← hLs, adjoin_eq_of_isAffineModel hA₂ ht₂, hK'KL, sup_comm]
  obtain ⟨C'', hC''R, hC''xy, -, -, -, hC''mono, -, -⟩ := hU ϑ.fieldRange K' C' G' θ₀' θ' hK'eq hHR'
  obtain ⟨CT, hCTR, hCTxy, -, -, -, -, -, hCTden⟩ := hU K K' C₂ G Th₀ Th rfl hHR
  have memC'' : ∀ f ∈ K', f ∈ localHenselization w C'.R → f ∈ C''.R := fun f hf hl => by
    rw [hC''R]; exact hloc' f (by rw [← hK'eq]; exact hf) hl
  have hC''S : (C''.R : Set Ω) ⊆ localHenselization w C'.R := by rw [hC''R]; exact centerSubalgebra_sup_adjoin_subset_localHenselization hHR'
  have hA₂S : A₂ ≤ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact h2 f hf
  have hC₂S : C₂.R ≤ S := hC₂R ▸ hSc _ hA₂S
  have hKK' : K ≤ K' := le_sup_left
  have hC₂C'' : C₂.R ≤ C''.R := fun f hf =>
    memC'' f (hKK' (C₂.mem_field_of_mem_ring hf)) (by rw [← hS]; exact hC₂S hf)
  have hThS : Th ∈ localHenselization w C'.R :=
    (hL _ C').2 C₂.R (fun f hf => by rw [← hS]; exact hC₂S hf) (mem_localHenselization_of_isHenselRoot hHR)
  have hThK' : Th ∈ K' := le_sup_right (a := K) (mem_adjoin_simple_self k Th)
  have hThC'' : Th ∈ C''.R := memC'' Th hThK' hThS
  have hCTC'' : CT.R ≤ C''.R := by
    rw [hCTR]; exact centerSubalgebra_le C'' (sup_le hC₂C'' (Algebra.adjoin_le (Set.singleton_subset_iff.2 hThC'')))
  have hϑCT : (A₁.comap (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) ϑ) ≤ CT.R := by
    rintro _ ⟨f, hf, rfl⟩
    have hfK' : ϑ f ∈ K' := hLK' ⟨f, rfl⟩
    have := hloc (ϑ f) hfK' (h1 f hf)
    rw [hCTR]; exact this
  have hmx : ∀ i, C''.IsMonomial (C₂.x i) := by
    intro i
    obtain ⟨γ, hγ, a, ha, ha1⟩ := h5 i
    have hμ0 : (algebraMap k Ω γ * ∏ l, C'.x l ^ a l) ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).2 hγ) (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (C'.boundaryCoord_ne_zero l))
    have hμL : (algebraMap k Ω γ * ∏ l, C'.x l ^ a l) ∈ ϑ.fieldRange :=
      mul_mem (IntermediateField.algebraMap_mem _ γ) (prod_mem fun l _ => zpow_mem (C'.mem_field_of_mem_ring (C'.x_mem l).1) _)
    have he : C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l) ∈ C''.R :=
      memC'' _ (div_mem (hKK' (C₂.mem_field_of_mem_ring (C₂.x_mem i).1)) (hLK' hμL)) ha
    refine hC''xy.isMonomial_iff.2 ⟨γ, hγ, _, he, ha1, a, ?_⟩
    simp only [laurentMonomial]
    rw [mul_comm (algebraMap k Ω γ) (C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l)), mul_assoc, div_mul_cancel₀ _ hμ0]
  have hCTx : ∀ i, C''.IsMonomial (CT.x i) := by
    intro i
    obtain ⟨hr, -, hx, -⟩ := hCTxy
    rw [hx i]; exact hmx _
  have hKC : ∀ f ∈ C''.R, ∃ β ∈ CT.R, C''.IsMonomial β ∧ f * β ∈ CT.R := by
    let D : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω :=
      { carrier := {f | ∃ β ∈ CT.R, C''.IsMonomial β ∧ f * β ∈ CT.R}
        mul_mem' := by
          rintro f g ⟨β, hβ, hβm, hfβ⟩ ⟨γ, hγ, hγm, hgγ⟩
          refine ⟨β * γ, mul_mem hβ hγ, hβm.mul hγm, ?_⟩
          have : f * g * (β * γ) = (f * β) * (g * γ) := by ring
          rw [this]; exact mul_mem hfβ hgγ
        add_mem' := by
          rintro f g ⟨β, hβ, hβm, hfβ⟩ ⟨γ, hγ, hγm, hgγ⟩
          refine ⟨β * γ, mul_mem hβ hγ, hβm.mul hγm, ?_⟩
          have : (f + g) * (β * γ) = (f * β) * γ + (g * γ) * β := by ring
          rw [this]; exact add_mem (mul_mem hfβ hγ) (mul_mem hgγ hβ)
        algebraMap_mem' := fun c =>
          ⟨1, CT.R.one_mem, C''.isMonomial_one, by rw [mul_one]; exact CT.R.algebraMap_mem c⟩ }
    have hC'D : C'.R ≤ D := by
      intro f hf
      obtain ⟨b, hb, hbm, hfb⟩ := h4.2 f hf
      exact ⟨b, hϑCT hb, hC''mono b hbm, hϑCT hfb⟩
    have hθ'D : θ' ∈ D := by
      have hc : ∀ j, ∃ β ∈ CT.R, C''.IsMonomial β ∧ G'.coeff j * β ∈ CT.R := fun j => hC'D (hHR'.2.1 j)
      choose β hβ hβm hcβ using hc
      set B := ∏ j ∈ Finset.range (G'.natDegree + 1), β j with hB
      have hBR : B ∈ CT.R := prod_mem fun j _ => hβ j
      have hBm : C''.IsMonomial B := ValuationChart.IsMonomial.prod _ fun j _ => hβm j
      have hcB : ∀ j, G'.coeff j * B ∈ CT.R := by
        intro j
        by_cases hj : j ∈ Finset.range (G'.natDegree + 1)
        · rw [hB, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
          exact mul_mem (hcβ j) (prod_mem fun l _ => hβ l)
        · have : G'.natDegree < j := by simp at hj; omega
          rw [coeff_eq_zero_of_natDegree_lt this, zero_mul]; exact zero_mem _
      set P := G'.scaleRoots B with hP
      have hPc : ∀ i, P.coeff i ∈ CT.R := by
        intro i
        rw [hP, coeff_scaleRoots]
        rcases lt_trichotomy i G'.natDegree with hi | hi | hi
        · obtain ⟨m, hm⟩ : ∃ m, G'.natDegree - i = m + 1 := ⟨G'.natDegree - i - 1, by omega⟩
          rw [hm, pow_succ, ← mul_assoc, mul_right_comm]
          exact mul_mem (hcB i) (pow_mem hBR _)
        · rw [hi, Nat.sub_self, pow_zero, mul_one, ← leadingCoeff, hHR'.1.leadingCoeff]
          exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact zero_mem _
      have hPm : P.Monic := (monic_scaleRoots_iff B).2 hHR'.1
      have hP0 : P.eval (B * θ') = 0 := by
        exact scaleRoots_eval₂_eq_zero (RingHom.id Ω) hHR'.2.2.2.1
      have hl : P ∈ Polynomial.lifts (algebraMap CT.R Ω) := by
        rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hPc n⟩, rfl⟩
      obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hPm
      have hint : IsIntegral CT.R (B * θ') := ⟨Q, hQm, by rw [← eval_map, hQ]; exact hP0⟩
      have hθ'K' : θ' ∈ K' := by
        rw [hK'eq]; exact le_sup_right (a := ϑ.fieldRange) (mem_adjoin_simple_self k θ')
      have hBθ := hN K' CT (B * θ') (mul_mem (CT.mem_field_of_mem_ring hBR) hθ'K') hint
      exact ⟨B, hBR, hBm, by rw [mul_comm]; exact hBθ⟩
    have hBD : C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ'} ≤ D :=
      sup_le hC'D (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ'D))
    intro f hf
    rw [hC''R] at hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
    obtain ⟨β, hβ, hβm, hgβ⟩ := hBD hg
    obtain ⟨γ, hγ, hγm, hhγ⟩ := hBD hh
    have hhC'' : h ∈ C''.R := by rw [hC''R]; exact le_centerSubalgebra _ hh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
    refine ⟨h * γ * β, mul_mem hhγ hβ, ((C''.isMonomial_of_valuation_eq_one hhC'' hh1).mul hγm).mul hβm, ?_⟩
    have : g / h * (h * γ * β) = g * β * γ := by field_simp
    rw [this]; exact mul_mem hgβ hγ
  set A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω := A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert Th₀ (Set.range G.coeff)) with hAdef
  have hA₂C₂ : A₂ ≤ C₂.R := hC₂R ▸ le_centerSubalgebra A₂
  have hAC₂ : A ≤ C₂.R := sup_le hA₂C₂ (Algebra.adjoin_le
    (Set.insert_subset_iff.2 ⟨hHR.2.2.1, Set.range_subset_iff.2 hHR.2.1⟩))
  have hC₂A : C₂.HasMonomialDenominatorsOver A := ValuationChart.hasMonomialDenominatorsOver_of_eq_centerSubalgebra (C := C₂) hC₂R hAC₂ fun g hg => ValuationChart.HasMonomialDenominator.of_mem (le_sup_left (a := A₂) hg)
  have hCTA := hCTden A hC₂A
  have hT : ∀ g ∈ CT.R, C''.HasMonomialDenominator (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {Th}) g := fun g hg =>
    ValuationChart.HasMonomialDenominator.of_ring_le hCTC'' hCTx le_rfl (hCTA.2 g hg)
  have hDen : C''.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {Th}) := by
    refine ⟨hCTA.1.trans hCTC'', fun f hf => ?_⟩
    obtain ⟨β, hβ, hβm, hfβ⟩ := hKC f hf
    have := ValuationChart.HasMonomialDenominator.div (hT _ hfβ) (hT _ hβ) hβm
    rwa [mul_div_cancel_right₀ _ hβm.ne_zero] at this
  have hGEvalMem : G.eval Th₀ ∈ C₂.R := eval_mem_of_coeff_mem hHR.2.1 hHR.2.2.1
  have hGlt : w (G.eval Th₀) < 1 := by
    have hle := valuation_eval_sub_le (fun i => C₂.valuation_le_one (hHR.2.1 i)) (C₂.valuation_le_one hHR.2.2.1) (hHR.valuation_le_one fun f hf => C₂.valuation_le_one hf)
    rw [hHR.2.2.2.1, sub_zero, Valuation.map_sub_swap] at hle
    exact lt_of_le_of_lt hle hHR.2.2.2.2.2
  have hfull : ∀ z ∈ K, (∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization w C'.R, z = algebraMap k Ω ϖ * g) →
      C''.IsGroundMaximalIdealMultiple z := by
    rintro z hz ⟨ϖ, hϖ, g, hg, rfl⟩
    by_cases h0 : ϖ = 0
    · subst h0; rw [map_zero, zero_mul]; exact C''.isGroundMaximalIdealMultiple_zero
    · refine ⟨ϖ, hϖ, g, memC'' g ?_ hg, rfl⟩
      have hne : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 h0
      have e : g = (algebraMap k Ω ϖ * g) / algebraMap k Ω ϖ := by rw [mul_div_cancel_left₀ _ hne]
      rw [e]; exact div_mem (hKK' hz) (K'.algebraMap_mem ϖ)
  have hIF : C''.IsGroundMaximalIdealMultiple (G.eval Th₀) := by
    obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, e⟩ := C₂.max_eq _ hGEvalMem hGlt
    rw [e]
    refine ((ValuationChart.IsGroundMaximalIdealMultiple.add ⟨ϖ, hϖ, a₀, hC₂C'' ha₀, rfl⟩
      (ValuationChart.IsGroundMaximalIdealMultiple.mul_left (hC₂C'' ha') (hfull _ (C₂.mem_field_of_mem_ring C₂.x0_mem.1) h3.1))).add
      (ValuationChart.IsGroundMaximalIdealMultiple.sum _ fun i _ => ValuationChart.IsGroundMaximalIdealMultiple.mul_left (hC₂C'' (ha i))
        (hfull _ (C₂.mem_field_of_mem_ring (C₂.x_mem i).1) (h3.2.1 i)))).add
      (ValuationChart.IsGroundMaximalIdealMultiple.sum _ fun j _ => ValuationChart.IsGroundMaximalIdealMultiple.mul_left (hC₂C'' (hb j))
        (hfull _ (C₂.mem_field_of_mem_ring (C₂.y_mem j).1) (h3.2.2 j)))
  have hAK : ∀ f ∈ A, f ∈ K := fun f hf => C₂.mem_field_of_mem_ring (hAC₂ hf)
  have hEss : IsBetweenFGAndLocalizationAtCenter w A := ⟨A₂, hA₂.1, le_sup_left, hC₂R ▸ hAC₂⟩
  have hHRA : IsHenselRoot w A G Th₀ Th :=
    ⟨hHR.1, fun i => le_sup_right (a := A₂) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)),
      le_sup_right (a := A₂) (Algebra.subset_adjoin (Set.mem_insert _ _)), hHR.2.2.2⟩
  obtain ⟨C₀, hC₀A, hC₀K, ⟨hr₂, hex⟩, -, -, -, hC''eq⟩ := hD K K' A G Th₀ Th hKK' hAK hEss hHRA hdeg C'' hDen hIF
  have hA₂C₀ : A₂ ≤ C₀.R := (le_sup_left (a := A₂)).trans hC₀A.1
  have hC₂C₀ : C₂.R ≤ C₀.R := hC₂R ▸ centerSubalgebra_le C₀ hA₂C₀
  have hC₂den : ∀ x ∈ C₂.R, C₀.HasMonomialDenominator A₂ x := by
    intro x hx
    rw [hC₂R] at hx
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx
    exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem hg) (ValuationChart.HasMonomialDenominator.of_mem hh) (C₀.isMonomial_of_valuation_eq_one (hA₂C₀ hh) hh1)
  have hAden : ∀ g ∈ A, C₀.HasMonomialDenominator A₂ g := by
    obtain ⟨D, hA₂D, hD⟩ := ValuationChart.exists_subalgebra_mem_iff_hasMonomialDenominator C₀ A₂
    have : A ≤ D := sup_le hA₂D (Algebra.adjoin_le fun x hx => (hD x).2 (hC₂den x (hAC₂
      (le_sup_right (a := A₂) (Algebra.subset_adjoin hx)))))
    exact fun g hg => (hD g).1 (this hg)
  have hden₂ : C₀.HasMonomialDenominatorsOver A₂ := hC₀A.of_hasMonomialDenominator hA₂C₀ hAden
  have hLE : C₂.IsRefinedBy C₀ := by
    refine ⟨⟨hC₂C₀, fun f hf => ?_⟩, fun i => (hC₀K _ (C₂.mem_field_of_mem_ring (C₂.x_mem i).1)).2.1.2 (hmx i)⟩
    obtain ⟨b, hb, hbm, hfb⟩ := hden₂.2 f hf
    exact ⟨b, hA₂C₂ hb, hbm, hA₂C₂ hfb⟩
  have hlh : localHenselization w C₀.R = localHenselization w C'.R := by
    apply Set.Subset.antisymm
    · refine (hL _ C').2 C₀.R fun f hf => hC''S ?_
      exact (hC₀K f (C₀.mem_field_of_mem_ring hf)).1.1 hf
    · refine (hL K C₀).2 C'.R fun f hf => ?_
      have : f ∈ C''.R := by rw [hC''R]; exact le_centerSubalgebra _ (le_sup_left (a := C'.R) hf)
      rw [hC''eq] at this
      exact centerSubalgebra_sup_adjoin_subset_localHenselization (hHRA.mono hC₀A.1) this
  obtain ⟨hr₁, -, hx₁, -⟩ := hC''xy
  refine ⟨C₀, hden₂, hLE, hlh, hr₁.symm.trans hr₂, fun i => ?_⟩
  obtain ⟨e, he, he1, hxe⟩ := hex (Fin.cast hr₁.symm i)
  rw [hx₁] at hxe
  simp only [Fin.cast_cast, Fin.cast_eq_self] at hxe
  rw [hxe, mul_div_cancel_right₀ _ (C₀.boundaryCoord_ne_zero _), hlh]
  exact ⟨hC''S he, he1⟩

theorem chartDescendsAlongEmbedding_of_chartRingsNormal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hN : ChartRingsNormal k Ω w) : ChartDescendsAlongEmbedding k Ω w :=
  chartDescendsAlongEmbedding_of_henselization_of_descentChart (henselizationHasPrimitiveHenselRoot_of_chartRingsNormal hN) (chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw hN) (chartExtendsAlongHenselRoot_of_chartRingsNormal chartExtendsSameResidue hN)
    (descentChartOfMinDegree_of_monomialProperties (monomialProperties_of_isAdmissibleBase (Or.inr hw))) hN

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
