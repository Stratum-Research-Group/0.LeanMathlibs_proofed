import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace HenselizationSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def equivOrSymm {n : ℕ} (g : Fin n → Ω ≃ₐ[k] Ω) (t : Fin n) (β : Bool) : Ω ≃ₐ[k] Ω := if β then g t else (g t).symm

theorem exists_isToricRefinement_equivOrSymm_mem_localHenselization (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω w) (hP : HenselizationHasPrimitiveHenselRoot k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w) (hE : ChartExtendsSameResidue k Ω w)
    (hPt : PointExtendsToHenselization k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {N : ℕ} {a : Fin N → Ω}
    (hPC : ∀ C'' : ValuationChart w K, Nonempty (HenselizationSubalgebra w (C''.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))))
    (D : ValuationChart w (K ⊔ adjoin k (Set.range a))) (hD : D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)))
    (hDxy : D.HasParameters C.x C.y) (hDπ : D.HasPiAndComplementaryParameter C.π C.x0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (hDen : C.HasMonomialDenominatorsOver A) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω)
    (hS : (S : Set Ω) = localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))) {n : ℕ} (g : Fin n → Ω ≃ₐ[k] Ω)
    (hiso : ∀ t z, w (g t z) = w z)
    (hyp : ∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
      ∀ π, IsInUnitBall w S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
        (m' : Ω) = h m → (μ' : Ω) = h μ → w (π μ') = w μ ∧ w (π m') ≤ w μ) :
    ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ t (β : Bool),
      (∀ f ∈ C.R, equivOrSymm g t β f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))) ∧
      ∀ i, equivOrSymm g t β (C.x i) / C.x i ∈ localHenselization w (C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) := by
  classical
  have hSD : (S : Set Ω) = localHenselization w D.R := by rw [hS, hD, localHenselization_centerSubalgebra]
  have hs_mem : ∀ t β, equivOrSymm g t β ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)) := by
    intro t β; cases β <;> simp [equivOrSymm]
  have hs_iso : ∀ t β z, w (equivOrSymm g t β z) = w z := by
    intro t β z; cases β
    · exact valuation_symm_apply (hiso t) z
    · exact hiso t z
  have hs_ne : ∀ t β z, z ≠ 0 → equivOrSymm g t β z ≠ 0 := fun t β z hz =>
    (map_ne_zero_iff _ (equivOrSymm g t β).injective).2 hz
  obtain ⟨B, hBaff, hBR⟩ := C.aff
  obtain ⟨gs, hgs⟩ := hBaff.1
  have hBR' : ∀ f ∈ B, f ∈ C.R := fun f hf => by
    have : f ∈ (C.R : Set Ω) := by rw [hBR]; exact ⟨f, hf, 1, one_mem _, by simp, by simp⟩
    exact this
  have hgsR : ∀ f ∈ gs, f ∈ C.R := fun f hf => hBR' f (hgs ▸ Algebra.subset_adjoin hf)
  let F : Finset Ω := gs ∪ Finset.univ.image C.x
  have hFR : ∀ f ∈ F, f ∈ C.R := by
    intro f hf
    rcases Finset.mem_union.1 hf with h | h
    · exact hgsR f h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (C.x_mem i).1
  have hden : ∀ f : F, ∃ b ∈ A, C.IsMonomial b ∧ (f : Ω) * b ∈ A := fun f => hDen.2 f (hFR f f.2)
  choose bd hbdA hbdM hfbA using hden
  have hbdM' := hbdM
  choose γb hγb eb heb heb1 αb hαb using hbdM'
  have hbd0 : ∀ f, bd f ≠ 0 := fun f => (hbdM f).ne_zero
  have hbm0 : ∀ f, algebraMap k Ω (γb f) * laurentMonomial C.x (αb f) ≠ 0 := fun f =>
    mul_ne_zero ((_root_.map_ne_zero _).2 (hγb f)) (laurentMonomial_ne_zero C.boundaryCoord_ne_zero _)
  have hwbd : ∀ f, w (bd f) = w (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f)) := fun f => by
    rw [hαb f]; simp only [map_mul, heb1, mul_one]; try rfl
  let u1 : Fin n → Bool → F → Ω := fun t β f => equivOrSymm g t β (bd f)
  let u2 : Fin n → Bool → F → Ω := fun t β f => equivOrSymm g t β ((f : Ω) * bd f)
  have hu1S : ∀ t β f, u1 t β f ∈ localHenselization w D.R := fun t β f => by
    rw [← hSD]; exact (hyp t _ (hs_mem t β)).1 _ (hbdA f)
  have hu2S : ∀ t β f, u2 t β f ∈ localHenselization w D.R := fun t β f => by
    rw [← hSD]; exact (hyp t _ (hs_mem t β)).1 _ (hfbA f)
  let s : Finset Ω := Finset.univ.image (fun p : Fin n × Bool × F => u1 p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin n × Bool × F => u2 p.1 p.2.1 p.2.2)
  have hsS : (↑s : Set Ω) ⊆ localHenselization w D.R := by
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h; exact hu1S _ _ _
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h; exact hu2S _ _ _
  obtain ⟨G, θ₀, θ, hH, hfield, -, hcent⟩ := hP _ D s hsS
  obtain ⟨Ĉ, hĈR, hĈxy, -, hĈπ, -⟩ := hU _ _ D G θ₀ θ rfl hH
  have hπĈ : Ĉ.HasPiAndComplementaryParameter C.π C.x0 := ⟨hĈπ.1.trans hDπ.1, hĈπ.2.trans hDπ.2⟩
  have hsĈ : ∀ u ∈ s, u ∈ Ĉ.R := by
    intro u hu
    have h1 : u ∈ (K ⊔ adjoin k (Set.range a)) ⊔ k⟮θ⟯ := by
      rw [← hfield]; exact (le_sup_right : adjoin k (s : Set Ω) ≤ _) (subset_adjoin k _ hu)
    rw [hĈR]; exact hcent u h1 (hsS hu)
  have hxyĈ : Ĉ.HasParameters C.x C.y := hasParameters_trans hĈxy hDxy
  obtain ⟨hrĈ, -, hxĈ, -⟩ := id hxyĈ
  have hm1 : ∀ t β f, u1 t β f ∈ Ĉ.R := fun t β f => hsĈ _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(t, β, f), Finset.mem_univ _, rfl⟩))
  have hm2 : ∀ t β f, u2 t β f ∈ Ĉ.R := fun t β f => hsĈ _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(t, β, f), Finset.mem_univ _, rfl⟩))
  let fx : Fin C.r → F := fun i => ⟨C.x i, Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩
  have hmonĈ : ∀ α : Fin C.r → ℤ, laurentMonomial Ĉ.x (fun j => α (Fin.cast hrĈ j)) = laurentMonomial C.x α := fun α => by
    rw [← MonomialDenominators.laurentMonomial_cast hrĈ C.x α]; congr 1; funext j; exact hxĈ j
  have hball : ∀ π₀ : Ĉ.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, IsInUnitBall w Ĉ.R Ĉ.x π₀ → ∀ t β,
      (∀ f : F, w (π₀ ⟨u1 t β f, hm1 t β f⟩) = w (bd f)) ∧
      (∀ f : F, w (π₀ ⟨u2 t β f, hm2 t β f⟩) ≤ w (bd f)) ∧
      (∀ i, w (π₀ ⟨u2 t β (fx i), hm2 t β (fx i)⟩) = w (C.x i * bd (fx i))) := by
    intro π₀ hπ₀ t β
    obtain ⟨π, hπ, hπ2⟩ := exists_isInUnitBall_localHenselization hPt hL C D Ĉ S hH hĈR hSD hxyĈ π₀ hπ₀
    have hh := (hyp t _ (hs_mem t β)).2 π hπ
    have hSm : ∀ z ∈ A, equivOrSymm g t β z ∈ S := (hyp t _ (hs_mem t β)).1
    refine ⟨fun f => ?_, fun f => ?_, fun i => ?_⟩
    · have := hh (bd f) (hbdA f) (bd f) (hbdA f) (hbdM f) (by rw [div_self (hbd0 f)]; exact one_mem _)
        ⟨_, hSm _ (hbdA f)⟩ ⟨_, hSm _ (hbdA f)⟩ rfl rfl
      rw [← hπ2 ⟨_, hSm _ (hbdA f)⟩ ⟨u1 t β f, hm1 t β f⟩ rfl]; exact this.1
    · have := hh ((f : Ω) * bd f) (hfbA f) (bd f) (hbdA f) (hbdM f)
        (by rw [mul_div_cancel_right₀ _ (hbd0 f)]; exact hFR f f.2)
        ⟨_, hSm _ (hfbA f)⟩ ⟨_, hSm _ (hbdA f)⟩ rfl rfl
      rw [← hπ2 ⟨_, hSm _ (hfbA f)⟩ ⟨u2 t β f, hm2 t β f⟩ rfl]; exact this.2
    · have hne : C.x i * bd (fx i) ≠ 0 := mul_ne_zero (C.boundaryCoord_ne_zero i) (hbd0 _)
      have := hh (C.x i * bd (fx i)) (hfbA (fx i)) (C.x i * bd (fx i)) (hfbA (fx i))
        ((C.isMonomial_boundaryCoord i).mul (hbdM (fx i))) (by rw [div_self hne]; exact one_mem _)
        ⟨_, hSm _ (hfbA (fx i))⟩ ⟨_, hSm _ (hfbA (fx i))⟩ rfl rfl
      rw [← hπ2 ⟨_, hSm _ (hfbA (fx i))⟩ ⟨u2 t β (fx i), hm2 t β (fx i)⟩ rfl]; exact this.1
  let s₁ : Finset Ĉ.R := Finset.univ.image (fun p : Fin n × Bool × F => (⟨u1 p.1 p.2.1 p.2.2, hm1 _ _ _⟩ : Ĉ.R)) ∪
    Finset.univ.image (fun p : Fin n × Bool × Fin C.r => (⟨u2 p.1 p.2.1 (fx p.2.2), hm2 _ _ _⟩ : Ĉ.R))
  let s₂ : Finset (Ĉ.R × k × (Fin Ĉ.r → ℤ)) := Finset.univ.image (fun p : Fin n × Bool × F =>
    ((⟨u2 p.1 p.2.1 p.2.2, hm2 _ _ _⟩ : Ĉ.R), γb p.2.2, fun j => αb p.2.2 (Fin.cast hrĈ j)))
  obtain ⟨Ĉ', hT, hsees, hdiv⟩ := hMonomialOfConstantNormOnBall _ Ĉ s₁ s₂ (by
      intro u hu
      rcases Finset.mem_union.1 hu with h | h
      · obtain ⟨⟨t, β, f⟩, -, rfl⟩ := Finset.mem_image.1 h
        refine ⟨hs_ne t β _ (hbd0 f), fun π₀ hπ₀ => ?_⟩
        rw [(hball π₀ hπ₀ t β).1 f]; exact (hs_iso t β _).symm
      · obtain ⟨⟨t, β, i⟩, -, rfl⟩ := Finset.mem_image.1 h
        refine ⟨hs_ne t β _ (mul_ne_zero (C.boundaryCoord_ne_zero i) (hbd0 _)), fun π₀ hπ₀ => ?_⟩
        rw [(hball π₀ hπ₀ t β).2.2 i]; exact (hs_iso t β _).symm) (by
      intro p hp
      obtain ⟨⟨t, β, f⟩, -, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨hγb f, fun π₀ hπ₀ => ?_⟩
      dsimp only
      rw [hmonĈ, ← hwbd]; exact (hball π₀ hπ₀ t β).2.1 f)
  obtain ⟨C', hTC, hxC', hx0C'⟩ := exists_isToricRefinement_of_hasParameters hE C Ĉ Ĉ' hxyĈ hπĈ hT
  obtain ⟨H⟩ := hPC C'
  have hup := mem_localHenselization_of_isToricRefinement C C' D Ĉ Ĉ' hD hH hĈR hT hTC.1.ring_le hxC' hx0C'
  have hmx : ∀ i, Ĉ'.IsMonomial (C.x i) := fun i => by
    obtain ⟨i', hi'⟩ := exists_boundaryCoord_eq_of_hasParameters hxyĈ i
    rw [← hi']; exact hT.1.2 i'
  have hmon : ∀ α : Fin C.r → ℤ, Ĉ'.IsMonomial (laurentMonomial C.x α) := fun α =>
    ValuationChart.IsMonomial.prod (C := Ĉ') Finset.univ fun i _ => (hmx i).zpow _
  have hs1 : ∀ t β f, Ĉ'.IsMonomial (u1 t β f) := fun t β f => (hsees _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(t, β, f), Finset.mem_univ _, rfl⟩))).1
  have hs2 : ∀ t β i, Ĉ'.IsMonomial (u2 t β (fx i)) := fun t β i => (hsees _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(t, β, i), Finset.mem_univ _, rfl⟩))).1
  have hd2 : ∀ t β f, u2 t β f / (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f)) ∈ Ĉ'.R := fun t β f => by
    have := hdiv _ (Finset.mem_image.2 ⟨(t, β, f), Finset.mem_univ _, rfl⟩)
    dsimp only at this
    rw [hmonĈ (αb f)] at this; exact this
  have hq : ∀ t β f, u1 t β f / (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f)) ∈ Ĉ'.R ∧
      w (u1 t β f / (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f))) = 1 := by
    intro t β f
    have h1 : w (u1 t β f / (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f))) = 1 := by
      show w (equivOrSymm g t β (bd f) / (algebraMap k Ω (γb f) * laurentMonomial C.x (αb f))) = 1
      rw [map_div₀, hs_iso, hwbd, div_self ((map_ne_zero w).2 (hbm0 f))]
    exact ⟨((hs1 t β f).div ((Ĉ'.isMonomial_algebraMap (hγb f)).mul (hmon _))).mem_ring_of_valuation_eq_one h1, h1⟩
  have hgen : ∀ t β, ∀ f ∈ gs, equivOrSymm g t β f ∈ Ĉ'.R := by
    intro t β f hf
    let f' : F := ⟨f, Finset.mem_union_left _ hf⟩
    have e1 : equivOrSymm g t β f = (u2 t β f' / (algebraMap k Ω (γb f') * laurentMonomial C.x (αb f'))) /
        (u1 t β f' / (algebraMap k Ω (γb f') * laurentMonomial C.x (αb f'))) := by
      have h1 := hs_ne t β _ (hbd0 f')
      have h2 := hbm0 f'
      have h3 : algebraMap k Ω (γb f') ≠ 0 := left_ne_zero_of_mul h2
      have h4 : laurentMonomial C.x (αb f') ≠ 0 := right_ne_zero_of_mul h2
      show equivOrSymm g t β f = (equivOrSymm g t β (f * bd f') / _) / (equivOrSymm g t β (bd f') / _)
      rw [map_mul]; field_simp
    rw [e1, div_eq_mul_inv]
    exact mul_mem (hd2 t β f') (Ĉ'.inv_mem_of_valuation_eq_one (hq t β f').1 (hq t β f').2)
  have hrat : ∀ t β i, equivOrSymm g t β (C.x i) / C.x i ∈ Ĉ'.R := by
    intro t β i
    have e1 : equivOrSymm g t β (C.x i) / C.x i = u2 t β (fx i) / (u1 t β (fx i) * C.x i) := by
      have h1 := hs_ne t β _ (hbd0 (fx i))
      have h2 := C.boundaryCoord_ne_zero i
      show _ = equivOrSymm g t β (C.x i * bd (fx i)) / (equivOrSymm g t β (bd (fx i)) * C.x i)
      rw [map_mul]; field_simp
    have hm : Ĉ'.IsMonomial (u2 t β (fx i) / (u1 t β (fx i) * C.x i)) := (hs2 t β i).div ((hs1 t β _).mul (hmx i))
    have h1 : w (equivOrSymm g t β (C.x i) / C.x i) = 1 := by
      rw [map_div₀, hs_iso, div_self ((map_ne_zero w).2 (C.boundaryCoord_ne_zero i))]
    rw [e1] at h1 ⊢; exact hm.mem_ring_of_valuation_eq_one h1
  refine ⟨C', hTC, fun t β => ⟨fun f hf => ?_, fun i => hup _ (hrat t β i)⟩⟩
  have hB : ∀ z ∈ B, equivOrSymm g t β z ∈ H.S := by
    have : B ≤ H.S.comap ((equivOrSymm g t β : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) := by
      rw [← hgs]; refine Algebra.adjoin_le fun z hz => ?_
      exact H.mem_iff.2 (hup _ (hgen t β z hz))
    exact fun z hz => this hz
  have hfB : f ∈ localizationAtCenter w B := by rw [← hBR]; exact hf
  exact H.mem_iff.1 (H.map_mem_of_mem_localizationAtCenter (equivOrSymm g t β) (hs_iso t β) hB hfB)

end HenselizationSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
