import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isCenterOfFiniteType_of_hasMonomialDenominators (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (κ : Subfield Ω)
    {K : IntermediateField k Ω} (C : ValuationChart w K) (A : Subalgebra k Ω) (hA : IsAffineModel κ w K A) (hD : C.HasMonomialDenominators A) : C.IsCenterOfFiniteType κ := by
  classical
  have hκK : ∀ c ∈ κ, c ∈ K := fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc)
  let ι : κ →+* K := κ.subtype.codRestrict K.toSubfield.toSubring fun c => hκK c c.2
  let _ : Algebra κ K := ι.toAlgebra
  let sub : ∀ B : Subalgebra k Ω, (∀ c ∈ κ, c ∈ B) → Subalgebra κ K := fun B hB =>
    { carrier := {f | (f : Ω) ∈ B}
      mul_mem' := fun ha hb => B.mul_mem ha hb
      add_mem' := fun ha hb => B.add_mem ha hb
      algebraMap_mem' := fun c => hB c c.2 }
  have up : ∀ (T : Set K) (f : K), f ∈ Algebra.adjoin κ T → (f : Ω) ∈ Algebra.adjoin κ ((fun g : K => (g : Ω)) '' T) := by
    intro T f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have down : ∀ (T : Set K) (f : Ω), f ∈ Algebra.adjoin κ ((fun g : K => (g : Ω)) '' T) →
      ∃ g ∈ Algebra.adjoin κ T, (g : Ω) = f := by
    intro T f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact ⟨g, Algebra.subset_adjoin hg, rfl⟩
    | algebraMap c => exact ⟨algebraMap κ K c, Subalgebra.algebraMap_mem _ c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a + b, add_mem ha hb, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a * b, mul_mem ha hb, rfl⟩
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  have hSA : ∀ s ∈ S, s ∈ A := fun s hs => hS ▸ Algebra.subset_adjoin (Or.inr hs)
  let σ : Finset K := S.attach.image fun s => ⟨s.1, hA.le_toSubalgebra (hSA s.1 s.2)⟩
  have hσ : (fun g : K => (g : Ω)) '' (σ : Set K) = S := by
    ext z
    simp only [σ, Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact s.2
    · intro hz; exact ⟨_, ⟨⟨z, hz⟩, by simp, rfl⟩, rfl⟩
  have hfg : (sub A hA.ground_subset).FG := ⟨σ, by
    ext f
    show _ ↔ (f : Ω) ∈ A
    rw [hS, mem_adjoin_union_iff_mem_adjoin hk, ← hσ]
    refine ⟨up _ f, fun h => ?_⟩
    obtain ⟨g, hg, e⟩ := down _ _ h
    exact (Subtype.ext e : g = f) ▸ hg⟩
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hκR : ∀ c ∈ κ, c ∈ C.R := fun c hc => hD.1 (hA.ground_subset c hc)
  obtain ⟨A', ⟨T, hT⟩, hAA', hA'R, -, -, hR⟩ := existsFGClosedUnderComponents p κ K (frobenius_finite_of_isAffineModel hA) (Desingularization.restrict w K) (coordInField C) C.r Sum.inl
    (sub A hA.ground_subset) (sub C.R hκR)
    (fun a ha I => congrFun (((isPBasis_coordInField (p := p) C) 0).unique (y₁ := a) (y₂ := fun _ => 0) ha.symm (by simp [zero_pow hp0])) I)
    (fun i => C.coords_mem i)
    (fun f hf => by
      obtain ⟨a, haR, ha⟩ := pSpansWithin_chartRing_coords (p := p) C hk f hf
      exact ⟨fun I => ⟨a I, C.mem_of_mem_centerRing (haR I)⟩, haR, Subtype.ext (by rw [ha]; simp [pMonomial, coordInField])⟩)
    (fun f hf => C.valuation_le_one hf) (fun f hf h => C.inv_mem hf h) (fun i => (C.x_mem i).2) hfg
    (fun f => by
      obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 f).1 f.2
      exact ⟨⟨g, hA.le_toSubalgebra hg⟩, hg, ⟨h, hA.le_toSubalgebra hh⟩, hh, Subtype.ext e⟩)
    (fun f hf => hD.1 hf)
    (fun f hf => by
      obtain ⟨b, hb, ⟨e, he, he1, α, hα⟩, hfb⟩ := hD.2 f hf
      refine ⟨⟨b, hA.le_toSubalgebra hb⟩, hb, ⟨⟨e, C.mem_of_mem_centerRing he⟩, he, he1, α, Subtype.ext ?_⟩, hfb⟩
      rw [show ((⟨b, hA.le_toSubalgebra hb⟩ : K) : Ω) = b from rfl, hα]
      show _ = K.val (⟨e, C.mem_of_mem_centerRing he⟩ * ∏ i, coordInField C (Sum.inl i) ^ α i)
      rw [map_mul, map_prod]
      simp only [map_zpow₀]
      rfl)
  let T' : Finset Ω := T.image fun g : K => (g : Ω)
  let B : Subalgebra k Ω := Algebra.adjoin k ((κ : Set Ω) ∪ T')
  have hB : ∀ f, f ∈ B ↔ ∃ g ∈ A', (g : Ω) = f := fun f => by
    rw [mem_adjoin_union_iff_mem_adjoin hk, ← hT, Finset.coe_image]
    exact ⟨down _ f, by rintro ⟨g, hg, rfl⟩; exact up _ g hg⟩
  have hBR : ∀ f ∈ B, f ∈ C.R := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := (hB f).1 hf; exact hA'R hg
  refine ⟨B, ⟨⟨fun c hc => Algebra.subset_adjoin (Or.inl hc), hA.1.2.1, T', rfl⟩, fun f hf => C.valuation_le_one (hBR f hf),
    fun f => ⟨fun hf => ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 f).1 hf
    exact ⟨g, (hB g).2 ⟨⟨g, hA.le_toSubalgebra hg⟩, hAA' hg, rfl⟩, h, (hB h).2 ⟨⟨h, hA.le_toSubalgebra hh⟩, hAA' hh, rfl⟩, e⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (C.mem_of_mem_centerRing (hBR g hg)) (C.mem_of_mem_centerRing (hBR h hh))
  · ext f
    constructor
    · intro hf
      obtain ⟨g, hg, h, hh, h1, e⟩ := (hR ⟨f, C.mem_of_mem_centerRing hf⟩).1 hf
      exact ⟨g, (hB _).2 ⟨g, hg, rfl⟩, h, (hB _).2 ⟨h, hh, rfl⟩, h1, congrArg Subtype.val e⟩
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      rw [div_eq_mul_inv]
      exact mul_mem (hBR g hg) (C.inv_mem (hBR h hh) h1)

theorem chartGroundedOfDenOverOrLE_of_charP (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartGroundedOfDenOverOrLE k Ω w := by
  intro κ K C
  refine ⟨fun A hA hD => isCenterOfFiniteType_of_hasMonomialDenominators p hk κ C A hA hD, ?_⟩
  rintro C₀ ⟨B, hB, hR⟩ hLE
  have hmem : ∀ f, f ∈ C₀.R ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := fun f => by
    rw [← SetLike.mem_coe, hR]; rfl
  have hBR : B ≤ C.R := fun f hf => hLE.centerRing_le ((hmem f).2 ⟨f, hf, 1, one_mem _, map_one w, (div_one f).symm⟩)
  refine isCenterOfFiniteType_of_hasMonomialDenominators p hk κ C B hB ⟨hBR, fun f hf => ?_⟩
  obtain ⟨b, hb, hm, hfb⟩ := hLE.1.2 f hf
  obtain ⟨b₁, hb₁, h₁, hh₁, e₁, rfl⟩ := (hmem b).1 hb
  obtain ⟨g, hg, h, hh, e, hfb⟩ := (hmem _).1 hfb
  have n₁ : h₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at e₁; exact zero_ne_one e₁
  have n : h ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
  refine ⟨b₁ * h, mul_mem hb₁ hh, ?_, ?_⟩
  · have : b₁ * h = b₁ / h₁ * h₁ * h := by field_simp
    rw [this]
    exact (hm.mul (C.isMonomial_of_valuation_eq_one (hBR hh₁) e₁)).mul (C.isMonomial_of_valuation_eq_one (hBR hh) e)
  · have : f * (b₁ * h) = g * h₁ := by
      have h2 : f * (b₁ * h) = f * (b₁ / h₁) * h * h₁ := by field_simp
      rw [h2, hfb]; field_simp
    rw [this]; exact mul_mem hg hh₁

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
