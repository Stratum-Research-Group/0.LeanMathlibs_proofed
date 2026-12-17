import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.ChartHenselizationDescent
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def equalizerField (g g' : Ω →ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {x | g x = g' x}
  mul_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, map_mul, hx, hy]
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [map_add, map_add, hx, hy]
  algebraMap_mem' := by intro c; simp only [Set.mem_ofPred_eq, AlgHom.commutes]
  inv_mem' := by intro x hx; simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, map_inv₀, hx]

theorem algHom_eq_on_adjoinTuple (g g' : Ω →ₐ[k] Ω) (K : IntermediateField k Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (hK : ∀ f ∈ K, g f = g' f) (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![u]) b, g f = g' f := by
  have hle : adjoinTuple (adjoinTuple K ![u]) b ≤ equalizerField g g' := by
    refine sup_le (sup_le (fun f hf => hK f hf) ?_) ?_
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hu
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hb i
  intro f hf; exact hle hf

theorem eq_on_henselizationOver_of_isometry (g g' : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖)
    (F : IntermediateField k Ω) (hF : ∀ f ∈ F, g f = g' f) : ∀ z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F, g z = g' z := by
  intro z hz
  by_contra hne
  have hpos : 0 < ‖g z - g' z‖ := by rw [norm_pos_iff]; exact sub_ne_zero.mpr hne
  obtain ⟨c, hc, hlt⟩ := Metric.mem_closure_iff.1 (RelativeHenselization.mem_closure_of_mem_henselizationOver hz) _ hpos
  have e1 : g z - g' z = g (z - c) - g' (z - c) := by rw [map_sub, map_sub, hF c hc]; ring
  have hle : ‖g z - g' z‖ ≤ max ‖g (z - c)‖ ‖g' (z - c)‖ := by
    rw [e1, sub_eq_add_neg]
    have := IsUltrametricDist.isNonarchimedean_norm (R := Ω) (g (z - c)) (-(g' (z - c)))
    simp only [norm_neg] at this; exact this
  rw [hg, hg', max_self] at hle
  have hlt' : ‖z - c‖ < ‖g z - g' z‖ := by rwa [dist_eq_norm] at hlt
  linarith

theorem mem_henselizationOver_of_mem (F : IntermediateField k Ω) (f : Ω) (hf : f ∈ F) : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

theorem mem_of_mem_centerRing {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, f ∈ K' := by
  obtain ⟨_, B, hB, hRB⟩ := C.aff
  have hBK : ∀ g ∈ B, g ∈ K' := fun g hg => (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  intro f hf
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact div_mem (hBK g hg) (hBK h hh)

theorem mapsCenterToHenselization_congr {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') {N : ℕ} (a : Fin N → Ω)
    (g g' : Ω ≃ₐ[k] Ω) (h : ∀ f ∈ K', g f = g' f ∧ g.symm f = g'.symm f) (hs : MapsCenterToHenselization κg C a g) : MapsCenterToHenselization κg C a g' := by
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · rw [← (h f (mem_of_mem_centerRing C f hf)).1, ← (h f (mem_of_mem_centerRing C f hf)).2]; exact hs.1 f hf
  · rw [← (h _ (mem_of_mem_centerRing C _ (C.x_mem i).1)).1]; exact hs.2 i

section
variable (w : Valuation Ω ℝ≥0)

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra w B := fun b hb => ⟨b, hb, 1, one_mem _, map_one w, (div_one b).symm⟩

theorem centerLocalization_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : centerLocalization w B ⊆ centerLocalization w B' := by
  rintro f ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerLocalization_centerSubalgebra (B : Subalgebra k Ω) : centerLocalization w (centerSubalgebra w B) = centerLocalization w B := by
  refine Set.Subset.antisymm ?_ (centerLocalization_mono w (le_centerSubalgebra w B))
  rintro f ⟨g, ⟨g1, hg1, h1, hh1, w1, rfl⟩, h, ⟨g2, hg2, h2, hh2, w2, rfl⟩, wh, rfl⟩
  have h10 : h1 ≠ 0 := by rintro rfl; simp at w1
  have h20 : h2 ≠ 0 := by rintro rfl; simp at w2
  have wg2 : w g2 = 1 := by rw [map_div₀, w2, div_one] at wh; exact wh
  have g20 : g2 ≠ 0 := by rintro rfl; simp at wg2
  refine ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, by rw [map_mul, w1, wg2, one_mul], ?_⟩
  field_simp

theorem localHenselization_centerSubalgebra (B : Subalgebra k Ω) : localHenselization κg w (centerSubalgebra w B) = localHenselization κg w B := by
  have h : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring w (centerSubalgebra w B) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring w B := by
    unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring; rw [centerLocalization_centerSubalgebra]
  exact (Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq κg w _).trans (h ▸ (Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq κg w B).symm)
end

end StableToricRefinement

namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem algEquiv_eq_on_adjoinTuple (g g' : Ω ≃ₐ[k] Ω) (K : IntermediateField k Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (hK : ∀ f ∈ K, g f = g' f) (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![u]) b, g f = g' f :=
  algHom_eq_on_adjoinTuple (g : Ω →ₐ[k] Ω) (g' : Ω →ₐ[k] Ω) K u b hK hu hb

theorem eq_and_symm_eq_of_automorphismFamily {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) (g g' : Ω ≃ₐ[k] Ω)
    (hi : ∀ z, ‖g z‖ = ‖z‖) (hi' : ∀ z, ‖g' z‖ = ‖z‖) (hg : ∀ f ∈ adjoinTuple K a, g f = Φ.g f)
    (hg' : ∀ f ∈ adjoinTuple K a, g' f = Φ.g f) (u : Ω) {m : ℕ} (b : Fin m → Ω) (gu : g u = u) (gu' : g' u = u)
    (gb : ∀ i, g (b i) = b i) (gb' : ∀ i, g' (b i) = b i) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![u]) b, g f = g' f ∧ g.symm f = g'.symm f := by
  have hK : ∀ f ∈ K, f ∈ adjoinTuple K a := fun f hf => (le_sup_left : K ≤ adjoinTuple K a) hf
  have sym : ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) → (∀ f ∈ adjoinTuple K a, h f = Φ.g f) →
      ∀ f ∈ K, h.symm f = Φ.g.symm f := by
    intro h hh hhg f hf
    have hfH : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := mem_henselizationOver_of_mem _ f (hK f hf)
    have hy : Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
      have : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by rw [Φ.hens_eq]; exact hfH
      obtain ⟨y, hy, rfl⟩ := this; simpa using hy
    have e := eq_on_henselizationOver_of_isometry h Φ.g hh Φ.iso (adjoinTuple K a) hhg _ hy
    rw [AlgEquiv.symm_apply_eq, e, AlgEquiv.apply_symm_apply]
  intro f hf
  refine ⟨algEquiv_eq_on_adjoinTuple g g' K u b (fun f hf => by rw [hg f (hK f hf), hg' f (hK f hf)]) (by rw [gu, gu'])
    (fun i => by rw [gb, gb']) f hf, ?_⟩
  refine algEquiv_eq_on_adjoinTuple g.symm g'.symm K u b (fun f hf => by rw [sym g hi hg f hf, sym g' hi' hg' f hf]) ?_ ?_ f hf
  · rw [(AlgEquiv.symm_apply_eq _).mpr gu.symm, (AlgEquiv.symm_apply_eq _).mpr gu'.symm]
  · intro i; rw [(AlgEquiv.symm_apply_eq _).mpr (gb i).symm, (AlgEquiv.symm_apply_eq _).mpr (gb' i).symm]

theorem symm_eq_of_isTorusAction {L z : Set Ω} {N : ℕ} {a : Fin N → Ω} (g g' : Ω ≃ₐ[k] Ω) (hg : IsTorusAction L z a g)
    (hg' : IsTorusAction L z a g') (v : Ω) (hv : v ∈ z) (he : g v = g' v) : g.symm v = g'.symm v := by
  rcases hg.2.2.2 v hv with h0 | ⟨l, hl⟩
  · have h0' : g' v = v := he ▸ h0
    rw [(AlgEquiv.symm_apply_eq _).mpr h0.symm, (AlgEquiv.symm_apply_eq _).mpr h0'.symm]
  · have hl' : g' v = v * (1 + a l) := he ▸ hl
    by_cases hz : 1 + a l = 0
    · have : v = 0 := by
        have : g v = 0 := by rw [hl, hz, mul_zero]
        exact (map_eq_zero_iff g g.injective).mp this
      subst this; simp
    · have key : ∀ h : Ω ≃ₐ[k] Ω, IsTorusAction L z a h → h v = v * (1 + a l) → h.symm v = v / (1 + a l) := by
        intro h hh hv'
        rw [AlgEquiv.symm_apply_eq, map_div₀, hv', map_add, map_one, hh.2.1 l]
        field_simp
      rw [key g hg hl, key g' hg' hl']

theorem eq_and_symm_eq_of_isTorusAction {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (g g' : Ω ≃ₐ[k] Ω) (hg : IsTorusAction (K : Set Ω) (insert u (Set.range b)) a g)
    (hg' : IsTorusAction (K : Set Ω) (insert u (Set.range b)) a g') (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![u]) b, g f = g' f ∧ g.symm f = g'.symm f := by
  have fixK : ∀ h : Ω ≃ₐ[k] Ω, IsTorusAction (K : Set Ω) (insert u (Set.range b)) a h → ∀ f ∈ K, h.symm f = f :=
    fun h hh f hf => (AlgEquiv.symm_apply_eq _).mpr (hh.2.2.1 f hf).symm
  intro f hf
  refine ⟨algEquiv_eq_on_adjoinTuple g g' K u b (fun f hf => by rw [hg.2.2.1 f hf, hg'.2.2.1 f hf]) hu hb f hf, ?_⟩
  refine algEquiv_eq_on_adjoinTuple g.symm g'.symm K u b (fun f hf => by rw [fixK g hg f hf, fixK g' hg' f hf]) ?_ ?_ f hf
  · exact symm_eq_of_isTorusAction g g' hg hg' u (Set.mem_insert _ _) hu
  · intro i; exact symm_eq_of_isTorusAction g g' hg hg' (b i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩) (hb i)

theorem exists_subalgebra_eq_localHenselization (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (K' : IntermediateField k Ω) (R₀ : ValuationChart (normValuation Ω) K')
    {N : ℕ} (a : Fin N → Ω) (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) (hG : R₀.IsCenterOfFiniteType κg) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) := by
  obtain ⟨C', hC', -, hG', -⟩ := hP1 K' R₀ N a hGa
  obtain ⟨⟨S, hS, -⟩, -⟩ := hLF κg (adjoinTuple K' a) C' (hG' κg hG)
  exact ⟨S, by rw [hS, hC']; exact localHenselization_centerSubalgebra _ _⟩

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
