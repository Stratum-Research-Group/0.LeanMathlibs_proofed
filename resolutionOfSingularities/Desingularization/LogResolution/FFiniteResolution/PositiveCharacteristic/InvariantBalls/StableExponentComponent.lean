import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ExponentComponent
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

theorem exists_mem_right_of_forall₂ {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, r a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_coeff_expansion_map_mul_monomial {p : LocalPresentation k A.K} {p' : LocalPresentation k B.K} (hp : InducesFixingVariables i v p p') (f : A.K) (d : ι → ℕ) (α) :
    ∃ β, coeff β (p'.τ (i f * ∏ t, v t ^ d t)) = i (coeff α (p.τ f)) * ∏ t, v t ^ d t := by
  obtain ⟨⟨h, -, -, hco⟩, hv⟩ := hp
  refine ⟨Finsupp.equivMapDomain (finCongr h).symm α, ?_⟩
  have hvd : p'.τ (∏ t, v t ^ d t) = C (∏ t, v t ^ d t) := by
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl (fun t _ => by rw [map_pow, map_pow, hv t])
  rw [map_mul, hvd, coeff_mul_C]
  obtain ⟨hf', e⟩ := hco ⟨f, Algebra.mem_top⟩ (Finsupp.equivMapDomain (finCongr h).symm α)
  rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e
  rw [show i f = (i.comp (Subalgebra.val ⊤)) ⟨f, Algebra.mem_top⟩ from rfl, e]
  rfl

theorem isStable_exponentComponent (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (hCubeChartsOverChart : BallFamilies.CubeChartsOverChart k) (hc : IsCube A B i v N) {Φ : IdealSheaf k B.K}
    (hΦi : IsCoherentIdeal B.space Φ) (hΦv : B.F.G.IsHomogeneousIdeal B.space Φ)
    (hΦs : ∀ R'' ∈ B.space, ∀ p', BallFamilies.IsMember B.c R'' p' → BallFamilies.Preserves p'.τ (Φ R'')) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'') :
    A.IsStable (exponentComponent A B i v Φ d) := by
  have hgen : ∀ R ∈ A.space, ∃ affineChart S, ∃ g, HomogeneousPrincipalChart A affineChart g ∧ R ∈ spec affineChart ∧ BirationalSubalgebras.IsGeneratedOn affineChart (exponentComponent A B i v Φ d) S ∧
      (∀ f ∈ S, BirationalSubalgebras.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
    intro R hR
    obtain ⟨affineChart, g, hA, hRA⟩ := exists_homogeneousPrincipalChart_mem_spec L A hR
    obtain ⟨S, hS, hSh, hSn⟩ := exponentComponent_isGeneratedOn_homogeneous L hCubeChartsOverChart hc hΦi hΦv d hcos hA
    exact ⟨affineChart, S, g, hA, hRA, hS, hSh, hSn⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply L.idls.loc
    intro R hR
    obtain ⟨affineChart, S, g, hA, hRA, hS, -, hSn⟩ := hgen R hR
    exact ⟨affineChart, S, hA.chart, hRA, hS, hSn⟩
  · apply L.idls.inv_loc
    intro R hR
    obtain ⟨affineChart, S, g, hA, hRA, hS, hSh, -⟩ := hgen R hR
    exact ⟨affineChart, S, hA.chart, hA.inv, hRA, hS, hSh⟩
  · intro R hR
    obtain ⟨K0, hK0⟩ := hcos
    rw [L.idls.pull_self A.F.var A.F.idl hR]
    intro p hp
    have hpR : p ∈ R := apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR hp
    exact ⟨hpR, K0, mem_spanIn_of_mem ⟨R.pow_mem hpR _, fun R'' hR'' hle => hK0 R hR p hp R'' hR'' hle⟩⟩
  · intro m hm R hR p hp f hf α
    apply L.icl.span.2.2.1
    apply mem_spanIn_of_mem
    have hkeep := (FC.chainProperties.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
    refine ⟨hkeep f hf.1 α, fun R'' hR'' hle => ?_⟩
    obtain ⟨m', hm', hrel⟩ := exists_mem_right_of_forall₂ hc.lifts hm
    have hl := isLocalSubalgebra_of_mem L B.F.var hR''
    have hS := isLocalSubalgebra_comap i hl
    have hRS : R ≤ R''.comap i := fun x hx => hle ⟨x, hx, rfl⟩
    have hpS : p ∈ m.presentationsAt (R''.comap i) := by
      obtain ⟨idx, rfl, R₀, hR₀, hdom⟩ := hp
      obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((le_of_mem_spec L hR₀).trans (hdom.1.trans hRS))
      exact ⟨idx, rfl, R3, hCentreMem, hd3⟩
    obtain ⟨p', hp', hind⟩ := (hrel R'' hR'').2 p hpS
    obtain ⟨β, hβ⟩ := exists_coeff_expansion_map_mul_monomial hind f d α
    have := hΦs R'' hR'' p' (Or.inr ⟨m', hm', hp'⟩) _ (hf.2 R'' hR'' hle) β
    rwa [hβ] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
