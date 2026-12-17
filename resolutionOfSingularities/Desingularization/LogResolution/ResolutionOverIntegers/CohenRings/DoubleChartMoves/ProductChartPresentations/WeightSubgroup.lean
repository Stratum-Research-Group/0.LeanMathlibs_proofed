import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.AwayMapLocalizingPoly
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
namespace TiltChartGrading

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

section
variable (p : ℕ) [Fact p.Prime]

theorem ofChartRing_mem_weightSubgroup {n j : ℕ} {S : Type u} [CommRing S] {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n))
    (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W) (l : Fin j → ℤ) (s : S)
    (hs : s ∈ 𝒜 l) : ofChartRing p C Jx r' s ∈ weightSubgroup p C Jx r' 𝒜 wS wL (wS l) :=
  AddSubgroup.subset_closure ⟨l, s, 0, 0, hs, by simp, by simp⟩

theorem torsorVar_mem_weightSubgroup {n j : ℕ} {S : Type u} [CommRing S] {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n))
    (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W) (h1 : (1 : S) ∈ 𝒜 0)
    (v : ↥Jx ⊕ Fin r') : torsorVar p C Jx r' v ∈ weightSubgroup p C Jx r' 𝒜 wS wL (wL v) :=
  AddSubgroup.subset_closure ⟨0, 1, fun u => if u = v then 1 else 0, 0, h1, by simp,
    by
      rw [show ofChartRing p C Jx r' 1 = 1 by rw [ofChartRing, map_one, MvPolynomial.C_1, map_one], one_mul]
      simp [pow_ite, Finset.prod_ite_eq']⟩

theorem map_mem_weightSubgroup {n₁ n₂ j r' : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂] {W : Type} [AddCommGroup W]
    (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) (eS : S₁ ≃+* S₂)
    (ε : TorsorAlgebra p C₁ J₁ r' →+* TorsorAlgebra p C₂ J₂ r') (φ : ↥J₁ ⊕ Fin r' ≃ ↥J₂ ⊕ Fin r')
    (hS : ∀ s, ε (ofChartRing p C₁ J₁ r' s) = ofChartRing p C₂ J₂ r' (eS s))
    (hL : ∀ v, ε (torsorVar p C₁ J₁ r' v) = torsorVar p C₂ J₂ r' (φ v))
    (𝒜 : (Fin j → ℤ) → AddSubgroup S₁) (wS : (Fin j → ℤ) →+ W) (wL : ↥J₂ ⊕ Fin r' → W) (w : W)
    (x : TorsorAlgebra p C₁ J₁ r') (hx : x ∈ weightSubgroup p C₁ J₁ r' 𝒜 wS (wL ∘ φ) w) :
    ε x ∈ weightSubgroup p C₂ J₂ r' (fun l => (𝒜 l).map eS.toAddMonoidHom) wS wL w := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, s, ap, am, hs, hw, hx⟩ := hx
    refine AddSubgroup.subset_closure ⟨l, eS s, ap ∘ φ.symm, am ∘ φ.symm, AddSubgroup.mem_map_of_mem _ hs, ?_, ?_⟩
    · rw [← hw, ← Equiv.sum_comp φ]
      simp
    · have e1 : ∀ a : ↥J₁ ⊕ Fin r' → ℕ,
          ∏ v, torsorVar p C₂ J₂ r' (φ v) ^ a v = ε (∏ v, torsorVar p C₁ J₁ r' v ^ a v) := fun a => by
        rw [map_prod]; exact Finset.prod_congr rfl fun v _ => by rw [map_pow, hL]
      have e2 : ∀ a : ↥J₁ ⊕ Fin r' → ℕ,
          ∏ v, torsorVar p C₂ J₂ r' v ^ (a ∘ φ.symm) v = ∏ v, torsorVar p C₂ J₂ r' (φ v) ^ a v := fun a => by
        rw [← Equiv.prod_comp φ]; simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [e2, e2, e1, e1, ← map_mul, hx, map_mul, hS]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
end

end TiltChartGrading
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
