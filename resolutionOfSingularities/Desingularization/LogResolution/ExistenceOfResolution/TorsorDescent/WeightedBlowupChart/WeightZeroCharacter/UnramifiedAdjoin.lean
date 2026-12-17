import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.RangeCoercion
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplitting
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.UnramifiedAdjoin
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.formallyUnramified_of_le_adjoin_range (A' : Subalgebra k K) {E0 B0 : Type u} [CommRing E0] [CommRing B0] (ι : B0 →+* E0)
    (hU : ι.FormallyUnramified) (φ : E0 →+* A') (C : Set K)
    (hA : A' ≤ Algebra.adjoin k (Set.range (fun e => (φ e : K)) ∪ C)) (Φ : S →+* A') (hC : C ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coeRange Φ)
    (hk : ∀ a : k, ∃ t, Φ t = algebraMap k A' a) (hB : ∀ b : B0, (φ (ι b) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coeRange Φ) :
    @Algebra.FormallyUnramified S A' _ _ Φ.toAlgebra := by
  letI : Algebra S A' := Φ.toAlgebra
  set D := KaehlerDifferential.D S A' with hDdef
  have hD0 : ∀ t, D (Φ t) = 0 := fun t => D.map_algebraMap t
  have hDK : ∀ (x : A'), (x : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coeRange Φ → D x = 0 := by
    rintro x ⟨t, ht⟩
    have : x = Φ t := Subtype.ext ht.symm
    rw [this]; exact hD0 t
  have hE : ∀ e : E0, D (φ e) = 0 := by
    letI : Algebra B0 E0 := ι.toAlgebra
    haveI : Algebra.FormallyUnramified B0 E0 := hU
    letI : Module E0 (Ω[A'⁄S]) := Module.compHom _ φ
    letI : Module B0 (Ω[A'⁄S]) := Module.compHom _ (φ.comp ι)
    haveI : IsScalarTower B0 E0 (Ω[A'⁄S]) := ⟨fun b e m => by
      show φ (algebraMap B0 E0 b * e) • m = φ (ι b) • (φ e • m)
      rw [map_mul, mul_smul]; rfl⟩
    have hb : ∀ b : B0, D (φ (ι b)) = 0 := fun b => hDK _ (hB b)
    let D' : Derivation B0 E0 (Ω[A'⁄S]) :=
      { toFun := fun e => D (φ e)
        map_add' := fun a b => by simp only [map_add]
        map_smul' := fun b e => by
          show D (φ (algebraMap B0 E0 b * e)) = φ (ι b) • D (φ e)
          rw [map_mul, Derivation.leibniz]
          have : algebraMap B0 E0 b = ι b := rfl
          rw [this, hb b, smul_zero, add_zero]
        map_one_eq_zero' := by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, Derivation.map_one_eq_zero]
        leibniz' := fun a b => by
          show D (φ (a * b)) = φ a • D (φ b) + φ b • D (φ a)
          rw [map_mul, Derivation.leibniz] }
    intro e
    have h1 := D'.liftKaehlerDifferential_comp_D e
    have h2 : KaehlerDifferential.D B0 E0 e = 0 := Subsingleton.elim _ _
    rw [h2, map_zero] at h1
    exact h1.symm
  have hall : ∀ x ∈ Algebra.adjoin k (Set.range (fun e => (φ e : K)) ∪ C), ∃ h : x ∈ A', D ⟨x, h⟩ = 0 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨e, rfl⟩ | hx
      · exact ⟨(φ e).2, hE e⟩
      · obtain ⟨t, ht⟩ := hC hx
        refine ⟨ht ▸ (Φ t).2, hDK _ (hC hx)⟩
    | algebraMap a =>
      refine ⟨A'.algebraMap_mem a, ?_⟩
      obtain ⟨t, ht⟩ := hk a
      have : (⟨algebraMap k K a, A'.algebraMap_mem a⟩ : A') = Φ t := by rw [ht]; rfl
      rw [this]; exact hD0 t
    | add x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      refine ⟨A'.add_mem hx hy, ?_⟩
      have : (⟨x + y, A'.add_mem hx hy⟩ : A') = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ex, ey, add_zero]
    | mul x y _ _ hx hy =>
      obtain ⟨hx, ex⟩ := hx; obtain ⟨hy, ey⟩ := hy
      refine ⟨A'.mul_mem hx hy, ?_⟩
      have : (⟨x * y, A'.mul_mem hx hy⟩ : A') = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, Derivation.leibniz, ex, ey, smul_zero, smul_zero, add_zero]
  have hD : ∀ a : A', D a = 0 := by
    intro a
    obtain ⟨_, h⟩ := hall a (hA a.2)
    exact h
  constructor
  constructor
  intro m m'
  have key : ∀ z : Ω[A'⁄S], z = 0 := by
    intro z
    have hz : z ∈ Submodule.span A' (Set.range D) := by
      rw [hDdef, KaehlerDifferential.span_range_derivation]; trivial
    have hsub : Set.range D ⊆ ({0} : Set (Ω[A'⁄S])) := by
      rintro _ ⟨a, rfl⟩; exact hD a
    have := Submodule.span_mono (R := A') hsub hz
    rwa [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
  rw [key m, key m']

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.UnramifiedAdjoin
