import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.GeneratedSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfSubring
section
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) [IsLocalRing Rb]
  {S' B LL : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [IsFractionRing B LL] [Algebra kb LL] [FaithfulSMul kb LL] {a : S'} {z : Ideal S'} (ψ : S' →+* B)
  (ιK : Kb →+* LL) (φ : Rb →+* B)
  (Aψ : Subalgebra kb LL) (hAψ : ∀ x, x ∈ Aψ ↔ ∃ y, algebraMap B LL (ψ y) = x)

include hAψ in
set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_valuation_of_subring (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom Rb ιK φ) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb)
    (hfgψ : Aψ.FG) (hkbc : ∀ r, ιK (algebraMap kb Kb r) = algebraMap kb LL r)
    (G₀ : Subalgebra kb Kb) (hG₀ : G₀.FG) (hGR : G₀ ≤ Rb)
    (hRloc : ∀ x ∈ Rb, ∃ g ∈ G₀, ∃ d ∈ G₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb d ∧ x * d = g)
    (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ)) [hQp : Q.IsPrime]
    (hQ : ∀ x : Rb, (⟨φ x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ Q ↔ x ∈ maximalIdeal Rb)
    (hne : ∃ x : Rb, (x : Kb) ∈ G₀ ∧ x ∈ maximalIdeal Rb ∧ (x : Kb) ≠ 0) :
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb LL, w.R = ⊤ ∧ ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, w.v (algebraMap B LL (b : B)) ≤ 1 ∧
      (w.v (algebraMap B LL (b : B)) < 1 ↔ b ∈ Q) := by
  classical
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  obtain ⟨-, hsurj, hunit, -, -⟩ := id hBz
  let ιKa : Kb →ₐ[kb] LL := { ιK with commutes' := hkbc }
  set β : S' →+* LL := (algebraMap B LL).comp ψ with hβ
  set A₁ : Subalgebra kb LL := G₀.map ιKa ⊔ Aψ with hA₁
  have hfg : A₁.FG := (hG₀.map ιKa).sup hfgψ
  have hψA : ∀ s, β s ∈ A₁ := fun s => le_sup_right (a := G₀.map ιKa) ((hAψ _).2 ⟨s, rfl⟩)
  have hψu : ∀ m, m ∉ z → β m ≠ 0 := fun m hm h =>
    (hunit m hm).ne_zero ((map_eq_zero_iff _ hBK).1 h)
  have frac : ∀ b : B, ∃ y m, m ∉ z ∧ algebraMap B LL b = β y / β m := fun b => by
    obtain ⟨y, m, hm, he⟩ := hsurj b
    refine ⟨y, m, hm, ?_⟩
    rw [eq_div_iff (hψu m hm), hβ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, mul_comm, he]
  have hfr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A₁ := by
    intro x
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := (IsFractionRing.div_surjective B x :
      ∃ x₁ y₁ : B, y₁ ∈ nonZeroDivisors B ∧ algebraMap B LL x₁ / algebraMap B LL y₁ = x)
    obtain ⟨y₁, m₁, hm₁, e₁⟩ := frac b₁
    obtain ⟨y₂, m₂, hm₂, e₂⟩ := frac b₂
    have hb0 : algebraMap B LL b₂ ≠ 0 := (map_ne_zero_iff _ hBK).2 (nonZeroDivisors.ne_zero hb₂)
    have hy₂0 : β y₂ ≠ 0 := fun h => hb0 (by rw [e₂, h, zero_div])
    refine ⟨β (y₁ * m₂), hψA _, β (m₁ * y₂), hψA _,
      by rw [map_mul]; exact mul_ne_zero (hψu m₁ hm₁) hy₂0, ?_⟩
    rw [e₁, e₂, map_mul, map_mul, div_div_div_eq]
  have phim : ∀ x : Rb, φ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  have psim : ∀ y : S', ψ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun y => Subring.subset_closure (Or.inr ⟨y, rfl⟩)
  have hle : A₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra Rb ψ φ Aψ hAψ := by
    refine sup_le ?_ ?_
    · rintro y ⟨g, hg, rfl⟩
      exact ⟨⟨φ ⟨g, hGR hg⟩, phim _⟩, (hφ.1 ⟨g, hGR hg⟩).symm⟩
    · intro y hy
      obtain ⟨s, rfl⟩ := (hAψ y).1 hy
      exact ⟨⟨ψ s, psim s⟩, rfl⟩
  set f : A₁ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedToLocal Rb ψ φ Aψ hAψ).comp (Subalgebra.inclusion hle).toRingHom with hf
  have hfeq : ∀ (y : A₁) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ), (y : LL) = algebraMap B LL (b : B) → f y = b := fun y b h =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedToLocal_eq Rb ψ φ Aψ hAψ _ b h
  set q₁ : Ideal A₁ := Q.comap f
  have : q₁.IsPrime := Ideal.comap_isPrime _ _
  have hιG : ∀ g ∈ G₀, ιK g ∈ A₁ := fun g hg => le_sup_left (b := Aψ) ⟨g, hg, rfl⟩
  have hne' : ∃ a ∈ q₁, (a : LL) ≠ 0 := by
    obtain ⟨x, hxG, hxm, hx0⟩ := hne
    refine ⟨⟨ιK x, hιG _ hxG⟩, ?_, (map_ne_zero ιK).2 hx0⟩
    change f _ ∈ Q
    rw [hfeq _ ⟨φ x, phim x⟩ (hφ.1 x).symm]
    exact (hQ x).2 hxm
  obtain ⟨w, hw, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_centred_at_prime hNF hVT A₁ hfg hfr q₁ hne'
  have top : ∀ y, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
  have hrep : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, ∃ d : Rb, (d : Kb) ∈ G₀ ∧ IsUnit d ∧ algebraMap B LL (φ d * b) ∈ A₁ := by
    rintro ⟨b, hb⟩
    induction hb using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, rfl⟩ | ⟨s, rfl⟩
      · obtain ⟨g, hg, d, hd, hdU, hxd⟩ := hRloc x x.2
        have hdR : d ∈ Rb := hGR hd
        refine ⟨⟨d, hdR⟩, hd, ?_, ?_⟩
        · obtain ⟨-, hd0, hdi⟩ := hdU
          refine isUnit_iff_exists_inv.2 ⟨⟨d⁻¹, hdi⟩, Subtype.ext ?_⟩
          simp [mul_inv_cancel₀ hd0]
        · have e : (⟨d, hdR⟩ : Rb) * x = ⟨g, hGR hg⟩ := Subtype.ext (by simp [← hxd, mul_comm])
          rw [← map_mul, e, hφ.1]
          exact hιG g hg
      · refine ⟨1, G₀.one_mem, isUnit_one, ?_⟩
        rw [map_one, one_mul]
        exact hψA s
    | zero => exact ⟨1, G₀.one_mem, isUnit_one, by rw [mul_zero, map_zero]; exact A₁.zero_mem⟩
    | one => exact ⟨1, G₀.one_mem, isUnit_one, by rw [map_one, mul_one, map_one]; exact A₁.one_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, hu₁, hx⟩ := hx
      obtain ⟨d₂, hd₂, hu₂, hy⟩ := hy
      refine ⟨d₁ * d₂, G₀.mul_mem hd₁ hd₂, hu₁.mul hu₂, ?_⟩
      have e : algebraMap B LL (φ (d₁ * d₂) * (x + y)) =
          ιK d₂ * algebraMap B LL (φ d₁ * x) + ιK d₁ * algebraMap B LL (φ d₂ * y) := by
        rw [← hφ.1, ← hφ.1, ← map_mul, ← map_mul, ← map_add, map_mul φ]; ring_nf
      rw [e]
      exact A₁.add_mem (A₁.mul_mem (hιG _ hd₂) hx) (A₁.mul_mem (hιG _ hd₁) hy)
    | neg x _ hx =>
      obtain ⟨d, hd, hu, hx⟩ := hx
      refine ⟨d, hd, hu, ?_⟩
      rw [mul_neg, map_neg]; exact A₁.neg_mem hx
    | mul x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, hu₁, hx⟩ := hx
      obtain ⟨d₂, hd₂, hu₂, hy⟩ := hy
      refine ⟨d₁ * d₂, G₀.mul_mem hd₁ hd₂, hu₁.mul hu₂, ?_⟩
      have e : algebraMap B LL (φ (d₁ * d₂) * (x * y)) =
          algebraMap B LL (φ d₁ * x) * algebraMap B LL (φ d₂ * y) := by
        rw [← map_mul, map_mul φ]; ring_nf
      rw [e]; exact A₁.mul_mem hx hy
  refine ⟨w, hw, fun b => ?_⟩
  obtain ⟨d, hdG, hdU, hmem⟩ := hrep b
  have hdQ : (⟨φ d, phim d⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∉ Q := fun h =>
    (mem_maximalIdeal _).1 ((hQ d).1 h) hdU
  have hdA : algebraMap B LL (φ d) ∈ A₁ := by rw [hφ.1]; exact hιG _ hdG
  have hw1 : w.v (algebraMap B LL (φ d)) = 1 := by
    refine le_antisymm (h1 ⟨_, hdA⟩) (not_lt.1 fun h => hdQ ?_)
    have := (h2 ⟨_, hdA⟩).1 h
    change f _ ∈ Q at this
    rwa [hfeq _ ⟨φ d, phim d⟩ rfl] at this
  have hval : w.v (algebraMap B LL (b : B)) = w.v (algebraMap B LL (φ d * b)) := by
    rw [map_mul, w.mul _ (top _) _ (top _), hw1, one_mul]
  have hfb : f ⟨_, hmem⟩ = ⟨φ d, phim d⟩ * b := hfeq _ _ rfl
  rw [hval]
  refine ⟨h1 ⟨_, hmem⟩, ?_⟩
  rw [show w.v (algebraMap B LL (φ d * b)) = w.v ((⟨_, hmem⟩ : A₁) : LL) from rfl, h2]
  change f _ ∈ Q ↔ _
  rw [hfb]
  constructor
  · intro h
    rcases hQp.mem_or_mem h with h' | h'
    · exact absurd h' hdQ
    · exact h'
  · intro h; exact Q.mul_mem_left _ h

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfSubring
