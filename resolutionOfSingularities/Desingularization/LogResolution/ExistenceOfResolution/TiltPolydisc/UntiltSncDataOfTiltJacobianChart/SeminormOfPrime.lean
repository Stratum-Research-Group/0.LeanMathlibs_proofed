import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.NormalityOfRange
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
section
section
open IsLocalRing
universe u

section
variable {S' B LL : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [IsFractionRing B LL] {a : S'} {z : Ideal S'} {ψ : S' →+* B}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminorm_le_one_of_isLocalizedQuotientHom (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
    (𝔮 : Ideal B) [h𝔮p : 𝔮.IsPrime] (h𝔮 : 𝔮 ≤ maximalIdeal B)
    (h1 : ∀ y, w.v (algebraMap B LL (ψ y)) ≤ 1) (h2 : ∀ y, w.v (algebraMap B LL (ψ y)) < 1 ↔ ψ y ∈ 𝔮) (b : B) :
    w.v (algebraMap B LL b) ≤ 1 ∧ (w.v (algebraMap B LL b) < 1 ↔ b ∈ 𝔮) := by
  have top : ∀ x, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  obtain ⟨-, hsurj, hunit, -, -⟩ := hBz
  obtain ⟨y, m, hm, he⟩ := hsurj b
  have hu := hunit m hm
  have hmq : ψ m ∉ 𝔮 := fun h => (mem_maximalIdeal _).1 (h𝔮 h) hu
  have hw1 : w.v (algebraMap B LL (ψ m)) = 1 :=
    le_antisymm (h1 m) (not_lt.1 (fun h => hmq ((h2 m).1 h)))
  have hval : w.v (algebraMap B LL b) = w.v (algebraMap B LL (ψ y)) := by
    rw [← he, map_mul, w.mul _ (top _) _ (top _), hw1, one_mul]
  rw [hval]
  refine ⟨h1 y, ?_⟩
  rw [h2 y, ← he]
  constructor
  · intro h
    rcases h𝔮p.mem_or_mem h with h' | h'
    · exact absurd h' hmq
    · exact h'
  · intro h
    exact 𝔮.mul_mem_left _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_of_prime {Λ : Type u} [CommRing Λ] (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ)
    (algΛ' : Λ →+* S') (hft : algΛ'.FiniteType) (hΛinj : Function.Injective (ψ.comp algΛ'))
    (𝔮 : Ideal B) [h𝔮p : 𝔮.IsPrime] (h𝔮 : 𝔮 ≤ maximalIdeal B) (hne : 𝔮 ≠ ⊥) :
    letI : Algebra Λ LL := ((algebraMap B LL).comp (ψ.comp algΛ')).toAlgebra
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ LL, w.R = ⊤ ∧ ∀ b, w.v (algebraMap B LL b) ≤ 1 ∧ (w.v (algebraMap B LL b) < 1 ↔ b ∈ 𝔮) := by
  classical
  letI iΛ : Algebra Λ LL := ((algebraMap B LL).comp (ψ.comp algΛ')).toAlgebra
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  haveI : FaithfulSMul Λ LL := (faithfulSMul_iff_algebraMap_injective Λ LL).2 (hBK.comp hΛinj)
  obtain ⟨-, hsurj, hunit, -, -⟩ := id hBz
  set β : S' →+* LL := (algebraMap B LL).comp ψ with hβ
  let A₁ : Subalgebra Λ LL := { toSubsemiring := β.rangeS, algebraMap_mem' := fun r => ⟨algΛ' r, rfl⟩ }
  have hA₁ : ∀ x, x ∈ A₁ ↔ ∃ y, β y = x := fun x => RingHom.mem_rangeS
  have hfg : A₁.FG := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.fg_of_range algΛ' hft β (fun _ => rfl) A₁ hA₁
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
    refine ⟨β (y₁ * m₂), ⟨_, rfl⟩, β (m₁ * y₂), ⟨_, rfl⟩,
      by rw [map_mul]; exact mul_ne_zero (hψu m₁ hm₁) hy₂0, ?_⟩
    rw [e₁, e₂, map_mul, map_mul, div_div_div_eq]
  have h0 : ∀ r : Λ, ∃ b : B, (RingHom.id LL) (algebraMap Λ LL r) = algebraMap B LL b :=
    fun r => ⟨ψ (algΛ' r), rfl⟩
  have hle : A₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra (RingHom.id LL) h0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hA₁ x).1 hx
    exact ⟨ψ y, rfl⟩
  set f : A₁ →+* B := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom (RingHom.id LL) h0).comp (Subalgebra.inclusion hle).toRingHom with hf
  have hfβ : ∀ y, f ⟨β y, ⟨y, rfl⟩⟩ = ψ y := fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_eq (RingHom.id LL) h0 rfl
  set q₁ : Ideal A₁ := 𝔮.comap f
  haveI : q₁.IsPrime := Ideal.comap_isPrime _ _
  have hne' : ∃ a ∈ q₁, (a : LL) ≠ 0 := by
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨y, m, hm, he⟩ := hsurj b
    have hu := hunit m hm
    refine ⟨⟨β y, ⟨y, rfl⟩⟩, ?_, ?_⟩
    · change f ⟨β y, ⟨y, rfl⟩⟩ ∈ 𝔮
      rw [hfβ, ← he]
      exact 𝔮.mul_mem_left _ hb
    · change β y ≠ 0
      rw [hβ, RingHom.comp_apply, ← he, map_ne_zero_iff _ hBK]
      exact mul_ne_zero hu.ne_zero hb0
  obtain ⟨w, hw, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_centred_at_prime hNF hVT A₁ hfg hfr q₁ hne'
  refine ⟨w, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminorm_le_one_of_isLocalizedQuotientHom hBz w hw 𝔮 h𝔮 (fun y => h1 ⟨β y, ⟨y, rfl⟩⟩) (fun y => ?_)⟩
  rw [show algebraMap B LL (ψ y) = ((⟨β y, ⟨y, rfl⟩⟩ : A₁) : LL) from rfl, h2]
  change f ⟨β y, ⟨y, rfl⟩⟩ ∈ 𝔮 ↔ _
  rw [hfβ]

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
