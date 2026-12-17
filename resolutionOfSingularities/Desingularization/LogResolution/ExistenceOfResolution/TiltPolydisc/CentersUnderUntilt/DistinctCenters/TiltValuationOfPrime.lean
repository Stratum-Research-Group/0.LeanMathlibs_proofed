import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltValuationOfPrime
section
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_scalar_of_localization_int {Λ k LL : Type u} [CommRing Λ] [Field k] [Field LL] [Algebra k LL] (M : Submonoid ℤ)
    [IsLocalization M Λ] (f : Λ →+* LL) (r : Λ) : ∃ c : k, algebraMap k LL c = f r := by
  obtain ⟨⟨a, m⟩, hr⟩ := IsLocalization.surj M r
  have hu : IsUnit (f (algebraMap ℤ Λ (m : ℤ))) := (IsLocalization.map_units Λ m).map f
  have e := congrArg f hr
  simp only [map_mul, algebraMap_int_eq, eq_intCast, map_intCast] at e hu
  refine ⟨(a : k) * ((m : ℤ) : k)⁻¹, ?_⟩
  rw [map_mul, map_inv₀, map_intCast, map_intCast, eq_comm, eq_mul_inv_iff_mul_eq₀ hu.ne_zero, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_finset_adjoin_of_finiteType {Λ S' k LL : Type u} [CommRing Λ] [CommRing S'] [CommRing k] [CommRing LL] [Algebra k LL]
    (algΛ' : Λ →+* S') (hft : algΛ'.FiniteType) (β : S' →+* LL)
    (hsc : ∀ r : Λ, ∃ c : k, algebraMap k LL c = β (algΛ' r)) :
    ∃ G : Finset S', ∀ y, β y ∈ Algebra.adjoin k (β '' (G : Set S')) := by
  classical
  letI := algΛ'.toAlgebra
  haveI : Algebra.FiniteType Λ S' := hft
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra Λ S').FG)
  refine ⟨G, fun y => ?_⟩
  have hy : y ∈ Algebra.adjoin Λ (G : Set S') := by rw [hG]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun r => ?_) (fun x y _ _ hx hy => ?_)
    (fun x y _ _ hx hy => ?_) hy
  · exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  · obtain ⟨c, hc⟩ := hsc r
    change β (algΛ' r) ∈ _
    rw [← hc]; exact Subalgebra.algebraMap_mem _ c
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul]; exact mul_mem hx hy

section
variable {S' B LL : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [IsFractionRing B LL] {a : S'} {z : Ideal S'} {ψ : S' →+* B}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.exists_tilt_valuation_of_prime {k : Type u} [CommRing k] [Algebra k LL] [FaithfulSMul k LL] (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)
    (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion k) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ)
    (hsc : ∀ c : k, ∃ y, algebraMap k LL c = algebraMap B LL (ψ y)) (G : Finset S')
    (hG : ∀ y, algebraMap B LL (ψ y) ∈ Algebra.adjoin k ((fun s => algebraMap B LL (ψ s)) '' (G : Set S')))
    (𝔮 : Ideal B) [h𝔮p : 𝔮.IsPrime] (h𝔮 : 𝔮 ≤ maximalIdeal B) (hne : 𝔮 ≠ ⊥) :
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL, w.R = ⊤ ∧ ∀ b, w.v (algebraMap B LL b) ≤ 1 ∧ (w.v (algebraMap B LL b) < 1 ↔ b ∈ 𝔮) := by
  classical
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  obtain ⟨-, hsurj, hunit, -, -⟩ := id hBz
  set β : S' →+* LL := (algebraMap B LL).comp ψ with hβ
  have hsc' : ∀ r : k, algebraMap k LL r ∈ β.rangeS := fun r => (hsc r).elim fun y hy => ⟨y, hy.symm⟩
  let A₁ : Subalgebra k LL := { toSubsemiring := β.rangeS, algebraMap_mem' := hsc' }
  have hA₁ : ∀ x, x ∈ A₁ ↔ ∃ y, β y = x := fun x => RingHom.mem_rangeS
  have hfg : A₁.FG := by
    refine ⟨G.image β, ?_⟩
    rw [Finset.coe_image]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨y, -, rfl⟩
      exact (hA₁ _).2 ⟨y, rfl⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := (hA₁ x).1 hx
      exact hG y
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
    refine ⟨β (y₁ * m₂), ⟨_, rfl⟩, β (m₁ * y₂), ⟨_, rfl⟩, by rw [map_mul]; exact mul_ne_zero (hψu m₁ hm₁) hy₂0, ?_⟩
    rw [e₁, e₂, map_mul, map_mul, div_div_div_eq]
  have h0 : ∀ r : k, ∃ b : B, (RingHom.id LL) (algebraMap k LL r) = algebraMap B LL b :=
    fun r => by obtain ⟨y, hy⟩ := hsc r; exact ⟨ψ y, hy⟩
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
      rw [hfβ, ← he]; exact 𝔮.mul_mem_left _ hb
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
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltValuationOfPrime
