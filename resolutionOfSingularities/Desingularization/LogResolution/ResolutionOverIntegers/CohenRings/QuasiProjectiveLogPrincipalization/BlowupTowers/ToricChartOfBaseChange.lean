import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ResidueCompatibleValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LaurentMonomials
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.zpow_mul_pow_neg_toNat {K₂ : Type u} [Field K₂] (z : K₂) (a : ℤ) (h : z ≠ 0 ∨ a = 0) :
    z ^ a * z ^ (-a).toNat = z ^ a.toNat := by
  rcases h with h | h
  · rw [← zpow_natCast, ← zpow_natCast z a.toNat, ← zpow_add₀ h]
    congr 1
    have := Int.toNat_sub_toNat_neg a
    omega
  · subst h
    simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.isLaurentMonomial_laurentMonomial {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂) (hT : T ≠ 0) (hx : ∀ i ∈ c.C.xs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) c i ≠ 0)
    (a : Fin c.n → ℤ) (b : ℤ) (ha : ∀ i, i ∉ c.C.xs → a i = 0) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord c) T a b (laurentMonomial c T (a, b)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial laurentMonomial
  dsimp only
  have h1 : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) c i ^ a i * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) c i ^ (-a i).toNat = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) c i ^ (a i).toNat := by
    intro i
    apply zpow_mul_pow_neg_toNat
    by_cases hi : i ∈ c.C.xs
    · exact Or.inl (hx i hi)
    · exact Or.inr (ha i hi)
  have h2 := zpow_mul_pow_neg_toNat T b (Or.inl hT)
  calc (∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord c i ^ a i) * T ^ b * ((∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord c i ^ (-a i).toNat) * T ^ (-b).toNat)
      = (∏ i, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord c i ^ a i * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord c i ^ (-a i).toNat)) * (T ^ b * T ^ (-b).toNat) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = _ := by simp only [h1, h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.chartCoord_ne_zero {Λ K K₂ : Type u} [CommRing Λ] [CharZero Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K₂] [Algebra K K₂] {p : ℕ} [Fact p.Prime] {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) :
    ∀ i ∈ c.C.xs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) c i ≠ 0 := by
  intro i hi
  have hpπ : (p : c.A) ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} := by
    have hmk : c.fch.ι (p : c.A) = Ideal.Quotient.mk _ (c.C.monomial ^ 1 * c.C.g) := by
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p})) p, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_singleton_iff.2 (by rw [pow_one]; rfl))
    simpa only [pow_one] using (c.fch.modπ 1).2 (p : c.A) ⟨c.C.g, hmk⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hpπ
  have hpK : (p : K) ≠ 0 := by
    have e : (p : K) = algebraMap Λ K (p : Λ) := by simp
    rw [e]
    intro h0
    have := (FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm)
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  have hprod : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ≠ 0 := by
    intro h0
    apply hpK
    have e : ((y * ∏ i, c.xA i ^ c.C.α i : c.A) : K) = (p : K) := by rw [hy]; simp
    rw [Subalgebra.coe_mul, h0, mul_zero] at e
    exact e.symm
  push_cast at hprod
  have hne := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hα : c.C.α i ≠ 0 := by
    have := c.C.α_pos i hi
    omega
  have hti : ((c.xA i : c.A) : K) ≠ 0 := (pow_ne_zero_iff hα).mp hne
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord
  exact (map_ne_zero_iff _ (algebraMap K K₂).injective).mpr hti

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.exists_mul_pow_mem_of_mem_adjoinInv {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] (B : Subalgebra Λ K₂) (d : K₂)
    (hd : d ≠ 0) (hdB : d ∈ B) : ∀ f ∈ adjoinInv B d, ∃ b ∈ B, ∃ N : ℕ, f * d ^ N = b := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, B.one_mem, 1, by rw [pow_one, inv_mul_cancel₀ hd]⟩
  | algebraMap r => exact ⟨_, B.algebraMap_mem r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, N, e⟩ := hx
    obtain ⟨b', hb', M, e'⟩ := hy
    exact ⟨b * d ^ M + b' * d ^ N, B.add_mem (B.mul_mem hb (B.pow_mem hdB _)) (B.mul_mem hb' (B.pow_mem hdB _)),
      N + M, by rw [← e, ← e']; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, N, e⟩ := hx
    obtain ⟨b', hb', M, e'⟩ := hy
    exact ⟨b * b', B.mul_mem hb hb', N + M, by rw [← e, ← e']; ring⟩

end LaurentMonomials

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorToricChart_of_locallyToric_of_baseChange (hA : RadiusTorsorLocallyToric Λ p κ red s t φ) (hB : ToricBaseChangeChartExists Λ p κ red s t φ) :
    RadiusTorsorToricChart Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv hmono
    hsnc hP hres hP' hT cV jP τP hlP R' hR' hcen
  obtain ⟨hFrobeniusLiftBase, hFp, hSameCenter, -, hCy, -⟩ := hprem
  have : CharZero Λ := hFrobeniusLiftBase.charZero
  obtain ⟨z, hz, hcz⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.exists_mem_spec_isCenter_of_isChartLift hCy cV hlP
  obtain ⟨W', hW', hd, hdz⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm.exists_valuation_dominates_isCenter_of_untiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) hres
  obtain ⟨s', k, q, w, d₀, hTorsorData, hd₀B, hd₀, hR'B, hsub, w₁, hw₁U, hw₁⟩ :=
    hA hFrobeniusLiftBase K K₂ j F F₂ V T r₀ mm hFp hSameCenter hV hpr hr0 htors hmI hmInv hmono hsnc cV z hz R' hR' W' hW' (hd R' hcen)
      (hdz z hcz)
  have htors' : IsRadiusTorsorFrame F F.X F.π (unitIdeal : IdealSheaf Λ K) r₀ T F₂ := htors
  have hTtr : Transcendental K T := htors'.1
  have hTadj : IntermediateField.adjoin K {T} = ⊤ := htors'.2.1
  obtain ⟨c'', hA'', hcoord, w₀, hw₀A, hw₀0, hw₀i, hw₀⟩ := hB hFrobeniusLiftBase K K₂ (StablePrincipalization.frameBoundaryIdeal F) V cV T hTtr hTadj s' k q w
    hTorsorData d₀ hd₀B hd₀ (StablePrincipalization.frameBoundaryIdeal F₂) (normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm) hsub
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hTtr isAlgebraic_zero
  have hx0 : ∀ i ∈ cV.C.xs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord (K₂ := K₂) cV i ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.chartCoord_ne_zero cV
  have hcA : ∀ a ∈ c''.A, a ∈ R' := by
    obtain ⟨q', -, e⟩ := (hA'' ▸ hR'B : R' ∈ spec c''.A)
    intro a ha
    rw [e]
    exact Algebra.subset_adjoin (Or.inl ha)
  have hBA : ∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w, x ∈ c''.A := fun x hx => by
    rw [hA'']
    exact Algebra.subset_adjoin (Or.inl hx)
  have hBm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.localMonomialAlgebra cV T R' := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra
    rw [Algebra.adjoin_le_iff]
    have hgen : ∀ (a : Fin cV.n → ℤ) (b : ℤ), (∀ i, i ∉ cV.C.xs → a i = 0) →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial cV T (a, b) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra cV T q w → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial cV T (a, b) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.localMonomialAlgebra cV T R' := fun a b ha hm =>
      Algebra.subset_adjoin (Or.inr ⟨hcA _ (hBA _ hm), a, b, ha, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.isLaurentMonomial_laurentMonomial cV T hT0 hx0 a b ha⟩)
    rintro x (((⟨a, rfl⟩ | ⟨l, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
    · exact hgen (q l).1 (q l).2 (hTorsorData.1 l) (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
    · exact hgen (w m).1 (w m).2 (hTorsorData.2.1 m) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, rfl⟩)))
    · refine hgen (-w m).1 (-w m).2 (fun i hi => ?_) (Algebra.subset_adjoin (Or.inr ⟨m, rfl⟩))
      simp [hTorsorData.2.1 m i hi]
  refine ⟨c'', hA'' ▸ hR'B, fun l => ?_, ⟨w₀, ⟨hcA _ hw₀A, hw₀0, hcA _ hw₀i⟩, hw₀⟩, ⟨w₁, hw₁U, hw₁⟩, ?_⟩
  · rcases hcoord l with ⟨a, b, ha, e⟩ | h
    · exact Or.inl ⟨a, b, ha, e ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.isLaurentMonomial_laurentMonomial cV T hT0 hx0 a b ha⟩
    · exact Or.inr h
  · intro f hf
    rw [hA''] at hf
    obtain ⟨b, hb, N, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.exists_mul_pow_mem_of_mem_adjoinInv _ d₀ hd₀ hd₀B f hf
    have hd₀R : d₀ ∈ R' := hcA _ (hBA _ hd₀B)
    have hd₀iR : d₀⁻¹ ∈ R' := hcA _ (by rw [hA'']; exact Algebra.subset_adjoin (Or.inr rfl))
    refine ⟨b, hBm hb, d₀ ^ N, hBm (Subalgebra.pow_mem _ hd₀B N),
      ⟨Subalgebra.pow_mem _ hd₀R N, pow_ne_zero _ hd₀, ?_⟩, e⟩
    rw [← inv_pow]
    exact Subalgebra.pow_mem _ hd₀iR N

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
